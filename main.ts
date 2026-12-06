// Rubik's Cube solver — original implementation written for this entry.
// Kociemba two-phase search (phase 1: orientation + middle slice, phase 2:
// permutation inside the subgroup), with pruning tables generated at runtime
// by breadth-first search. Deterministic: every search limit is a node count,
// never wall-clock time, no Math.random, no Date.
//
// Move numbering: move = face*3 + power, faces U=0 R=1 F=2 D=3 L=4 B=5,
// power 0 = quarter turn clockwise, 1 = half turn, 2 = counter-clockwise.
// Facelet strings are Kociemba order, faces U,R,F,D,L,B.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- cube model
// Corner cubies URF UFL ULB UBR DFR DLF DBL DRB (0..7),
// edge cubies UR UF UL UB DR DF DL DB FR FL BL BR (0..11).
// A face turn is a permutation of the cubies at the positions it moves plus
// an orientation delta, in the "new position takes cubie from old position"
// convention: newCp[to] = oldCp[perm[to]].
const CP: number[][] = [
  [3, 0, 1, 2, 4, 5, 6, 7],
  [4, 1, 2, 0, 7, 5, 6, 3],
  [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4],
  [0, 2, 6, 3, 4, 1, 5, 7],
  [0, 1, 3, 7, 4, 5, 2, 6],
];
const CO: number[][] = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const EP: number[][] = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11],
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11],
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11],
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const EO: number[][] = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];
const FACES = 'URFDLB';
const MOVE_NAME = (m: number): string => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// Facelet positions (0-based) of each corner / edge cubie position.
const CORNER_FACELET: number[][] = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET: number[][] = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

type Cubie = { cp: number[]; co: number[]; ep: number[]; eo: number[] };

function solvedCubie(): Cubie {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7],
    co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}

// Apply one quarter turn of `face` to a cubie state (in place, via scratch).
function turnFace(c: Cubie, face: number): void {
  const cp = c.cp; const co = c.co; const ep = c.ep; const eo = c.eo;
  const p = CP[face]; const d = CO[face]; const q = EP[face]; const e = EO[face];
  const ncp = new Array<number>(8); const nco = new Array<number>(8);
  const nep = new Array<number>(12); const neo = new Array<number>(12);
  for (let i = 0; i < 8; i++) { ncp[i] = cp[p[i]]; nco[i] = (co[p[i]] + d[i]) % 3; }
  for (let i = 0; i < 12; i++) { nep[i] = ep[q[i]]; neo[i] = (eo[q[i]] + e[i]) % 2; }
  c.cp = ncp; c.co = nco; c.ep = nep; c.eo = neo;
}

function turnMove(c: Cubie, m: number): void {
  const face = (m / 3) | 0;
  const times = (m % 3) + 1;
  for (let k = 0; k < times; k++) turnFace(c, face);
}

function isSolved(c: Cubie): boolean {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

function fromFacelets(s: string): Cubie | null {
  if (!/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = solvedCubie();
  const seenC = new Set<number>();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex(
      (cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2,
    );
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j; c.co[i] = ori;
  }
  const seenE = new Set<number>();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]]; const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j; c.eo[i] = o;
  }
  // Cube laws: corner twist sums to 0 mod 3, edge flip sums to 0 mod 2,
  // and corner/edge permutation parities agree. Anything else names no
  // solvable cube, so reject it here instead of searching in vain.
  let coSum = 0;
  for (let i = 0; i < 8; i++) coSum += c.co[i];
  if (coSum % 3 !== 0) return null;
  let eoSum = 0;
  for (let i = 0; i < 12; i++) eoSum += c.eo[i];
  if (eoSum % 2 !== 0) return null;
  const parity = (p: number[]): number => {
    let inv = 0;
    for (let i = 0; i < p.length; i++) for (let j = i + 1; j < p.length; j++) if (p[j] < p[i]) inv++;
    return inv % 2;
  };
  if (parity(c.cp) !== parity(c.ep)) return null;
  return c;
}

// ---------------------------------------------------------------- coordinates
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const POW3 = [1, 3, 9, 27, 81, 243, 729];
const CHOOSE: number[][] = [];
for (let n = 0; n <= 12; n++) {
  CHOOSE.push([]);
  for (let k = 0; k <= 4; k++) {
    let v = 1;
    if (k > n) v = 0;
    else { for (let i = 0; i < k; i++) v = (v * (n - i)) / (i + 1); }
    CHOOSE[n].push(v);
  }
}

function permIndex(p: number[]): number {
  let idx = 0;
  for (let i = 0; i < p.length; i++) {
    let smaller = 0;
    for (let j = i + 1; j < p.length; j++) if (p[j] < p[i]) smaller++;
    idx += smaller * FACT[p.length - 1 - i];
  }
  return idx;
}
function indexToPerm(idx: number, n: number): number[] {
  const pool = [];
  for (let i = 0; i < n; i++) pool.push(i);
  const out = new Array<number>(n);
  let rest = idx;
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const q = (rest / f) | 0;
    rest -= q * f;
    out[i] = pool.splice(q, 1)[0];
  }
  return out;
}
// Rank of the sorted 4 positions holding the middle-slice edges (0..494),
// shifted so the solved positions [8,9,10,11] rank 0.
function sliceIndex(ep: number[]): number {
  const pos: number[] = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(i);
  return 494 - (CHOOSE[pos[3]][4] + CHOOSE[pos[2]][3] + CHOOSE[pos[1]][2] + CHOOSE[pos[0]][1]);
}
function slicePositions(idx: number): number[] {
  const pos = [0, 0, 0, 0];
  let rest = 494 - idx;
  for (let k = 4; k >= 1; k--) {
    let p = k - 1;
    while (CHOOSE[p + 1][k] <= rest) p++;
    pos[k - 1] = p;
    rest -= CHOOSE[p][k];
  }
  return pos;
}
function twistIndex(co: number[]): number {
  let idx = 0;
  for (let i = 0; i < 7; i++) idx += co[i] * POW3[i];
  return idx;
}
function flipIndex(eo: number[]): number {
  let idx = 0;
  for (let i = 0; i < 11; i++) idx += eo[i] * (1 << i);
  return idx;
}
function coordsOf(c: Cubie): { tw: number; fl: number; sl: number; cp: number; ep: number; sp: number } {
  const mid: number[] = [];
  for (let i = 0; i < 12; i++) if (c.ep[i] >= 8) mid.push(c.ep[i] - 8);
  return {
    tw: twistIndex(c.co),
    fl: flipIndex(c.eo),
    sl: sliceIndex(c.ep),
    cp: permIndex(c.cp),
    ep: permIndex(c.ep.slice(0, 8)),
    sp: permIndex(mid),
  };
}

// Build a cubie state with exactly the given coordinate (everything else
// solved), used only to generate move tables.
function cubeForTwist(idx: number): Cubie {
  const c = solvedCubie();
  let sum = 0;
  for (let i = 0; i < 7; i++) { c.co[i] = (((idx / POW3[i]) | 0) % 3); sum += c.co[i]; }
  c.co[7] = (3 - (sum % 3)) % 3;
  return c;
}
function cubeForFlip(idx: number): Cubie {
  const c = solvedCubie();
  let sum = 0;
  for (let i = 0; i < 11; i++) { c.eo[i] = (idx >> i) & 1; sum += c.eo[i]; }
  c.eo[11] = sum % 2;
  return c;
}
function cubeForSlice(idx: number): Cubie {
  const c = solvedCubie();
  const pos = slicePositions(idx);
  const others = [0, 1, 2, 3, 4, 5, 6, 7];
  let oi = 0;
  for (let i = 0; i < 12; i++) {
    if (pos.includes(i)) c.ep[i] = 8 + pos.indexOf(i);
    else c.ep[i] = others[oi++];
  }
  return c;
}
function cubeForCp(idx: number): Cubie {
  const c = solvedCubie();
  c.cp = indexToPerm(idx, 8);
  return c;
}
function cubeForEpUD(idx: number): Cubie {
  const c = solvedCubie();
  c.ep = indexToPerm(idx, 8).concat([8, 9, 10, 11]);
  return c;
}
function cubeForSlicePerm(idx: number): Cubie {
  const c = solvedCubie();
  const p = indexToPerm(idx, 4);
  for (let i = 0; i < 4; i++) c.ep[8 + i] = 8 + p[i];
  return c;
}

// Move table: flat Uint16Array, entry [coord*18 + move].
function buildMoveTable(n: number, make: (i: number) => Cubie, read: (c: Cubie) => number): Uint16Array {
  const t = new Uint16Array(n * 18);
  for (let i = 0; i < n; i++) {
    for (let m = 0; m < 18; m++) {
      const c = make(i);
      turnMove(c, m);
      t[i * 18 + m] = read(c);
    }
  }
  return t;
}

// Breadth-first pruning table for a pair of coordinates (a, b): depth of
// (a*nB + b) from 0 under the given moves. 255 = unvisited (never happens
// for these coordinates: every pair is reachable).
function buildPairTable(nA: number, nB: number, moveA: Uint16Array, moveB: Uint16Array, moves: number[]): Uint8Array {
  const total = nA * nB;
  const depth = new Uint8Array(total);
  depth.fill(255);
  const queue = new Int32Array(total);
  let head = 0; let tail = 0;
  depth[0] = 0; queue[tail++] = 0;
  while (head < tail) {
    const s = queue[head++];
    const a = (s / nB) | 0; const b = s % nB;
    const d = depth[s] + 1;
    for (let k = 0; k < moves.length; k++) {
      const m = moves[k];
      const ns = moveA[a * 18 + m] * nB + moveB[b * 18 + m];
      if (depth[ns] === 255) { depth[ns] = d; queue[tail++] = ns; }
    }
  }
  return depth;
}

const ALL_MOVES = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
// Phase-2 moves: quarter/half turns of U and D, half turns of R, L, F, B.
const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];

let TW_MOVE: Uint16Array;
let FL_MOVE: Uint16Array;
let SL_MOVE: Uint16Array;
let CP_MOVE: Uint16Array;
let EP_MOVE: Uint16Array;
let SP_MOVE: Uint16Array;
let TS_DEPTH: Uint8Array; // twist x slice
let FS_DEPTH: Uint8Array; // flip x slice
let CS_DEPTH: Uint8Array; // corner perm x slice perm
let ES_DEPTH: Uint8Array; // UD edge perm x slice perm

function initTables(): void {
  TW_MOVE = buildMoveTable(2187, cubeForTwist, (c) => twistIndex(c.co));
  FL_MOVE = buildMoveTable(2048, cubeForFlip, (c) => flipIndex(c.eo));
  SL_MOVE = buildMoveTable(495, cubeForSlice, (c) => sliceIndex(c.ep));
  CP_MOVE = buildMoveTable(40320, cubeForCp, (c) => permIndex(c.cp));
  EP_MOVE = buildMoveTable(40320, cubeForEpUD, (c) => permIndex(c.ep.slice(0, 8)));
  SP_MOVE = buildMoveTable(24, cubeForSlicePerm, (c) => {
    const mid: number[] = [];
    for (let i = 0; i < 12; i++) if (c.ep[i] >= 8) mid.push(c.ep[i] - 8);
    return permIndex(mid);
  });
  TS_DEPTH = buildPairTable(2187, 495, TW_MOVE, SL_MOVE, ALL_MOVES);
  FS_DEPTH = buildPairTable(2048, 495, FL_MOVE, SL_MOVE, ALL_MOVES);
  CS_DEPTH = buildPairTable(40320, 24, CP_MOVE, SP_MOVE, P2_MOVES);
  ES_DEPTH = buildPairTable(40320, 24, EP_MOVE, SP_MOVE, P2_MOVES);
}

// ------------------------------------------------------------------ search
// Node budgets (deterministic). Tuned so 10 cubes fit comfortably in the
// 60 s wall budget on one CPU while still searching for short solutions.
const P1_NODES_PER_DEPTH = 1500000;
const P2_NODES_PER_CANDIDATE = 400000;
const TOTAL_NODES_PER_CUBE = 20000000;
const MAX_CANDIDATES_PER_DEPTH = 120;

let nodesUsed = 0; // nodes spent on the current cube
let nodeCap = 0; // current search's node cap (absolute, in nodesUsed units)

function h1(tw: number, fl: number, sl: number): number {
  const a = TS_DEPTH[tw * 495 + sl];
  const b = FS_DEPTH[fl * 495 + sl];
  return a > b ? a : b;
}
function h2(cp: number, ep: number, sp: number): number {
  const a = CS_DEPTH[cp * 24 + sp];
  const b = ES_DEPTH[ep * 24 + sp];
  return a > b ? a : b;
}

// ---- phase 1: enumerate solutions of length <= bound (IDA*).
// Collects up to `want` distinct move sequences into `out`.
let p1Out: number[][] = [];
let p1Want = 0;
let p1Path: number[] = [];
let p1Aborted = false;
// Scratch space for move ordering, one slice per recursion depth.
const ORD1 = new Int32Array(32 * 18);
const HV1 = new Int32Array(32 * 18);
const ORD2 = new Int32Array(32 * 10);
const HV2 = new Int32Array(32 * 10);

function dfs1(tw: number, fl: number, sl: number, depth: number, bound: number, prevFace: number): boolean {
  nodesUsed++;
  if (nodesUsed >= nodeCap) { p1Aborted = true; return true; }
  const h = h1(tw, fl, sl);
  if (depth + h > bound) return false;
  if (h === 0) {
    p1Out.push(p1Path.slice(0, depth));
    return p1Out.length >= p1Want;
  }
  // Try moves in order of increasing child heuristic: good continuations
  // first, which finds short phase-1 solutions early and prunes the rest.
  const base = depth * 18;
  let n = 0;
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === prevFace) continue;
    const ntw = TW_MOVE[tw * 18 + m]; const nfl = FL_MOVE[fl * 18 + m]; const nsl = SL_MOVE[sl * 18 + m];
    ORD1[base + n] = m; HV1[base + n] = h1(ntw, nfl, nsl); n++;
  }
  for (let i = 1; i < n; i++) {
    const om = ORD1[base + i]; const oh = HV1[base + i]; let j = i - 1;
    while (j >= 0 && HV1[base + j] > oh) { ORD1[base + j + 1] = ORD1[base + j]; HV1[base + j + 1] = HV1[base + j]; j--; }
    ORD1[base + j + 1] = om; HV1[base + j + 1] = oh;
  }
  for (let i = 0; i < n; i++) {
    const m = ORD1[base + i];
    p1Path[depth] = m;
    const stop = dfs1(
      TW_MOVE[tw * 18 + m], FL_MOVE[fl * 18 + m], SL_MOVE[sl * 18 + m],
      depth + 1, bound, (m / 3) | 0,
    );
    if (stop) return true;
  }
  return false;
}

// ---- phase 2: first solution of length <= bound (IDA*), or null.
let p2Path: number[] = [];
let p2Found: number[] | null = null;
let p2Aborted = false;

function dfs2(cp: number, ep: number, sp: number, depth: number, bound: number, prevFace: number): boolean {
  nodesUsed++;
  if (nodesUsed >= nodeCap) { p2Aborted = true; return true; }
  const h = h2(cp, ep, sp);
  if (depth + h > bound) return false;
  if (h === 0) { p2Found = p2Path.slice(0, depth); return true; }
  const base = depth * 10;
  let n = 0;
  for (let k = 0; k < P2_MOVES.length; k++) {
    const m = P2_MOVES[k];
    const face = (m / 3) | 0;
    if (face === prevFace) continue;
    const ncp = CP_MOVE[cp * 18 + m]; const nep = EP_MOVE[ep * 18 + m]; const nsp = SP_MOVE[sp * 18 + m];
    ORD2[base + n] = m; HV2[base + n] = h2(ncp, nep, nsp); n++;
  }
  for (let i = 1; i < n; i++) {
    const om = ORD2[base + i]; const oh = HV2[base + i]; let j = i - 1;
    while (j >= 0 && HV2[base + j] > oh) { ORD2[base + j + 1] = ORD2[base + j]; HV2[base + j + 1] = HV2[base + j]; j--; }
    ORD2[base + j + 1] = om; HV2[base + j + 1] = oh;
  }
  for (let i = 0; i < n; i++) {
    const m = ORD2[base + i];
    p2Path[depth] = m;
    if (dfs2(CP_MOVE[cp * 18 + m], EP_MOVE[ep * 18 + m], SP_MOVE[sp * 18 + m], depth + 1, bound, (m / 3) | 0)) return true;
  }
  return false;
}

// Merge consecutive moves on the same face (R R2 -> R', U U' -> nothing):
// the merged sequence has the same effect on the cube and is never longer.
function combineMoves(moves: number[]): number[] {
  const out: number[] = [];
  for (const m of moves) {
    const f = (m / 3) | 0;
    if (out.length > 0 && ((out[out.length - 1] / 3) | 0) === f) {
      const prev = out[out.length - 1];
      out.length--;
      const total = ((prev % 3) + 1 + (m % 3) + 1) % 4; // quarter turns, mod 4
      if (total === 1) out.push(f * 3);
      else if (total === 2) out.push(f * 3 + 1);
      else if (total === 3) out.push(f * 3 + 2);
    } else {
      out.push(m);
    }
  }
  return out;
}

function solvePhase2(cp: number, ep: number, sp: number, maxDepth: number): number[] | null {
  if (maxDepth > 18) maxDepth = 18; // phase-2 depth never exceeds 18
  const start = h2(cp, ep, sp);
  if (start > maxDepth) return null;
  // One shared node cap for the whole candidate (all bounds together).
  const savedCap = nodeCap;
  nodeCap = attemptLimit > 0
    ? Math.min(attemptLimit, nodesUsed + P2_NODES_PER_CANDIDATE)
    : nodesUsed + P2_NODES_PER_CANDIDATE;
  for (let bound = start; bound <= maxDepth; bound++) {
    p2Found = null;
    p2Aborted = false;
    // Phase 2 is searched without a prevFace restriction: pruning a
    // solution whose first move shares a face with the last phase-1 move
    // turns cheap successes into cap-burning failures (and can lose the
    // solution outright). Any same-face pair at the phase boundary is
    // merged afterwards by combineMoves, which only ever shortens it.
    dfs2(cp, ep, sp, 0, bound, -1);
    if (p2Found !== null) { nodeCap = savedCap; return p2Found; }
    if (p2Aborted) break;
  }
  nodeCap = savedCap;
  return null;
}

// Solve one cube. Returns the best move list found (always a valid solution
// when the search completes; falls back to a wide first-solution search).
// `attemptLimit` (node budget for this attempt) is set by the caller.
let attemptLimit = 0;
function solveCubeAttempt(start: Cubie, bestLen0 = 99): number[] | null {
  const startCoords = coordsOf(start);
  nodesUsed = 0;
  let best: number[] | null = null;
  // Best length already known by the caller (e.g. from an earlier view of
  // the same cube): never search for solutions that long or longer, so a
  // rotation attempt does not waste nodes re-finding a 21-move solution
  // when a 19-move one is already known.
  let bestLen = bestLen0;

  const h1min = h1(startCoords.tw, startCoords.fl, startCoords.sl);
  // Phase A: find the minimal phase-1 depth that has any solution.
  let dmin = -1;
  let firstCands: number[][] = [];
  for (let bound1 = h1min; bound1 <= 13; bound1++) {
    if (nodesUsed >= attemptLimit) break;
    p1Out = [];
    p1Want = MAX_CANDIDATES_PER_DEPTH;
    p1Aborted = false;
    nodeCap = Math.min(attemptLimit, nodesUsed + P1_NODES_PER_DEPTH);
    dfs1(startCoords.tw, startCoords.fl, startCoords.sl, 0, bound1, -1);
    if (p1Out.length > 0) { dmin = bound1; firstCands = p1Out.slice(); break; }
    if (p1Aborted) break; // budget hit before any solution: fall through
  }
  // Phase B: process candidates at dmin, dmin+1, dmin+2 (deeper phase 1
  // usually buys a much shorter phase 2), while budget remains and the
  // best total is still above the 18-move target.
  if (dmin >= 0) {
    for (let extra = 0; extra <= 3; extra++) {
      if (bestLen <= 18) break;
      // Reserve 30% of the attempt budget for the fallback below.
      if (nodesUsed >= attemptLimit * 0.7) break;
      const bound1 = dmin + extra;
      if (bound1 >= bestLen) break;
      let cands: number[][];
      if (extra === 0) {
        cands = firstCands;
      } else {
        p1Out = [];
        p1Want = MAX_CANDIDATES_PER_DEPTH;
        p1Aborted = false;
        nodeCap = Math.min(attemptLimit, nodesUsed + P1_NODES_PER_DEPTH);
        dfs1(startCoords.tw, startCoords.fl, startCoords.sl, 0, bound1, -1);
        cands = p1Out;
      }
      const seen = new Set<string>();
      const uniq: number[][] = [];
      for (const cand of cands) {
        const key = cand.join(',');
        if (!seen.has(key)) { seen.add(key); uniq.push(cand); }
      }
      // Try the most promising candidates first: lowest phase-2 heuristic.
      const scored: { cand: number[]; cc: { cp: number; ep: number; sp: number }; h: number }[] = [];
      for (const cand of uniq) {
        if (cand.length >= bestLen) continue;
        const c = solvedCubie();
        c.cp = start.cp.slice(); c.co = start.co.slice(); c.ep = start.ep.slice(); c.eo = start.eo.slice();
        for (const m of cand) turnMove(c, m);
        const cc = coordsOf(c);
        scored.push({ cand, cc, h: h2(cc.cp, cc.ep, cc.sp) });
      }
      scored.sort((a, b) => a.h - b.h);
      for (const { cand, cc } of scored) {
        if (cand.length >= bestLen) continue;
        if (nodesUsed >= attemptLimit * 0.7) break;
        // Phase-2 depth never exceeds 18. (One extra move of slack was
        // tried here to catch totals that only beat bestLen after the
        // boundary merge, but it costs a whole extra IDA* bound per
        // candidate and measurably wastes the node budget: reverted.)
        const max2 = Math.min(18, bestLen - 1 - cand.length);
        if (max2 < 0) continue;
        const sol2 = solvePhase2(cc.cp, cc.ep, cc.sp, max2);
        if (sol2 !== null) {
          const total = combineMoves(cand.concat(sol2));
          if (total.length < bestLen) { best = total; bestLen = total.length; }
        }
      }
    }
  }

  // Fallback: wide first-solution search, phase 1 up to depth 13.
  if (best === null) {
    for (let bound1 = h1min; bound1 <= 13 && best === null; bound1++) {
      p1Out = []; p1Want = 1; p1Aborted = false;
      nodeCap = attemptLimit;
      dfs1(startCoords.tw, startCoords.fl, startCoords.sl, 0, bound1, -1);
      for (const cand of p1Out) {
        const c = solvedCubie();
        c.cp = start.cp.slice(); c.co = start.co.slice(); c.ep = start.ep.slice(); c.eo = start.eo.slice();
        for (const m of cand) turnMove(c, m);
        const cc = coordsOf(c);
        const sol2 = solvePhase2(cc.cp, cc.ep, cc.sp, 18);
        if (sol2 !== null) { best = combineMoves(cand.concat(sol2)); break; }
      }
    }
  }
  if (best === null) return null;
  best = combineMoves(best);
  if (process.env.DEBUG) console.error('attempt len', best.length, 'nodes', nodesUsed);
  // Internal verification: never emit an unsolved cube.
  const check = solvedCubie();
  check.cp = start.cp.slice(); check.co = start.co.slice(); check.ep = start.ep.slice(); check.eo = start.eo.slice();
  for (const m of best) turnMove(check, m);
  if (!isSolved(check)) return null;
  return best;
}

// The inverse cube: solving it and inverting the solution solves this cube.
function invertCube(c: Cubie): Cubie {
  const inv = solvedCubie();
  for (let i = 0; i < 8; i++) { inv.cp[c.cp[i]] = i; inv.co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { inv.ep[c.ep[i]] = i; inv.eo[c.ep[i]] = c.eo[i]; }
  return inv;
}
function invertMoves(moves: number[]): number[] {
  return moves.slice().reverse().map((m) => {
    const f = (m / 3) | 0; const p = m % 3;
    return f * 3 + (p === 0 ? 2 : p === 2 ? 0 : 1);
  });
}

// ---- whole-cube rotations, via 3D coordinates of facelets.
// For each face: outward normal n, picture-right u, picture-down v.
const FACE_N = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
const FACE_U = [[1, 0, 0], [0, 0, -1], [1, 0, 0], [1, 0, 0], [0, 0, 1], [-1, 0, 0]];
const FACE_V = [[0, 0, 1], [0, -1, 0], [0, -1, 0], [0, 0, -1], [0, -1, 0], [0, -1, 0]];

type Rot = { axis: number[]; sign: number[] }; // new[i] = sign[i] * old[axis[i]]
function applyRot(r: Rot, v: number[]): number[] {
  return [r.sign[0] * v[r.axis[0]], r.sign[1] * v[r.axis[1]], r.sign[2] * v[r.axis[2]]];
}
function rotInverse(r: Rot): Rot {
  const axis = [0, 0, 0]; const sign = [0, 0, 0];
  for (let i = 0; i < 3; i++) { axis[r.axis[i]] = i; sign[r.axis[i]] = r.sign[i]; }
  return { axis, sign };
}
function allRotations(): Rot[] {
  const out: Rot[] = [];
  const perms = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
  const parity = [1, -1, -1, 1, 1, -1];
  for (let pi = 0; pi < 6; pi++) {
    for (let mask = 0; mask < 8; mask++) {
      const sign = [0, 0, 0];
      let prod = 1;
      for (let i = 0; i < 3; i++) { sign[i] = (mask >> i) & 1 ? -1 : 1; prod *= sign[i]; }
      if (prod * parity[pi] !== 1) continue;
      out.push({ axis: perms[pi].slice(), sign });
    }
  }
  return out;
}
// Rotate a facelet string; returns the rotated string and, for each face
// f' of the rotated cube, the face f of the original cube whose turn a
// turn of f' corresponds to (moves map back through this).
function rotateFacelets(s: string, r: Rot): { s: string; faceMap: number[] } {
  const out = new Array<string>(54);
  const faceMap = new Array<number>(6);
  const rename = new Array<string>(6);
  for (let f = 0; f < 6; f++) {
    const nn = applyRot(r, FACE_N[f]);
    for (let g = 0; g < 6; g++) {
      if (FACE_N[g][0] === nn[0] && FACE_N[g][1] === nn[1] && FACE_N[g][2] === nn[2]) { faceMap[g] = f; rename[f] = FACES[g]; }
    }
  }
  for (let f = 0; f < 6; f++) {
    for (let row = 0; row < 3; row++) {
      for (let col = 0; col < 3; col++) {
        const p = [0, 0, 0];
        for (let i = 0; i < 3; i++) p[i] = FACE_N[f][i] + (col - 1) * FACE_U[f][i] + (row - 1) * FACE_V[f][i];
        const p2 = applyRot(r, p);
        const n2 = applyRot(r, FACE_N[f]);
        let g = -1;
        for (let h = 0; h < 6; h++) if (FACE_N[h][0] === n2[0] && FACE_N[h][1] === n2[1] && FACE_N[h][2] === n2[2]) g = h;
        const d = [p2[0] - n2[0], p2[1] - n2[1], p2[2] - n2[2]];
        const col2 = 1 + d[0] * FACE_U[g][0] + d[1] * FACE_U[g][1] + d[2] * FACE_U[g][2];
        const row2 = 1 + d[0] * FACE_V[g][0] + d[1] * FACE_V[g][1] + d[2] * FACE_V[g][2];
        out[9 * g + row2 * 3 + col2] = rename[FACES.indexOf(s[9 * f + row * 3 + col])];
      }
    }
  }
  return { s: out.join(''), faceMap };
}

// Solve a cube by trying several equivalent views of it (the cube itself,
// its inverse, and whole-cube rotations) and keeping the shortest solution.
// Node budget is shared across attempts; attempts stop once the best is
// 18 moves or better.
function solveCube(start: Cubie, facelets: string): number[] {
  let best: number[] | null = null;
  let bestLen = 99;
  const totalBudget = TOTAL_NODES_PER_CUBE;
  let spent = 0;
  const runAttempt = (c: Cubie, budget: number, mapBack: (m: number[]) => number[]): void => {
    if (bestLen <= 18) return;
    if (spent >= totalBudget) return;
    const b = Math.min(budget, totalBudget - spent);
    attemptLimit = b;
    nodesUsed = 0;
    const sol = solveCubeAttempt(c, bestLen);
    spent += nodesUsed;
    if (sol !== null) {
      const mapped = mapBack(sol);
      if (mapped.length < bestLen) {
        best = mapped; bestLen = mapped.length;
        if (process.env.DEBUG) console.error('  attempt improved to', bestLen, 'spent', spent);
      }
    }
  };
  const identity = (m: number[]): number[] => m;
  runAttempt(start, 5000000, identity);
  if (best === null || bestLen > 18) runAttempt(invertCube(start), 5000000, invertMoves);
  if (bestLen > 18) {
    const rots = allRotations();
    // Skip the identity rotation (axis 0,1,2 with all + signs).
    for (const r of rots) {
      if (bestLen <= 18 || spent >= totalBudget) break;
      if (r.axis[0] === 0 && r.axis[1] === 1 && r.axis[2] === 2 && r.sign[0] === 1 && r.sign[1] === 1 && r.sign[2] === 1) continue;
      const { s, faceMap } = rotateFacelets(facelets, r);
      const rc = fromFacelets(s);
      if (rc === null) continue;
      const mapBack = (moves: number[]): number[] => moves.map((m) => faceMap[(m / 3) | 0] * 3 + (m % 3));
      runAttempt(rc, 1500000, mapBack);
    }
  }
  if (best === null) {
    // Emergency: no attempt produced anything (should not happen). Spend a
    // large node budget on the original cube alone; a valid solution is
    // worth far more than the extra time.
    attemptLimit = 100000000;
    nodesUsed = 0;
    const sol = solveCubeAttempt(start);
    if (sol !== null) { best = sol; bestLen = sol.length; }
  }
  if (best === null) throw new Error('no solution found');
  best = combineMoves(best);
  if (process.env.DEBUG) console.error('solved len', best.length, 'spent nodes', spent);
  const check = solvedCubie();
  check.cp = start.cp.slice(); check.co = start.co.slice(); check.ep = start.ep.slice(); check.eo = start.eo.slice();
  for (const m of best) turnMove(check, m);
  if (!isSolved(check)) throw new Error('internal verification failed');
  return best;
}

// -------------------------------------------------------------------- main
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

initTables();
for (const ent of readdirSync(I, { withFileTypes: true }).sort((a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0))) {
  if (!ent.isDirectory()) continue;
  const id = ent.name;
  const text = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const cube = fromFacelets(text);
  if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
  // Fail hard on any solve failure: a silent empty answer would hide a
  // real bug, and every graded cube is valid so this must never trigger.
  const moves = solveCube(cube, text);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.map(MOVE_NAME).join(' ') + '\n');
}

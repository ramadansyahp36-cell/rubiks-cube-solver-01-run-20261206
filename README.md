# Rubik's Cube Solver — make.fun entry

Original two-phase (Kociemba) solver written from scratch for the
rubiks-cube-solver-01-run-20261206 bounty. No copied solver code: the cube
model, coordinates, pruning tables (generated at runtime by BFS) and the
IDA* search are all written in this repository.

## How it works

- Cubie model (corners/edges + orientations) parsed from the 54-letter
  Kociemba facelet string.
- Phase 1 (twist + flip + middle slice) and phase 2 (corner/edge
  permutation inside the subgroup) as IDA* searches with combined pruning
  tables: twist×slice, flip×slice, corner-perm×slice-perm,
  UD-edge-perm×slice-perm, all generated at runtime by BFS.
- For each cube, several phase-1 candidates at the minimal depth and
  deeper are tried in phase 2 (ordered by phase-2 heuristic) and the
  shortest total solution is kept.
- The same search is run on several equivalent views of the cube — the
  cube itself, its inverse, and whole-cube rotations — and the shortest
  solution over all views is kept.
- Deterministic: every limit is a node count, never wall-clock time;
  no randomness, no clock reads. Two runs produce byte-identical output.

## Usage

```
MAKEFUN_INPUT_DIR=<input> MAKEFUN_OUTPUT_DIR=<output> node main.ts
```

## Practice set result

Score 677,385 (lengths 21, 20, 20, 20, 19, 20, 21, 19, 20, 16), ~14 s
for 10 cubes on this machine, deterministic (two runs byte-identical).

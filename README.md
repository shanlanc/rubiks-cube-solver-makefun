# Rubik's Cube solver — make.fun `rubiks-cube-solver-01` entry

A self-contained two-phase (Kociemba) solver in a single `main.ts` (Node 22, no
dependencies, Node built-ins only). It reads a set of 10 scrambled cubes from
`/input/<id>/cube.txt` (or `$MAKEFUN_INPUT_DIR`) and writes `/output/<id>/solution.txt`
(or `$MAKEFUN_OUTPUT_DIR`), creating the output directories.

## How it works

The cube is kept in the standard cubie model (corners URF…DRB, edges UR…BR; facelet
strings in Kociemba's order). All move and pruning tables are generated at startup by
breadth-first search from the solved cube — nothing is loaded from disk.

- **Pass 1 — a valid answer for every cube.** IDA* phase 1 into the subgroup
  G1 = ⟨U, D, R2, L2, F2, B2⟩ (twist = flip = slice = 0), guided by the (slice, flip) and
  (slice, twist) distance tables; then IDA* phase 2 inside G1 with its 10 moves, guided
  by the (cornerPerm, slicePerm) and (edgePerm, slicePerm) tables. These answers are
  written out before any optimisation starts.
- **Pass 2 — shortening.** For growing phase-1 lengths, every phase-1 endpoint is
  enumerated and each runs phase 2 with a depth cap that only accepts a strictly
  shorter total; each phase-2 attempt has its own node sub-budget so one stubborn
  endpoint cannot starve the rest. Enumeration is pruned two ways:
  - phase-1 bounds: max of the (slice, flip), (slice, twist) and (twist, flip) pair
    distances — the prefix must still be able to reach G1 in the allotted length;
  - total bounds: the corner-permutation, slice-sorted and (twist, flip) distances of
    the current state lower-bound the moves *any* completion from that state needs,
    so a subtree that cannot beat the incumbent solution is cut immediately.
  The inverse cube is improved the same way (its two-phase tree is different and often
  shorter); the better solution, inverted back, wins.

## Determinism and limits

All search budgets are node counters — the program never reads the clock, the network,
or anything outside the input/output directories, so two executions on the same set
produce byte-identical outputs. Budgets are sized so the whole set finishes far inside
the grading limits (60 s wall, 1 CPU, 512 MB): locally (1 CPU) the practice set takes
≈ 10 s and ≈ 150 MB peak.

## Local check

Against the competition kit:

```
MAKEFUN_INPUT_DIR=<kit>/practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
MAKEFUN_OUTPUT_DIR=out MAKEFUN_REFERENCE_DIR=<kit>/practice/reference \
  MAKEFUN_SCORES_DIR=scores node <kit>/program/scorer/score.ts
```

Practice-set result: **667,388** (solutions of 18–21 moves) against the house
baseline's 585,405 (20–22 moves), both scored with the kit's own scorer.

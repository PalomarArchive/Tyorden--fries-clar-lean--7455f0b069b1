# An 11-cell polyomino whose only Fries structure holds no largest Clar set, checked in Lean 4

**Author:** Tyler Satchel Orden, independent researcher, Los Angeles; ORCID 0009-0004-9205-7422.

Lean 4 proof of counted facts about one explicit plane bipartite graph, the polyomino of 11 unit squares ("cells") of Zenodo record 10.5281/zenodo.24064869. A perfect matching of the graph makes a cell alternating when both horizontal sides or both vertical sides of the cell are in the matching. The Fries number is the largest number of alternating cells of one perfect matching. The Clar number is the largest number of pairwise vertex-disjoint alternating cells of one perfect matching. The question whether every perfectly matchable plane bipartite graph has a largest Clar set that extends to a largest Fries set is one that Bérczi-Kovács and Frank call still open; the statement is a popular conjecture that they cite. With the face structure described below (checked by program, not by Lean), this graph is a counterexample to it: its Fries number is 8, reached by exactly one perfect matching, and the alternating cells of that matching contain at most 4 pairwise disjoint cells, while its Clar number is 5. No `native_decide` is used, and no proof uses `sorry` (only `Challenge.lean`, the registry's statement file, has a `sorry` placeholder, by design). The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`. No person has refereed the proof or the statement.

## What is proved in Lean

One theorem, `FriesClar.fries_clar_polyomino` (file `FriesClar/Proof.lean`), for the graph given by its explicit cell list, vertex set `V` (the cell corners) and edge set `E` (the cell sides):

1. there is a perfect matching with 8 alternating cells;
2. every perfect matching has at most 8 alternating cells (so the Fries number is 8);
3. any two perfect matchings with 8 alternating cells are equal (exactly one matching reaches 8);
4. there is a perfect matching with a set of 5 pairwise vertex-disjoint alternating cells;
5. every perfect matching has at most 5 pairwise vertex-disjoint alternating cells (so the Clar number is 5);
6. in a perfect matching with 8 alternating cells, every set of pairwise vertex-disjoint alternating cells has at most 4 cells.

Reading the 11 cells as the inner faces (see below), no largest Clar set is contained in a largest Fries set. The proof lists all perfect matchings with an enumerator that is proved complete in Lean (`enum_complete`); the list has 116 members (`anchor_116` in `FriesClar/Anchors.lean`, which also checks 24 vertices, 34 edges and one Clar set of size 5). The counts are then computed by Lean's kernel (`decide +kernel`).

## What is NOT proved in Lean

- That the bounded faces of the plane graph are exactly the 11 cells, and that the graph is 2-connected, bipartite and plane. Lean works with the vertex list, the edge list and the cells, and the definition of "alternating cell" refers to the 11 cells. That these are the inner faces of a plane embedding was checked by a program (`check_faces.py`, in version 2 of the Zenodo record; all versions: 10.5281/zenodo.24064868), not by Lean.
- Nothing about any other graph, and nothing about benzenoids or chemistry.
- That nobody has given a counterexample to a related statement elsewhere. (For fullerenes, which are not bipartite, Hartung, J. Math. Chem. 52 (2014) 990 to 1006, already gave a counterexample.)

## Build

Lean 4.35.0 (`leanprover/lean4:v4.35.0`) and Mathlib v4.35.0 (commit 56a00585 in lake-manifest.json). The kernel computation in `FriesClar/Proof.lean` takes several minutes (the full clean build took 17 minutes on the author's machine, BUILD_LOG.txt).

```
lake exe cache get
lake build
lake env lean Axioms.lean
lake env lean --run tools/CompareStatements.lean $(cat tools/compare_names.txt)
```

`lake build` builds the libraries `FriesClar`, `Challenge` and `Solution`; the one `sorry` warning comes from `Challenge.lean` and is intended (it holds the statement only). On the author's machine the build reused an already built Mathlib v4.35.0 (`.lake/packages` is a local link to it, not committed) with network access denied (BUILD_LOG.txt).

## Files

- `FriesClar/Proof.lean` (definitions, enumerator, proofs), `FriesClar/Anchors.lean` (checks of the definitions; not imported by `Solution.lean`), `FriesClar.lean` (imports the proof).
- Registry files: `Challenge.lean` (the definitions and the statement with `sorry`; imports only Mathlib), `Solution.lean` (imports `FriesClar`; adds no declaration), `comparator.json` (the compared theorem and the three permitted axioms), `formalization.yaml` (registry metadata, v0.4), `LICENSE` (MIT).
- `Axioms.lean` (prints the axioms of the theorem), `tools/CompareStatements.lean` (a local stand-in for Comparator: checks that the compared theorem has the same type in Challenge and Solution, that every constant behind it is identical in both, and that its proof uses only the three permitted axioms; it does not replay proofs through a kernel), `tools/compare_names.txt`, `BUILD_LOG.txt`.

## Checks run on the author's machine

See BUILD_LOG.txt for the commands and their output: `lake build`, the axioms of the theorem, the statement comparison, a search for forbidden commands, and a diff of the statement against the source statement file. `lake comparator` (the registry's checker) needs Linux and was not run locally.

## Source of the question and of the graph

E. Bérczi-Kovács and A. Frank, "A network flow approach to a common generalization of Clar and Fries numbers", Discrete Mathematics 347 (2024), article 114145, doi:10.1016/j.disc.2024.114145 (arXiv:2307.03285). The graph is the 11-square polyomino described in the public record doi:10.5281/zenodo.24064869 (cells with lower-left corners (0,0), (1,-2), (1,-1), (1,0), (1,1), (2,0), (3,-2), (3,-1), (3,0), (3,1), (4,0)).

## Use of AI

Claude (Anthropic), a large language model, assisted this work under my direction: it wrote and ran the search and checking code, checked the results and the literature, and assisted with the writing throughout; the text is my own and I take full responsibility for it.

## License

MIT for everything in this repository, including the cell list written into the Lean files.

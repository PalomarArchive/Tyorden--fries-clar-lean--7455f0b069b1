module

public import FriesClar

/-!
# Solution: an 11-cell polyomino with Fries number 8 and Clar number 5

This module imports the proofs. It adds no declaration of its own: every declaration of
`Challenge.lean` is already in the imported modules under the same name.

* The definitions (`FriesClar.cells`, `FriesClar.V`, `FriesClar.E`, `FriesClar.IsPerfectMatching`,
  `FriesClar.alt`, `FriesClar.PairwiseDisjointCells` and the helpers they use) are in
  `FriesClar/Proof.lean`, word for word as in `Challenge.lean`.
* `FriesClar.fries_clar_polyomino` is proved in `FriesClar/Proof.lean`: a list of all perfect
  matchings is produced by an enumerator proved complete, and the counts are computed by the
  kernel (`decide +kernel`).

Comparator checks that the compared theorem here has the same statement as in `Challenge.lean`,
built on the same definitions, and that its proof uses only `propext`, `Quot.sound` and
`Classical.choice`.
-/

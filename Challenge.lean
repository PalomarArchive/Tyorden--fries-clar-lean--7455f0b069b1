module

public import Mathlib

@[expose] public section

/-!
Dec 12 2026. Statement only (proof is `sorry`).
Source of the question: E. Bérczi-Kovács and A. Frank, Discrete Mathematics 347 (2024),
doi:10.1016/j.disc.2024.114145: whether every perfectly matchable plane bipartite graph has a
largest Clar set that extends to a largest Fries set is open. The object: the 11-square polyomino
of Zenodo record 10.5281/zenodo.24064869 (unit cells listed below).

A polyomino is a plane bipartite graph: vertices are the cell corners, edges the cell sides,
bounded faces the cells (this polyomino has no holes). A perfect matching `M` makes a cell
alternating when both horizontal sides or both vertical sides of the cell lie in `M`
(the 4-cycle bounding the cell then alternates between matched and unmatched edges).
Fries number: the most alternating cells of one perfect matching.
Clar number: the most pairwise vertex-disjoint alternating cells of one perfect matching.
-/

namespace FriesClar

abbrev Pt := ℤ × ℤ

/-- The 11 unit cells, each named by its lower-left corner. -/
def cells : Finset Pt :=
  {(0, 0), (1, -2), (1, -1), (1, 0), (1, 1), (2, 0), (3, -2), (3, -1), (3, 0), (3, 1), (4, 0)}

def bottom (c : Pt) : Finset Pt := {(c.1, c.2), (c.1 + 1, c.2)}
def top (c : Pt) : Finset Pt := {(c.1, c.2 + 1), (c.1 + 1, c.2 + 1)}
def left (c : Pt) : Finset Pt := {(c.1, c.2), (c.1, c.2 + 1)}
def right (c : Pt) : Finset Pt := {(c.1 + 1, c.2), (c.1 + 1, c.2 + 1)}

def corners (c : Pt) : Finset Pt :=
  {(c.1, c.2), (c.1 + 1, c.2), (c.1, c.2 + 1), (c.1 + 1, c.2 + 1)}

/-- Vertices: all cell corners. Edges: all cell sides (as 2-element sets of points). -/
def V : Finset Pt := cells.biUnion corners
def E : Finset (Finset Pt) :=
  cells.biUnion (fun c => {bottom c, top c, left c, right c})

/-- `M` is a perfect matching: a set of edges such that every vertex lies in exactly one. -/
def IsPerfectMatching (M : Finset (Finset Pt)) : Prop :=
  M ⊆ E ∧ ∀ v ∈ V, (M.filter (fun e => v ∈ e)).card = 1

/-- The cells made alternating by `M`. -/
def alt (M : Finset (Finset Pt)) : Finset Pt :=
  cells.filter (fun c => (bottom c ∈ M ∧ top c ∈ M) ∨ (left c ∈ M ∧ right c ∈ M))

/-- A set of cells is pairwise vertex-disjoint. -/
def PairwiseDisjointCells (F : Finset Pt) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (corners a) (corners b)

/-- Fries number 8, attained by exactly one perfect matching; Clar number 5; and the
alternating cells of that one matching contain no 5 pairwise disjoint cells. -/
theorem fries_clar_polyomino :
    -- the Fries number is 8 ...
    (∃ M, IsPerfectMatching M ∧ (alt M).card = 8) ∧
    (∀ M, IsPerfectMatching M → (alt M).card ≤ 8) ∧
    -- ... reached by exactly one perfect matching
    (∀ M₁ M₂, IsPerfectMatching M₁ → IsPerfectMatching M₂ →
        (alt M₁).card = 8 → (alt M₂).card = 8 → M₁ = M₂) ∧
    -- the Clar number is 5
    (∃ M F, IsPerfectMatching M ∧ F ⊆ alt M ∧ PairwiseDisjointCells F ∧ F.card = 5) ∧
    (∀ M F, IsPerfectMatching M → F ⊆ alt M → PairwiseDisjointCells F → F.card ≤ 5) ∧
    -- no largest Clar set lies inside a largest Fries set
    (∀ M F, IsPerfectMatching M → (alt M).card = 8 → F ⊆ alt M →
        PairwiseDisjointCells F → F.card ≤ 4) := sorry

end FriesClar

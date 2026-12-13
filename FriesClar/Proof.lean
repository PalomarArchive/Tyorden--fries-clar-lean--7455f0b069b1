module

public import Mathlib

@[expose] public section

/-!
Dec 12 2026. Proof file.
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


/-! ## Proof machinery  -/

/-- All perfect matchings of the vertices in `W`: match the first free vertex `v` along each
edge `e` that lies inside `W`, then recurse on the vertices outside `e`. -/
def enum : ℕ → List Pt → Finset (Finset (Finset Pt))
  | _, [] => {∅}
  | 0, _ :: _ => ∅
  | f + 1, v :: W =>
    (E.filter (fun e => v ∈ e ∧ ∀ x ∈ e, x ∈ v :: W)).biUnion
      (fun e => (enum f ((v :: W).filter (fun x => decide (x ∉ e)))).image (insert e))

theorem E_nonempty : ∀ e ∈ E, e.Nonempty := by decide

theorem enum_complete : ∀ (f : ℕ) (W : List Pt) (M : Finset (Finset Pt)),
    W.length ≤ f → M ⊆ E → (∀ e ∈ M, ∀ x ∈ e, x ∈ W) →
    (∀ v ∈ W, (M.filter (fun e => v ∈ e)).card = 1) → M ∈ enum f W := by
  intro f
  induction f with
  | zero =>
    intro W M hl hE hin hv
    cases W with
    | cons v W => simp at hl
    | nil =>
      have : M = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro e he
        obtain ⟨x, hx⟩ := E_nonempty e (hE he)
        simpa using hin e he x hx
      subst this; simp [enum]
  | succ f ih =>
    intro W M hl hE hin hv
    cases W with
    | nil =>
      have : M = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro e he
        obtain ⟨x, hx⟩ := E_nonempty e (hE he)
        simpa using hin e he x hx
      subst this; simp [enum]
    | cons v W =>
      obtain ⟨e, he⟩ := Finset.card_eq_one.1 (hv v (by simp))
      have hmem : e ∈ M.filter (fun e => v ∈ e) := by rw [he]; exact Finset.mem_singleton_self e
      have heM : e ∈ M := (Finset.mem_filter.1 hmem).1
      have hve : v ∈ e := (Finset.mem_filter.1 hmem).2
      -- uniqueness at any vertex
      have uniq : ∀ x ∈ v :: W, ∀ a ∈ M, ∀ b ∈ M, x ∈ a → x ∈ b → a = b := by
        intro x hx a ha b hb hxa hxb
        obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (hv x hx)
        have h1 : a ∈ M.filter (fun e => x ∈ e) := Finset.mem_filter.2 ⟨ha, hxa⟩
        have h2 : b ∈ M.filter (fun e => x ∈ e) := Finset.mem_filter.2 ⟨hb, hxb⟩
        rw [hc, Finset.mem_singleton] at h1 h2
        rw [h1, h2]
      set W' := (v :: W).filter (fun x => decide (x ∉ e)) with hW'
      have hM' : M.erase e ∈ enum f W' := by
        apply ih
        · rw [hW', List.filter_cons_of_neg (by simpa using hve)]
          have := List.length_filter_le (fun x => decide (x ∉ e)) W
          simp at hl; omega
        · exact fun a ha => hE (Finset.mem_of_mem_erase ha)
        · intro a ha x hx
          have haM := Finset.mem_of_mem_erase ha
          have hane := Finset.ne_of_mem_erase ha
          have hxW := hin a haM x hx
          rw [hW', List.mem_filter]
          refine ⟨hxW, ?_⟩
          simp only [decide_eq_true_eq]
          intro hxe
          exact hane (uniq x hxW a haM e heM hx hxe)
        · intro u hu
          rw [hW', List.mem_filter] at hu
          obtain ⟨huW, hue⟩ := hu
          simp only [decide_eq_true_eq] at hue
          rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
          · exact hv u huW
          · intro h; exact hue (Finset.mem_filter.1 h).2
      have hcand : e ∈ E.filter (fun e => v ∈ e ∧ ∀ x ∈ e, x ∈ v :: W) :=
        Finset.mem_filter.2 ⟨hE heM, hve, hin e heM⟩
      simp only [enum, Finset.mem_biUnion, Finset.mem_image]
      exact ⟨e, hcand, M.erase e, hM', Finset.insert_erase heM⟩

/-- The vertex list. -/
def VL : List Pt :=
  [(0,0),(1,0),(0,1),(1,1),(1,-2),(2,-2),(1,-1),(2,-1),(2,0),(1,2),(2,2),(2,1),(3,0),(3,1),
   (3,-2),(4,-2),(3,-1),(4,-1),(4,0),(3,2),(4,2),(4,1),(5,0),(5,1)]

theorem V_eq : V = VL.toFinset := by decide

def PMs : Finset (Finset (Finset Pt)) := enum 24 VL

theorem pm_mem (M : Finset (Finset Pt)) (h : IsPerfectMatching M) : M ∈ PMs := by
  obtain ⟨hE, hv⟩ := h
  have hVL : ∀ x, x ∈ VL ↔ x ∈ V := by intro x; rw [V_eq, List.mem_toFinset]
  apply enum_complete 24 VL M (by decide) hE
  · intro e he x hx
    have hx' : x ∈ V := by
      have heE := hE he
      have : ∀ e ∈ E, ∀ x ∈ e, x ∈ V := by decide
      exact this e heE x hx
    exact (hVL x).2 hx'
  · intro v hv'; exact hv v ((hVL v).1 hv')

set_option maxHeartbeats 0 in
theorem PMs_sound : ∀ M ∈ PMs, M ⊆ E ∧ ∀ v ∈ VL, (M.filter (fun e => v ∈ e)).card = 1 := by
  decide +kernel

theorem PMs_pm (M : Finset (Finset Pt)) (h : M ∈ PMs) : IsPerfectMatching M := by
  obtain ⟨h1, h2⟩ := PMs_sound M h
  refine ⟨h1, fun v hv => h2 v ?_⟩
  rw [V_eq, List.mem_toFinset] at hv; exact hv

set_option maxHeartbeats 0 in
theorem c_max8 : ∀ M ∈ PMs, (alt M).card ≤ 8 := by decide +kernel
set_option maxHeartbeats 0 in
theorem c_ex8 : ∃ M ∈ PMs, (alt M).card = 8 := by decide +kernel
set_option maxHeartbeats 0 in
theorem c_uniq : ∀ M₁ ∈ PMs, ∀ M₂ ∈ PMs, (alt M₁).card = 8 → (alt M₂).card = 8 → M₁ = M₂ := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem c_clar_ex : ∃ M ∈ PMs, ∃ F ∈ (alt M).powerset,
    (∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (corners a) (corners b)) ∧ F.card = 5 := by decide +kernel
set_option maxHeartbeats 0 in
theorem c_clar_max : ∀ M ∈ PMs, ∀ F ∈ (alt M).powerset,
    (∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (corners a) (corners b)) → F.card ≤ 5 := by decide +kernel
set_option maxHeartbeats 0 in
theorem c_fries_clar : ∀ M ∈ PMs, (alt M).card = 8 → ∀ F ∈ (alt M).powerset,
    (∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (corners a) (corners b)) → F.card ≤ 4 := by decide +kernel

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
        PairwiseDisjointCells F → F.card ≤ 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨M, hM, h8⟩ := c_ex8; exact ⟨M, PMs_pm M hM, h8⟩
  · intro M hM; exact c_max8 M (pm_mem M hM)
  · intro M₁ M₂ h1 h2 e1 e2; exact c_uniq M₁ (pm_mem M₁ h1) M₂ (pm_mem M₂ h2) e1 e2
  · obtain ⟨M, hM, F, hF, hd, h5⟩ := c_clar_ex
    exact ⟨M, F, PMs_pm M hM, Finset.mem_powerset.1 hF, hd, h5⟩
  · intro M F hM hF hd; exact c_clar_max M (pm_mem M hM) F (Finset.mem_powerset.2 hF) hd
  · intro M F hM h8 hF hd
    exact c_fries_clar M (pm_mem M hM) h8 F (Finset.mem_powerset.2 hF) hd

end FriesClar

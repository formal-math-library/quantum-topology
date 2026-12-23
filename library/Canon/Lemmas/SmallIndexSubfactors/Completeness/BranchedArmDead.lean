import Canon.Lemmas.SmallIndexSubfactors.Obstructions.BranchedArm
import Canon.Lemmas.SmallIndexSubfactors.Vines.Leaf

/-!
# States with a forked branch at a quadruple point of depth three

The test `SmallIndexSubfactors.branchedArmDead` accepts a state recorded from the base whose
first graph is a chain of two edges, three vertices with one edge each to its end and, at depth
`4`, two vertices with one edge each to the same one of the three and to no other. No standard
λ-lattice of squared modulus in `(4, 5)` has such a truncation.

## Main results

* `SmallIndexSubfactors.false_of_branchedArmDead`: soundness of the test.
-/

open Subfactor.Gap SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

namespace SmallIndexSubfactors

/-- The test on a state with `r` chain edges. -/
def branchedArmDead (r : ℕ) (s : List LevelUnits) : Bool :=
  r == 2 && Nat.ble 4 s.length && (s.getD 2 (.even [] [])).leftRows == [[1], [1], [1]] &&
    let rows := (s.getD 3 (.even [] [])).leftRows
    rows == [[1, 0, 0], [1, 0, 0]] || rows == [[0, 1, 0], [0, 1, 0]] ||
      rows == [[0, 0, 1], [0, 0, 1]]

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- A weight of a standard λ-lattice is `1`, `√2` or at least `8 / 5`. -/
theorem wt_eq_one_or_sqrt_two_or_le {L : LambdaLattice 𝔄} (hst : L.IsStandard)
    (v : L.PrincipalVertex) :
    L.wgraph.wt v = 1 ∨ L.wgraph.wt v = √2 ∨ 8 / 5 ≤ L.wgraph.wt v := by
  by_cases h : L.wgraph.wt v ^ 2 < 3
  · rcases wt_cases_of_sq_lt_three hst v h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · refine .inr (.inr ?_)
      rw [h]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  · refine .inr (.inr ?_)
    nlinarith [(L.isGraded_wgraph hst).one_le_wt v, not_lt.1 h]

/-- **Soundness of the test.** The offset is `0`, as it is for every run from two chain edges
when the translated runs start later. -/
theorem false_of_branchedArmDead {L : LambdaLattice 𝔄} (hst : L.IsStandard)
    (h4 : 4 < L.modulus ^ 2) (h5 : L.modulus ^ 2 < 5)
    {D : DepthMatching L.wgraph L.dual.wgraph} {m r : ℕ} (hmr : m = 0 ∨ 3 ≤ r)
    {c : ℕ → L.PrincipalVertex} (hc : L.wgraph.IsChainOf (m + r + 1) c)
    {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
    {s : List LevelUnits} (h : IsTruncationFrom D m lv lv' s)
    (hdead : branchedArmDead r s = true) : False := by
  simp only [branchedArmDead, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at hdead
  obtain ⟨⟨⟨rfl, hlen⟩, h3⟩, h4'⟩ := hdead
  obtain rfl : m = 0 := hmr.resolve_right (by norm_num)
  rw [List.getD_eq_getElem _ _ (show 2 < s.length by omega)] at h3
  rw [List.getD_eq_getElem _ _ (show 3 < s.length by omega)] at h4'
  rw [(h.describes 2 (by omega)).rows_eq.1,
    levelList_eq_chain hc (by norm_num) (h.isLevelList_left 2 (by omega))] at h3
  rw [(h.describes 3 (by omega)).rows_eq.1] at h4'
  have hl := h.isLevelList_left 3 (by omega)
  have hl' := h.isLevelList_left 4 (by omega)
  rw [Nat.zero_add] at hl hl'
  simp only [Nat.zero_add] at h3 h4'
  obtain ⟨P, B, C, hPBC⟩ : ∃ P B C, lv 3 = [P, B, C] :=
    List.length_eq_three.1 (by simpa using congrArg List.length h3)
  obtain ⟨x, y, hxy⟩ : ∃ x y, lv 4 = [x, y] :=
    List.length_eq_two.1 (by
      rcases h4' with (h | h) | h <;> simpa using congrArg List.length h)
  rw [hPBC] at hl h4' h3
  rw [hxy] at hl' h4'
  simp only [List.map_cons, List.map_nil, List.cons.injEq, levelRow, and_true] at h3 h4'
  have hperm : ∀ {a b e : L.PrincipalVertex}, ([P, B, C] : List _).Perm [a, b, e] →
      IsLevelList L.wgraph 3 [a, b, e] := fun hp =>
    ⟨hp.nodup_iff.1 hl.1, fun v => by rw [← hp.mem_iff]; exact hl.2 v⟩
  have key : ∀ {a b e : L.PrincipalVertex}, ([P, B, C] : List _).Perm [a, b, e] →
      L.wgraph.adj (c 2) a = 1 → L.wgraph.adj (c 2) b = 1 → L.wgraph.adj (c 2) e = 1 →
      levelRow L.wgraph [a, b, e] x = [1, 0, 0] → levelRow L.wgraph [a, b, e] y = [1, 0, 0] →
      False := fun hp ha hb he hx hy =>
    false_of_branched_arm (L.isGraded_wgraph hst) L.modulus_pos h4 h5
      (wt_eq_one_or_sqrt_two_or_le hst) hc (hperm hp) hl' ha hb he hx hy
  obtain ⟨pP, pB, pC⟩ := h3
  rcases h4' with (h | h) | h
  · exact key (List.Perm.refl _) pP pB pC (by simp [levelRow, h]) (by simp [levelRow, h])
  · exact key (List.Perm.swap B P [C]) pB pP pC (by simp [levelRow, h]) (by simp [levelRow, h])
  · refine key (a := C) (b := P) (e := B) ?_ pC pP pB (by simp [levelRow, h])
      (by simp [levelRow, h])
    exact (List.perm_append_comm (l₁ := [P, B]) (l₂ := [C]))

end SmallIndexSubfactors

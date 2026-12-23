import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.TripleSquare
import Canon.Lemmas.SmallIndexSubfactors.Completeness.CrossDead

/-!
# Pairs of branches without common neighbour in a truncation

In a truncation that branches in two vertices on either side behind `r` chain edges, the numbers
of edges and of twisted edges from the branches to the next depth are read off the state. A
vanishing product of two columns says that the two branches have no common neighbour there.

## Main results

* `FarTopology.Subf.forall_mul_twistedAdj_eq_zero`: branches with orthogonal columns.
* `FarTopology.Subf.sq_le_of_truncation`: the square inequality, read from a truncation.
-/

namespace FarTopology.Subf

open GapArithmetic Subfactor.Gap SmallIndexSubfactors SmallIndexSubfactors.Enumeration
  SmallIndexSubfactors.Vines

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- Two branches whose columns in the state have product zero have no common neighbour one depth
up. -/
theorem forall_mul_twistedAdj_eq_zero (hst : L.IsStandard) {m r : ℕ}
    {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
    {s : List LevelUnits} (h : IsTruncationFrom (depthMatching L hst) m lv lv' s)
    (hr : r + 2 ≤ s.length) {A₀ A₁ : L.PrincipalVertex} {P₀ P₁ : L.dual.PrincipalVertex}
    (hA : lv (r + 1) = [A₀, A₁]) (hP : lv' (r + 1) = [P₀, P₁]) {A : L.PrincipalVertex}
    {P : L.dual.PrincipalVertex} (i j : ℕ) (hi : [A₀, A₁][i]? = some A)
    (hj : [P₀, P₁][j]? = some P)
    (hdot : dot ((columns (levelAt s (r + 2)).leftRows 2).getD i [])
      ((branchTwistedColumns r s).getD j []) = 0) :
    ∀ y, L.wgraph.depth y = m + r + 1 + 1 → L.wgraph.adj A y * twistedAdj L P y = 0 := by
  intro y hy
  have e := columns_map_levelRow L.wgraph (lv (r + 2)) (lv (r + 1))
  rw [show (lv (r + 1)).length = 2 by rw [hA]; rfl] at e
  rw [branchTwistedColumns_eq hst h hr (by rw [hA]; rfl) (by rw [hP]; rfl), (h.rows_levelAt hr).1,
    show belowList lv (r + 2) = lv (r + 1) from rfl, e, hA, hP, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map, hi, hj] at hdot
  simp only [Option.map_some, Option.getD_some, dot_map] at hdot
  exact List.sum_eq_zero_iff.1 hdot _
    (List.mem_map.2 ⟨y, ((h.isLevelList_left (r + 2) hr).2 y).2 (by omega), rfl⟩)

/-- **The square inequality of a truncation.** Both graphs branch in two simple edges behind `r`
chain edges, and the columns of the branch `i` of the first and the branch `j` of the second
have product zero. -/
theorem sq_le_of_truncation (hst : L.IsStandard) {m r : ℕ} (hr1 : 1 ≤ r)
    {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
    (hc : L.wgraph.IsChainOf (m + r + 1) c) (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c')
    {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
    {s : List LevelUnits} (h : IsTruncationFrom (depthMatching L hst) m lv lv' s)
    (hlen : r + 2 ≤ s.length) (hb : (levelAt s (r + 1)).leftRows = [[1], [1]])
    (hb' : (levelAt s (r + 1)).rightRows = [[1], [1]]) (i j : Fin 2)
    {A : L.PrincipalVertex} {P : L.dual.PrincipalVertex}
    (hA : (lv (r + 1))[(i : ℕ)]? = some A) (hP : (lv' (r + 1))[(j : ℕ)]? = some P)
    (hdot : dot ((columns (levelAt s (r + 2)).leftRows 2).getD i [])
      ((branchTwistedColumns r s).getD j []) = 0) :
    (cheb L.modulus (m + r) ^ 2 *
          (cheb L.modulus (m + r + 1) - L.wgraph.wt A - L.dual.wgraph.wt P) -
        L.wgraph.wt A * L.dual.wgraph.wt P *
          (cheb L.modulus (m + r + 1) - cheb L.modulus (m + r - 1))) ^ 2 ≤
      (2 * (L.wgraph.wt A * L.dual.wgraph.wt P)) ^ 2 := by
  rw [(h.rows_levelAt (by omega)).1, show belowList lv (r + 1) = lv r from rfl,
    levelList_eq_chain hc (Nat.lt_succ_self _) (h.isLevelList_left r (by omega))] at hb
  rw [(h.rows_levelAt (by omega)).2, show belowList lv' (r + 1) = lv' r from rfl,
    levelList_eq_chain hc' (Nat.lt_succ_self _) (h.isLevelList_right r (by omega))] at hb'
  obtain ⟨A₀, A₁, hA₀⟩ := List.length_eq_two.1
    (show (lv (r + 1)).length = 2 by simpa using congrArg List.length hb)
  obtain ⟨P₀, P₁, hP₀⟩ := List.length_eq_two.1
    (show (lv' (r + 1)).length = 2 by simpa using congrArg List.length hb')
  rw [hA₀] at hb hA
  rw [hP₀] at hb' hP
  simp only [List.map_cons, List.map_nil, levelRow, List.cons.injEq, and_true] at hb hb'
  have hl := h.isLevelList_left (r + 1) (by omega)
  have hl' := h.isLevelList_right (r + 1) (by omega)
  rw [hA₀, ← Nat.add_assoc] at hl
  rw [hP₀, ← Nat.add_assoc] at hl'
  have hne : A₀ ≠ A₁ := by simpa using hl.1
  have hne' : P₀ ≠ P₁ := by simpa using hl'.1
  have hlev : ∀ w, L.wgraph.depth w = m + r + 1 ↔ w = A₀ ∨ w = A₁ := fun w => by simp [← hl.2]
  have hlev' : ∀ w, L.dual.wgraph.depth w = m + r + 1 ↔ w = P₀ ∨ w = P₁ := fun w => by
    simp [← hl'.2]
  have hno := forall_mul_twistedAdj_eq_zero hst h hlen hA₀ hP₀ i j hA hP hdot
  obtain ⟨Ao, hAo, hAlev, hAadj, hAadjo⟩ : ∃ Ao, Ao ≠ A ∧
      (∀ w, L.wgraph.depth w = m + r + 1 ↔ w = Ao ∨ w = A) ∧
      L.wgraph.adj (c (m + r)) Ao = 1 ∧ L.wgraph.adj (c (m + r)) A = 1 := by
    fin_cases i <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hA <;> subst hA
    · exact ⟨A₁, hne.symm, fun w => (hlev w).trans or_comm, hb.2, hb.1⟩
    · exact ⟨A₀, hne, hlev, hb.1, hb.2⟩
  obtain ⟨Po, hPo, hPlev, hPadj, hPadjo⟩ : ∃ Po, Po ≠ P ∧
      (∀ w, L.dual.wgraph.depth w = m + r + 1 ↔ w = Po ∨ w = P) ∧
      L.dual.wgraph.adj (c' (m + r)) Po = 1 ∧ L.dual.wgraph.adj (c' (m + r)) P = 1 := by
    fin_cases j <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq] at hP <;> subst hP
    · exact ⟨P₁, hne'.symm, fun w => (hlev' w).trans or_comm, hb'.2, hb'.1⟩
    · exact ⟨P₀, hne', hlev', hb'.1, hb'.2⟩
  have key := sq_le_of_no_common L hst (n := m + r + 1) (by omega) hc hc' hAo hAlev
    (by rwa [Nat.add_sub_cancel]) (by rwa [Nat.add_sub_cancel]) hPo hPlev
    (by rwa [Nat.add_sub_cancel]) (by rwa [Nat.add_sub_cancel]) hno
  rwa [Nat.add_sub_cancel, show m + r + 1 - 2 = m + r - 1 by omega] at key

end FarTopology.Subf

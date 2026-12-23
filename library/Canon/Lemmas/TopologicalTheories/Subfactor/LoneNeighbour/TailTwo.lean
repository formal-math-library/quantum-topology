import Canon.Lemmas.TopologicalTheories.Subfactor.LoneNeighbour.Square
import Canon.Lemmas.TopologicalTheories.Subfactor.SearchFiveQuarter.Two
import Canon.Lemmas.SmallIndexSubfactors.Completeness.WeedPrefix
import Canon.Lemmas.SmallIndexSubfactors.Duality.Matching
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.AssociativityLattice
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.LevelEquations
import Canon.Lemmas.SmallIndexSubfactors.Vines.Leaf
import Mathlib.Tactic.LinearCombination

/-!
# The long tails of the search from two chain edges

In these states both graphs branch in three at the depth `3`, and the branch with two univalent
children on it sees no dual branch but its partner. With `x = d²` and `v` the weight of the end
of the chain, that branch weighs `d v / (x - 2)`, and the square of this cannot reach
`2 v² / (x - 2)` when `4 < x`.

## Main results

* `FarTopology.Subf.false_of_mem_fiveQuarterTailsTwo`: no lattice has these truncations.
-/

open GapArithmetic Subfactor.Gap SmallIndexSubfactors SmallIndexSubfactors.Enumeration
  SmallIndexSubfactors.Vines

namespace FarTopology.Subf

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- **The long tails from two chain edges are impossible.** -/
theorem false_of_mem_fiveQuarterTailsTwo (hst : L.IsStandard) (h4 : 4 < L.modulus ^ 2) {m : ℕ}
    {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
    (hc : L.wgraph.IsChainOf (m + 2 + 1) c) (hc' : L.dual.wgraph.IsChainOf (m + 2 + 1) c')
    {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
    {t : List LevelUnits} (ht : t ∈ fiveQuarterTailsTwo)
    (h : IsTruncationFrom (depthMatching L hst) m lv lv' (chainState 2 ++ t)) : False := by
  have hG := L.isGraded_wgraph hst
  have hG' : L.dual.wgraph.IsGraded L.modulus :=
    L.dual_modulus ▸ L.dual.isGraded_wgraph (L.dual_isStandard hst)
  obtain ⟨hlen, f₀, f₀', f₁, f₂, fu⟩ := (by decide +kernel :
    ∀ t ∈ fiveQuarterTailsTwo, 5 ≤ (chainState 2 ++ t).length ∧
      (levelAt (chainState 2 ++ t) 3).leftRows = [[1], [1], [1]] ∧
      (levelAt (chainState 2 ++ t) 3).rightRows = [[1], [1], [1]] ∧
      (levelAt (chainState 2 ++ t) 4).leftRows = [[0, 0, 1], [0, 0, 1], [0, 1, 0]] ∧
      (levelAt (chainState 2 ++ t) 5).leftRows = [[0, 0, 1]] ∧
      ((levelAt (chainState 2 ++ t) 4).leftUnits =
          [Sum.inl [0, 0, 1], Sum.inl [0, 0, 1], Sum.inl [0, 1, 0]] ∨
        (levelAt (chainState 2 ++ t) 4).leftUnits =
          [Sum.inr ([0, 0, 1], [0, 0, 1]), Sum.inl [0, 1, 0]])) t ht
  have p₀ := (h.rows_levelAt (j := 3) (by omega)).1.symm.trans f₀
  have p₀' := (h.rows_levelAt (j := 3) (by omega)).2.symm.trans f₀'
  have p₁ := (h.rows_levelAt (j := 4) (by omega)).1.symm.trans f₁
  have p₂ := (h.rows_levelAt (j := 5) (by omega)).1.symm.trans f₂
  simp only [belowList] at p₀ p₀' p₁ p₂
  rw [levelList_eq_chain hc (Nat.lt_succ_self _) (h.isLevelList_left 2 (by omega))] at p₀
  rw [levelList_eq_chain hc' (Nat.lt_succ_self _) (h.isLevelList_right 2 (by omega))] at p₀'
  obtain ⟨A₀, A₁, A₂, hA⟩ := List.length_eq_three.1
    (show (lv 3).length = 3 by simpa using congrArg List.length p₀)
  obtain ⟨Q₀, Q₁, Q₂, hQ⟩ := List.length_eq_three.1
    (show (lv' 3).length = 3 by simpa using congrArg List.length p₀')
  obtain ⟨C₀, C₁, C₂, hC⟩ := List.length_eq_three.1
    (show (lv 4).length = 3 by simpa using congrArg List.length p₁)
  obtain ⟨E, hE⟩ := List.length_eq_one_iff.1
    (show (lv 5).length = 1 by simpa using congrArg List.length p₂)
  rw [hA] at p₀ p₁
  rw [hQ] at p₀'
  rw [hC] at p₁ p₂
  rw [hE] at p₂
  simp only [List.map_cons, List.map_nil, levelRow, List.cons.injEq, and_true]
    at p₀ p₀' p₁ p₂
  have hm3 : Odd (3 : ℕ) := by decide
  obtain ⟨Z, hZ, hZ', hZm⟩ := h.exists_matched (j := 3) (by omega) hm3
  have hlA := h.isLevelList_left 3 (by omega)
  have hlQ := h.isLevelList_right 3 (by omega)
  have hlC := h.isLevelList_left 4 (by omega)
  have hlE := h.isLevelList_left 5 (by omega)
  rw [hA] at hlA
  rw [hQ] at hlQ
  rw [hC] at hlC
  rw [hE] at hlE
  obtain ⟨m₀, m₁, m₂⟩ : (depthMatching L hst).Matched A₀ Q₀ ∧
      (depthMatching L hst).Matched A₁ Q₁ ∧ (depthMatching L hst).Matched A₂ Q₂ := by
    have hz : ∀ p ∈ (lv 3).zip (lv' 3), (depthMatching L hst).Matched p.1 p.2 := by
      rw [hZ, hZ', List.zip_map']
      simpa using hZm
    rw [hA, hQ] at hz
    exact ⟨hz (A₀, Q₀) (by simp), hz (A₁, Q₁) (by simp), hz (A₂, Q₂) (by simp)⟩
  -- the twins of the children
  have hme : Even (m + 4) := h.even_add_iff.2 (by decide)
  obtain ⟨hC₀, hC₁, hC₂⟩ : ((depthMatching L hst).leftMap C₀ = C₀ ∨
        (depthMatching L hst).leftMap C₀ = C₁) ∧
      ((depthMatching L hst).leftMap C₁ = C₀ ∨ (depthMatching L hst).leftMap C₁ = C₁) ∧
      (depthMatching L hst).leftMap C₂ = C₂ := by
    have e := ((h.twinList_levelAt (α := L.PrincipalVertex) (j := 4) (by omega) (by decide)).1
      id).symm
    rcases fu with fu | fu <;>
    · rw [List.map_id, fu, hC] at e
      simp only [List.map_cons, List.map_nil, twinList, List.cons.injEq, and_true] at e
      exact ⟨by tauto, by tauto, e.2.2⟩
  have hT := isTwist_twistedAdj hst
  have htw : ∀ {A : L.PrincipalVertex} {Q : L.dual.PrincipalVertex},
      (depthMatching L hst).Matched A Q → A ∈ [A₀, A₁, A₂] → ∀ y ∈ [C₀, C₁, C₂],
        twistedAdj L Q y = L.wgraph.adj A ((depthMatching L hst).leftMap y) := by
    intro A Q hAQ hA' y hy
    have hyd := (hlC.2 y).1 hy
    have hAd := (hlA.2 A).1 hA'
    rw [hT.twist_left A Q y hAQ (hyd.symm ▸ hme) (Or.inl (by omega))]
    exact hG.adj_comm _ _
  -- the branch with two leaves sees one dual branch
  have key := mul_sub_le_of_forall_mul_twistedAdj_eq_zero L hst (k := m + 1) hc hc'
    (P := ![A₀, A₁, A₂]) (Q := ![Q₀, Q₁, Q₂]) ?_ ?_ ?_ ?_ ?_ ?_ 2 2 ?_
  rotate_left
  · have := hlA.1
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · have := hlQ.1
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro w
    rw [show m + 1 + 2 = m + 3 from rfl, ← hlA.2]
    simp [Fin.exists_fin_succ, eq_comm]
  · intro w
    rw [show m + 1 + 2 = m + 3 from rfl, ← hlQ.2]
    simp [Fin.exists_fin_succ, eq_comm]
  · intro i
    fin_cases i <;> simp [p₀]
  · intro i
    fin_cases i <;> simp [p₀']
  · intro j hj y hy
    have hy' : y ∈ [C₀, C₁, C₂] := (hlC.2 y).2 hy
    obtain ⟨A, Q, hAQ, hA', hQj⟩ : ∃ A Q, (depthMatching L hst).Matched A Q ∧
        (A = A₀ ∨ A = A₁) ∧ (![Q₀, Q₁, Q₂] j) = Q := by
      fin_cases j
      exacts [⟨A₀, Q₀, m₀, .inl rfl, rfl⟩, ⟨A₁, Q₁, m₁, .inr rfl, rfl⟩, absurd rfl hj]
    rw [hQj, htw hAQ (by rcases hA' with rfl | rfl <;> simp) y hy']
    change L.wgraph.adj A₂ y * _ = 0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy'
    rcases hy' with rfl | rfl | rfl
    · rcases hA' with rfl | rfl <;> rcases hC₀ with e | e <;> simp [e, p₁]
    · rcases hA' with rfl | rfl <;> rcases hC₁ with e | e <;> simp [e, p₁]
    · simp [p₁]
  -- the weights
  change cheb L.modulus (m + 2) * (L.modulus * L.wgraph.wt A₂ - cheb L.modulus (m + 2)) ≤
    L.wgraph.wt A₂ * L.dual.wgraph.wt Q₂ at key
  rw [m₂.wt_eq fun _ hn => wt_depthMatching_across hst hn] at key
  have hbl : IsLevelList L.wgraph (m + 2) [c (m + 2)] :=
    levelList_eq_chain hc (Nat.lt_succ_self _) (h.isLevelList_left 2 (by omega)) ▸
      h.isLevelList_left 2 (by omega)
  have eA := sum_map_add_sum_map_eq hG hbl (above := [C₀, C₁, C₂]) hlC (w := A₂)
    ((hlA.2 A₂).1 (by simp))
  have eC₀ := sum_map_add_sum_map_eq hG hlA (above := [E]) hlE (w := C₀)
    ((hlC.2 C₀).1 (by simp))
  have eC₁ := sum_map_add_sum_map_eq hG hlA (above := [E]) hlE (w := C₁)
    ((hlC.2 C₁).1 (by simp))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, p₀, p₁, p₂, Nat.cast_one,
    Nat.cast_zero, one_mul, zero_mul, zero_add, add_zero] at eA eC₀ eC₁
  rw [hG.wt_chain_eq_cheb hc _ (Nat.lt_succ_self _)] at eA
  have hd := L.modulus_pos
  have hv : 0 < cheb L.modulus (m + 2) :=
    (hG.wt_pos (c (m + 2))).trans_eq (hG.wt_chain_eq_cheb hc _ (Nat.lt_succ_self _))
  generalize cheb L.modulus (m + 2) = v at key eA hv
  generalize L.modulus = d at key eA eC₀ eC₁ hd h4
  generalize L.wgraph.wt A₂ = a at key eA eC₀ eC₁
  have ha : a * (d ^ 2 - 2) = d * v := by linear_combination -eC₀ - eC₁ - d * eA
  have hv2 : v * (d * a - v) * (d ^ 2 - 2) ^ 2 = 2 * v ^ 2 * (d ^ 2 - 2) := by
    linear_combination v * d * (d ^ 2 - 2) * ha
  have ha2 : a * a * (d ^ 2 - 2) ^ 2 = (d * v) ^ 2 := by rw [← ha]; ring
  have := mul_le_mul_of_nonneg_right key (sq_nonneg (d ^ 2 - 2))
  rw [hv2, ha2] at this
  nlinarith [mul_pos (mul_pos hv hv) (sub_pos.2 h4)]

end FarTopology.Subf

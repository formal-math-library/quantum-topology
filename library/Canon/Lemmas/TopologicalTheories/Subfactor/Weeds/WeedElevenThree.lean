import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.BranchPairs
import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.SquareBounds
import Canon.Lemmas.SmallIndexSubfactors.Completeness.WeedPrefix
import Canon.Lemmas.SmallIndexSubfactors.Duality.Matching
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.LevelEquations
import Mathlib.Tactic.LinearCombination

/-!
# The weed W11.3 between index five and `21 / 4`

A state contains the third weed of annular multiplicities `*11` in the list of Afzaly, Morrison
and Penneys if past `r ≥ 2` chain edges it has that weed's three depths in either orientation. In
such a truncation the weights of the two bivalent branches, which have no common neighbour, are
affine in the weights of the end of the chain, and with lower bounds for them the square at the
branch point fails.

## Main definitions

* `FarTopology.Subf.weedElevenThreeDead`: the test.

## Main results

* `FarTopology.Subf.wt_weedElevenThree`: the weight of the bivalent branches.
* `FarTopology.Subf.false_of_weedElevenThreeDead`: soundness of the test.
-/

namespace FarTopology.Subf

open GapArithmetic LambdaLattice Subfactor.Gap SmallIndexSubfactors
  SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

/-- The three depths of the weed W11.3. -/
def weedElevenThreeTail : List LevelUnits :=
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
    .odd [([1, 0], [1, 0]), ([1, 0], [0, 1]), ([0, 1], [1, 0])],
    .even [Sum.inl [0, 0, 1], Sum.inr ([0, 0, 1], [1, 0, 0])]
      [Sum.inl [0, 0, 1], Sum.inr ([0, 1, 0], [1, 0, 0])]]

/-- The test on a state with `r` chain edges. -/
def weedElevenThreeDead (r : ℕ) (s : List LevelUnits) : Bool :=
  Nat.ble 2 r &&
    (hasTail r weedElevenThreeTail s ||
      hasTail r (weedElevenThreeTail.map LevelUnits.exchange) s)

/-- The bivalent branches of a truncation with the depths of W11.3: the second of either
graph. -/
theorem wt_weedElevenThree {V V' : Type*} {G : WGraph V} {G' : WGraph V'} {d : ℝ}
    (hG : G.IsGraded d) (hG' : G'.IsGraded d) {D : DepthMatching G G'}
    (hright : ∀ n (v : {v // G'.depth v = n}), G'.wt (D.right n v).1 = G'.wt v.1)
    (hacr : ∀ n (hn : Odd n) (v : {v // G.depth v = n}), G'.wt (D.across n hn v).1 = G.wt v.1)
    {m r : ℕ} (hr : 1 ≤ r) {c : ℕ → V} {c' : ℕ → V'}
    (hc : G.IsChainOf (m + r + 1) c) (hc' : G'.IsChainOf (m + r + 1) c') {kv : ℕ → List V}
    {kv' : ℕ → List V'}
    (h : IsTruncationFrom D m kv kv' (chainState r ++ weedElevenThreeTail)) :
    Even (r + 1) ∧ ∃ A P a, (kv (r + 1))[1]? = some A ∧ (kv' (r + 1))[1]? = some P ∧
      d * (d ^ 4 - 2 * d ^ 2 + 2) * a =
        d ^ 2 * (d * cheb d (m + r + 1) + (d ^ 2 - 2) * cheb d (m + r)) ∧
      G.wt A = cheb d (m + r + 1) - a ∧ d ^ 2 * G'.wt P = d * cheb d (m + r) + a := by
  have heven : Even (m + (r + 1)) := by
    have := h.describes r (by simp [length_chainState, weedElevenThreeTail])
    rw [List.getElem_append_right (by simp [length_chainState])] at this
    simp only [length_chainState, Nat.sub_self, weedElevenThreeTail, List.getElem_cons_zero] at this
    exact this.1
  have he : Even (r + 1) := h.even_add_iff.1 heven
  obtain ⟨g₀, g₀', p₀, p₀'⟩ := h.rows_tail (i := 0) (by simp [weedElevenThreeTail])
  obtain ⟨g₁, g₁', p₁, p₁'⟩ := h.rows_tail (i := 1) (by simp [weedElevenThreeTail])
  obtain ⟨g₂, g₂', p₂, p₂'⟩ := h.rows_tail (i := 2) (by simp [weedElevenThreeTail])
  obtain ⟨-, q₂'⟩ := h.twinList_tail (i := 2) (by simp [weedElevenThreeTail]) (he.add even_two)
  have m₁ := h.matched_tail (i := 1) (by simp [weedElevenThreeTail]) he.add_one
  simp only [Nat.add_zero, show r + 1 + 1 = r + 2 from rfl, show r + 2 + 1 = r + 3 from rfl,
    weedElevenThreeTail, List.getElem_cons_zero, List.getElem_cons_succ, LevelUnits.leftRows,
    LevelUnits.rightRows, LevelUnits.rightUnits, List.flatMap_cons,
    List.flatMap_nil, List.map_cons, List.map_nil, unitRows, List.cons_append, List.nil_append,
    List.append_nil]
    at g₀ g₀' g₁ g₁' g₂ g₂' p₀ p₀' p₁ p₁' p₂ p₂' q₂' m₁
  obtain ⟨A₀, A₁, hA⟩ := List.length_eq_two.1
    (show (kv (r + 1)).length = 2 by simpa using congrArg List.length p₀)
  obtain ⟨P₀, P₁, hP⟩ := List.length_eq_two.1
    (show (kv' (r + 1)).length = 2 by simpa using congrArg List.length p₀')
  obtain ⟨B₀, B₁, B₂, hB⟩ := List.length_eq_three.1
    (show (kv (r + 2)).length = 3 by simpa using congrArg List.length p₁)
  obtain ⟨R₀, R₁, R₂, hR⟩ := List.length_eq_three.1
    (show (kv' (r + 2)).length = 3 by simpa using congrArg List.length p₁')
  obtain ⟨C₀, C₁, C₂, hC⟩ := List.length_eq_three.1
    (show (kv (r + 3)).length = 3 by simpa using congrArg List.length p₂)
  obtain ⟨S₀, S₁, S₂, hS⟩ := List.length_eq_three.1
    (show (kv' (r + 3)).length = 3 by simpa using congrArg List.length p₂')
  have hb := levelList_eq_chain hc (Nat.lt_succ_self _)
    (h.isLevelList_left r (by simp [length_chainState]))
  have hb' := levelList_eq_chain hc' (Nat.lt_succ_self _)
    (h.isLevelList_right r (by simp [length_chainState]))
  rw [hA] at g₀ p₀ p₁
  rw [hP] at g₀' p₀' p₁'
  rw [hB] at g₁ p₁ p₂ m₁
  rw [hR] at g₁' p₁' p₂' m₁
  rw [hC] at g₂ p₂
  rw [hS] at g₂' p₂' q₂'
  rw [hb] at p₀
  rw [hb'] at p₀'
  simp only [List.map_cons, List.map_nil, twinList, List.cons.injEq, and_true] at q₂'
  simp only [List.map_cons, List.map_nil, levelRow, List.cons.injEq, and_true]
    at p₀ p₁ p₂ p₀' p₁' p₂'
  have hA01 : A₀ ≠ A₁ := by simpa using g₀.1
  have hP01 : P₀ ≠ P₁ := by simpa using g₀'.1
  refine ⟨he, A₁, P₁, G.wt A₀, by rw [hA]; rfl, by rw [hP]; rfl, ?_⟩
  have hbl : IsLevelList G (m + r) [c (m + r)] :=
    hb ▸ h.isLevelList_left r (by simp [length_chainState])
  have hbl' : IsLevelList G' (m + r) [c' (m + r)] :=
    hb' ▸ h.isLevelList_right r (by simp [length_chainState])
  -- the eigenvector equations
  have eA₀ := sum_map_add_sum_map_eq hG hbl (above := [B₀, B₁, B₂])
    (by rwa [show m + r + 2 = m + (r + 2) by omega]) (w := A₀) ((g₀.2 A₀).1 (by simp))
  have eP₁ := sum_map_add_sum_map_eq hG' hbl' (above := [R₀, R₁, R₂])
    (by rwa [show m + r + 2 = m + (r + 2) by omega]) (w := P₁) ((g₀'.2 P₁).1 (by simp))
  have eB₁ := sum_map_add_sum_map_eq hG g₀ (above := [C₀, C₁, C₂])
    (by rwa [show m + (r + 1) + 2 = m + (r + 3) by omega]) (w := B₁) ((g₁.2 B₁).1 (by simp))
  have eR₀ := sum_map_add_sum_map_eq hG' g₀' (above := [S₀, S₁, S₂])
    (by rwa [show m + (r + 1) + 2 = m + (r + 3) by omega]) (w := R₀) ((g₁'.2 R₀).1 (by simp))
  have eR₁ := sum_map_add_sum_map_eq hG' g₀' (above := [S₀, S₁, S₂])
    (by rwa [show m + (r + 1) + 2 = m + (r + 3) by omega]) (w := R₁) ((g₁'.2 R₁).1 (by simp))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, p₀, p₁, p₂, p₀', p₁',
    p₂', Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, zero_add, add_zero]
    at eA₀ eP₁ eB₁ eR₀ eR₁
  have hS₁₂ : G'.wt S₂ = G'.wt S₁ := by
    rw [← q₂'.2.1]
    exact hright _ ⟨S₁, rfl⟩
  have hR₀ : G'.wt R₀ = G.wt B₀ := (m₁ (B₀, R₀) (by simp)).wt_eq hacr
  have hR₁ : G'.wt R₁ = G.wt B₁ := (m₁ (B₁, R₁) (by simp)).wt_eq hacr
  rw [hG.wt_chain_eq_cheb hc _ (Nat.lt_succ_self _)] at eA₀
  rw [hG'.wt_chain_eq_cheb hc' _ (Nat.lt_succ_self _)] at eP₁
  rw [hR₁] at eP₁ eR₁
  rw [hR₀, hS₁₂] at eR₀
  have hsum := wt_add_wt_eq_cheb hG (n := m + r + 1) (by omega) hc hA01
    (fun w => by rw [show m + r + 1 = m + (r + 1) by omega]; simp [← g₀.2])
    (by rw [Nat.add_sub_cancel]; exact p₀.1) (by rw [Nat.add_sub_cancel]; exact p₀.2)
  have hsum' := wt_add_wt_eq_cheb hG' (n := m + r + 1) (by omega) hc' hP01
    (fun w => by rw [show m + r + 1 = m + (r + 1) by omega]; simp [← g₀'.2])
    (by rw [Nat.add_sub_cancel]; exact p₀'.1) (by rw [Nat.add_sub_cancel]; exact p₀'.2)
  have hB₀ : d * G.wt B₀ = cheb d (m + r + 1) - 2 * G'.wt P₁ + G.wt A₀ := by
    linear_combination -eR₀ + eR₁ - eB₁ + hsum'
  have hP₁ : d ^ 2 * G'.wt P₁ = d * cheb d (m + r) + G.wt A₀ := by
    linear_combination -d * eP₁ - eB₁
  refine ⟨?_, by linear_combination hsum, hP₁⟩
  linear_combination -d ^ 4 * eA₀ - d ^ 3 * eB₁ + d ^ 3 * hB₀ - 2 * d * hP₁

/-- **Soundness of the test.** -/
theorem false_of_weedElevenThreeDead {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄} (hst : L.IsStandard) (h5 : 5 < L.modulus ^ 2)
    (h21 : L.modulus ^ 2 ≤ 21 / 4) {m r : ℕ} {c : ℕ → L.PrincipalVertex}
    {c' : ℕ → L.dual.PrincipalVertex} (hc : L.wgraph.IsChainOf (m + r + 1) c)
    (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c') {lv : ℕ → List L.PrincipalVertex}
    {lv' : ℕ → List L.dual.PrincipalVertex} {s : List LevelUnits}
    (h : IsTruncationFrom (depthMatching L hst) m lv lv' s)
    (hdead : weedElevenThreeDead r s = true) : False := by
  simp only [weedElevenThreeDead, Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true] at hdead
  obtain ⟨hr, hs⟩ := hdead
  have hG := L.isGraded_wgraph hst
  have hG' : L.dual.wgraph.IsGraded L.modulus :=
    L.dual_modulus ▸ L.dual.isGraded_wgraph (L.dual_isStandard hst)
  have hd := L.modulus_pos
  obtain ⟨hd1, hd2⟩ := modulus_bounds hd h5 h21
  have hlt : ∀ {b b' a : ℝ}, Even (r + 1) →
      L.modulus * (L.modulus ^ 4 - 2 * L.modulus ^ 2 + 2) * a = L.modulus ^ 2 *
        (L.modulus * cheb L.modulus (m + r + 1) + (L.modulus ^ 2 - 2) * cheb L.modulus (m + r)) →
      b = cheb L.modulus (m + r + 1) - a →
      L.modulus ^ 2 * b' = L.modulus * cheb L.modulus (m + r) + a →
      2 * (b * b') < b * b' * (cheb L.modulus (m + r + 1) - cheb L.modulus (m + r - 1)) -
        cheb L.modulus (m + r) ^ 2 * (cheb L.modulus (m + r + 1) - b - b') := by
    intro b b' a he ha hb hb'
    obtain ⟨k, hk⟩ : ∃ k, m + r = k + 3 := ⟨m + r - 3, by
      obtain ⟨t, ht⟩ := he
      omega⟩
    obtain ⟨ρ, hρ, hρ1, hρ2, hv⟩ := exists_chain_ratio hd h5 h21 k
    have hu : cheb L.modulus (k + 2) =
        L.modulus * cheb L.modulus (k + 3) - cheb L.modulus (k + 4) := by
      rw [cheb_add_two _ (k + 2)]
      ring
    rw [hk, show k + 3 + 1 = k + 4 from rfl, show k + 3 - 1 = k + 2 from rfl]
    rw [hk] at ha hb hb'
    rw [show k + 3 + 1 = k + 4 from rfl] at ha hb
    rw [hu, hρ]
    rw [hρ] at ha hb
    have hne : cheb L.modulus (k + 3) ≠ 0 := by linarith
    obtain ⟨β, rfl⟩ : ∃ β, b = β * cheb L.modulus (k + 3) :=
      ⟨b / cheb L.modulus (k + 3), (div_mul_cancel₀ _ hne).symm⟩
    obtain ⟨γ, rfl⟩ : ∃ γ, b' = γ * cheb L.modulus (k + 3) :=
      ⟨b' / cheb L.modulus (k + 3), (div_mul_cancel₀ _ hne).symm⟩
    obtain ⟨α, rfl⟩ : ∃ α, a = α * cheb L.modulus (k + 3) :=
      ⟨a / cheb L.modulus (k + 3), (div_mul_cancel₀ _ hne).symm⟩
    have hα : (L.modulus ^ 4 - 2 * L.modulus ^ 2 + 2) * α =
        L.modulus ^ 2 * ρ + L.modulus * (L.modulus ^ 2 - 2) :=
      mul_right_cancel₀ (mul_ne_zero hd.ne' hne) (by linear_combination ha)
    have hβ : β = ρ - α := mul_right_cancel₀ hne (by linear_combination hb)
    have hγ : L.modulus ^ 2 * γ = L.modulus + α :=
      mul_right_cancel₀ hne (by linear_combination hb')
    have hq : (17 : ℝ) ≤ L.modulus ^ 4 - 2 * L.modulus ^ 2 + 2 := by nlinarith
    have hα0 : 83 / 100 ≤ α := by nlinarith
    have hα1 : α ≤ 2942 / 10000 * ρ + 3948 / 10000 - 1 / 2 * (L.modulus - 2236 / 1000) := by
      nlinarith
    have hγ0 : 594 / 1000 ≤ γ := by nlinarith
    refine square_lt_of_lower_bounds hd2 hv hρ1
      (bl := 7058 / 10000 * ρ - 3948 / 10000 + 1 / 2 * (L.modulus - 2236 / 1000))
      (cl := 594 / 1000) (by linarith) (by norm_num) (by linarith) hγ0 ?_
    nlinarith [mul_nonneg (sub_nonneg.2 hρ1) (sub_nonneg.2 hρ2),
      mul_nonneg (sub_nonneg.2 hd1) (sub_nonneg.2 hd2)]
  rcases hs with hs | hs
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail hs
    obtain ⟨he, A, P, a, hA, hP, ha, hb, hb'⟩ :=
      wt_weedElevenThree hG hG' (wt_depthMatching_right hst)
      (fun _ hn => wt_depthMatching_across hst hn) (by omega) hc hc' hkv
    refine false_of_square_lt (hG.wt_pos A) (hG'.wt_pos P) ?_ (hlt he ha hb hb')
    refine sq_le_of_truncation hst (by omega) hc hc' hkv
      (by simp [length_chainState, weedElevenThreeTail]) ?_ ?_ 1 1 hA hP ?_
    · exact congrArg LevelUnits.leftRows
        (levelAt_chainState_append r (i := 0) (by simp [weedElevenThreeTail]))
    · exact congrArg LevelUnits.rightRows
        (levelAt_chainState_append r (i := 0) (by simp [weedElevenThreeTail]))
    · rw [branchTwistedColumns, if_neg (by rw [Nat.even_add_one, Nat.even_iff] at he; omega),
        show r + 2 = r + 1 + 1 from rfl, levelAt_chainState_append r (i := 1)
          (by simp [weedElevenThreeTail]),
        show r + 1 = r + 0 + 1 from rfl,
        levelAt_chainState_append r (i := 0) (by simp [weedElevenThreeTail])]
      rfl
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail_exchange hs
    obtain ⟨he, A, P, a, hA, hP, ha, hb, hb'⟩ :=
      wt_weedElevenThree hG' hG (wt_depthMatching_left hst)
      (fun n hn v => by
        have := wt_depthMatching_across hst hn (((depthMatching L hst).across n hn).symm v)
        rw [Equiv.apply_symm_apply] at this
        exact this.symm) (by omega) hc' hc hkv
    have hk := hkv.exchange
    refine false_of_square_lt (v := cheb L.modulus (m + r)) (s := cheb L.modulus (m + r + 1))
      (u := cheb L.modulus (m + r - 1)) (hG.wt_pos P) (hG'.wt_pos A) ?_
      (by linarith [hlt he ha hb hb'])
    refine sq_le_of_truncation hst (by omega) hc hc' hk
      (by simp [length_chainState, weedElevenThreeTail]) ?_ ?_ 1 1 hP hA ?_
    all_goals simp only [List.map_append, map_exchange_chainState]
    · exact congrArg LevelUnits.leftRows
        (levelAt_chainState_append r (i := 0) (by simp [weedElevenThreeTail]))
    · exact congrArg LevelUnits.rightRows
        (levelAt_chainState_append r (i := 0) (by simp [weedElevenThreeTail]))
    · rw [branchTwistedColumns, if_neg (by rw [Nat.even_add_one, Nat.even_iff] at he; omega),
        show r + 2 = r + 1 + 1 from rfl, levelAt_chainState_append r (i := 1)
          (by simp [weedElevenThreeTail]),
        show r + 1 = r + 0 + 1 from rfl,
        levelAt_chainState_append r (i := 0) (by simp [weedElevenThreeTail])]
      rfl

end FarTopology.Subf

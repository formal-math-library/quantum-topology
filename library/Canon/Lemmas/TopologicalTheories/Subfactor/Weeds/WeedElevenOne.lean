import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.BranchPairs
import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.SquareBounds
import Canon.Lemmas.SmallIndexSubfactors.Completeness.WeedPrefix
import Canon.Lemmas.SmallIndexSubfactors.Duality.Matching
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.LevelEquations
import Mathlib.Tactic.LinearCombination

/-!
# The weed W11.1 between index five and `21 / 4`

A state contains the first weed of annular multiplicities `*11` in the list of Afzaly, Morrison
and Penneys if past `r ≥ 2` chain edges it has that weed's four depths in either orientation. In
such a truncation the three vertices above the branches have one weight, so the two bivalent
branches, which have no common neighbour, weigh `(d [n + 1] + [n]) / (3 d)`, and the square at
the branch point fails.

## Main definitions

* `FarTopology.Subf.weedElevenOneDead`: the test.

## Main results

* `FarTopology.Subf.wt_weedElevenOne`: the weight of the bivalent branches.
* `FarTopology.Subf.false_of_weedElevenOneDead`: soundness of the test.
-/

namespace FarTopology.Subf

open GapArithmetic LambdaLattice Subfactor.Gap SmallIndexSubfactors
  SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

/-- The four depths of the weed W11.1. -/
def weedElevenOneTail : List LevelUnits :=
  [.odd [([1], [1]), ([1], [1])],
    .even [Sum.inl [0, 1], Sum.inr ([1, 0], [0, 1])] [Sum.inl [0, 1], Sum.inr ([1, 0], [0, 1])],
    .odd [([1, 0, 0], [0, 1, 0]), ([0, 0, 1], [0, 0, 1]), ([0, 1, 0], [1, 0, 0]),
      ([0, 1, 0], [0, 1, 0])],
    .even [Sum.inl [0, 0, 1, 0], Sum.inr ([1, 0, 0, 0], [0, 1, 0, 0])]
      [Sum.inl [1, 0, 0, 0], Sum.inr ([0, 1, 0, 0], [0, 0, 1, 0])]]

/-- The test on a state with `r` chain edges. -/
def weedElevenOneDead (r : ℕ) (s : List LevelUnits) : Bool :=
  Nat.ble 2 r &&
    (hasTail r weedElevenOneTail s ||
      hasTail r (weedElevenOneTail.map LevelUnits.exchange) s)

/-- The bivalent branches of a truncation with the depths of W11.1: the first of either graph. -/
theorem wt_weedElevenOne {V V' : Type*} {G : WGraph V} {G' : WGraph V'} {d : ℝ}
    (hG : G.IsGraded d) (hG' : G'.IsGraded d) {D : DepthMatching G G'}
    (hleft : ∀ n (v : {v // G.depth v = n}), G.wt (D.left n v).1 = G.wt v.1)
    (hright : ∀ n (v : {v // G'.depth v = n}), G'.wt (D.right n v).1 = G'.wt v.1)
    (hacr : ∀ n (hn : Odd n) (v : {v // G.depth v = n}), G'.wt (D.across n hn v).1 = G.wt v.1)
    (h3 : 3 < d ^ 2) {m r : ℕ} (hr : 1 ≤ r) {c : ℕ → V} {c' : ℕ → V'}
    (hc : G.IsChainOf (m + r + 1) c) (hc' : G'.IsChainOf (m + r + 1) c') {kv : ℕ → List V}
    {kv' : ℕ → List V'}
    (h : IsTruncationFrom D m kv kv' (chainState r ++ weedElevenOneTail)) :
    Even r ∧ ∃ A P, (kv (r + 1))[0]? = some A ∧ (kv' (r + 1))[0]? = some P ∧
      3 * d * G.wt A = d * cheb d (m + r + 1) + cheb d (m + r) ∧
      3 * d * G'.wt P = d * cheb d (m + r + 1) + cheb d (m + r) := by
  have hodd : Odd (m + (r + 1)) := by
    have := h.describes r (by simp [length_chainState, weedElevenOneTail])
    rw [List.getElem_append_right (by simp [length_chainState])] at this
    simp only [length_chainState, Nat.sub_self, weedElevenOneTail, List.getElem_cons_zero] at this
    exact this.1
  have ho : Odd (r + 1) := Nat.not_even_iff_odd.1 fun h0 =>
    Nat.not_even_iff_odd.2 hodd (h.even_add_iff.2 h0)
  have he : Even r := by
    obtain ⟨t, ht⟩ := ho
    exact ⟨t, by omega⟩
  obtain ⟨g₀, g₀', p₀, p₀'⟩ := h.rows_tail (i := 0) (by simp [weedElevenOneTail])
  obtain ⟨g₁, g₁', p₁, p₁'⟩ := h.rows_tail (i := 1) (by simp [weedElevenOneTail])
  obtain ⟨g₂, g₂', p₂, p₂'⟩ := h.rows_tail (i := 2) (by simp [weedElevenOneTail])
  obtain ⟨g₃, g₃', p₃, p₃'⟩ := h.rows_tail (i := 3) (by simp [weedElevenOneTail])
  obtain ⟨q₁, q₁'⟩ := h.twinList_tail (i := 1) (by simp [weedElevenOneTail]) ho.add_one
  have m₀ := h.matched_tail (i := 0) (by simp [weedElevenOneTail]) ho
  have m₂ := h.matched_tail (i := 2) (by simp [weedElevenOneTail]) (ho.add_even even_two)
  simp only [Nat.add_zero, show r + 1 + 1 = r + 2 from rfl, show r + 2 + 1 = r + 3 from rfl,
    show r + 3 + 1 = r + 4 from rfl, weedElevenOneTail, List.getElem_cons_zero,
    List.getElem_cons_succ, LevelUnits.leftRows, LevelUnits.rightRows, LevelUnits.leftUnits,
    LevelUnits.rightUnits, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    unitRows, List.cons_append, List.nil_append, List.append_nil]
    at g₀ g₀' g₁ g₁' g₂ g₂' g₃ g₃' p₀ p₀' p₁ p₁' p₂ p₂' p₃ p₃' q₁ q₁' m₀ m₂
  obtain ⟨A₀, A₁, hA⟩ := List.length_eq_two.1
    (show (kv (r + 1)).length = 2 by simpa using congrArg List.length p₀)
  obtain ⟨P₀, P₁, hP⟩ := List.length_eq_two.1
    (show (kv' (r + 1)).length = 2 by simpa using congrArg List.length p₀')
  obtain ⟨B₀, B₁, B₂, hB⟩ := List.length_eq_three.1
    (show (kv (r + 2)).length = 3 by simpa using congrArg List.length p₁)
  obtain ⟨R₀, R₁, R₂, hR⟩ := List.length_eq_three.1
    (show (kv' (r + 2)).length = 3 by simpa using congrArg List.length p₁')
  obtain ⟨C₀, C₁, C₂, C₃, hC⟩ : ∃ a b c d, kv (r + 3) = [a, b, c, d] := by
    have hl : (kv (r + 3)).length = 4 := by simpa using congrArg List.length p₂
    match kv (r + 3), hl with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  obtain ⟨S₀, S₁, S₂, S₃, hS⟩ : ∃ a b c d, kv' (r + 3) = [a, b, c, d] := by
    have hl : (kv' (r + 3)).length = 4 := by simpa using congrArg List.length p₂'
    match kv' (r + 3), hl with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  obtain ⟨E₀, E₁, E₂, hE⟩ := List.length_eq_three.1
    (show (kv (r + 4)).length = 3 by simpa using congrArg List.length p₃)
  obtain ⟨F₀, F₁, F₂, hF⟩ := List.length_eq_three.1
    (show (kv' (r + 4)).length = 3 by simpa using congrArg List.length p₃')
  have hb := levelList_eq_chain hc (Nat.lt_succ_self _)
    (h.isLevelList_left r (by simp [length_chainState]))
  have hb' := levelList_eq_chain hc' (Nat.lt_succ_self _)
    (h.isLevelList_right r (by simp [length_chainState]))
  rw [hA] at g₀ p₀ p₁ m₀
  rw [hP] at g₀' p₀' p₁' m₀
  rw [hB] at g₁ p₁ p₂ q₁
  rw [hR] at g₁' p₁' p₂' q₁'
  rw [hC] at g₂ p₂ p₃ m₂
  rw [hS] at g₂' p₂' p₃' m₂
  rw [hE] at g₃ p₃
  rw [hF] at g₃' p₃'
  rw [hb] at p₀
  rw [hb'] at p₀'
  simp only [List.map_cons, List.map_nil, twinList, List.cons.injEq, and_true] at q₁ q₁'
  simp only [List.map_cons, List.map_nil, levelRow, List.cons.injEq, and_true]
    at p₀ p₁ p₂ p₃ p₀' p₁' p₂' p₃'
  refine ⟨he, A₀, P₀, by rw [hA]; rfl, by rw [hP]; rfl, ?_⟩
  have hbl : IsLevelList G (m + r) [c (m + r)] :=
    hb ▸ h.isLevelList_left r (by simp [length_chainState])
  have hbl' : IsLevelList G' (m + r) [c' (m + r)] :=
    hb' ▸ h.isLevelList_right r (by simp [length_chainState])
  -- the eigenvector equations
  have eA₀ := sum_map_add_sum_map_eq hG hbl (above := [B₀, B₁, B₂])
    (by rwa [show m + r + 2 = m + (r + 2) by omega]) (w := A₀) ((g₀.2 A₀).1 (by simp))
  have eA₁ := sum_map_add_sum_map_eq hG hbl (above := [B₀, B₁, B₂])
    (by rwa [show m + r + 2 = m + (r + 2) by omega]) (w := A₁) ((g₀.2 A₁).1 (by simp))
  have eP₀ := sum_map_add_sum_map_eq hG' hbl' (above := [R₀, R₁, R₂])
    (by rwa [show m + r + 2 = m + (r + 2) by omega]) (w := P₀) ((g₀'.2 P₀).1 (by simp))
  have eP₁ := sum_map_add_sum_map_eq hG' hbl' (above := [R₀, R₁, R₂])
    (by rwa [show m + r + 2 = m + (r + 2) by omega]) (w := P₁) ((g₀'.2 P₁).1 (by simp))
  have eB₀ := sum_map_add_sum_map_eq hG g₀ (above := [C₀, C₁, C₂, C₃])
    (by rwa [show m + (r + 1) + 2 = m + (r + 3) by omega]) (w := B₀) ((g₁.2 B₀).1 (by simp))
  have eB₁ := sum_map_add_sum_map_eq hG g₀ (above := [C₀, C₁, C₂, C₃])
    (by rwa [show m + (r + 1) + 2 = m + (r + 3) by omega]) (w := B₁) ((g₁.2 B₁).1 (by simp))
  have eR₀ := sum_map_add_sum_map_eq hG' g₀' (above := [S₀, S₁, S₂, S₃])
    (by rwa [show m + (r + 1) + 2 = m + (r + 3) by omega]) (w := R₀) ((g₁'.2 R₀).1 (by simp))
  have eC₃ := sum_map_add_sum_map_eq hG g₁ (above := [E₀, E₁, E₂])
    (by rwa [show m + (r + 2) + 2 = m + (r + 4) by omega]) (w := C₃) ((g₂.2 C₃).1 (by simp))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, p₀, p₁, p₂, p₃, p₀', p₁',
    p₂', Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, zero_add, add_zero]
    at eA₀ eA₁ eP₀ eP₁ eB₀ eB₁ eR₀ eC₃
  have hB₁₂ : G.wt B₂ = G.wt B₁ := by
    rw [← q₁.2.1]
    exact hleft _ ⟨B₁, rfl⟩
  have hR₁₂ : G'.wt R₂ = G'.wt R₁ := by
    rw [← q₁'.2.1]
    exact hright _ ⟨R₁, rfl⟩
  have hP₀ : G'.wt P₀ = G.wt A₀ := (m₀ (A₀, P₀) (by simp)).wt_eq hacr
  have hP₁ : G'.wt P₁ = G.wt A₁ := (m₀ (A₁, P₁) (by simp)).wt_eq hacr
  have hS₂ : G'.wt S₂ = G.wt C₂ := (m₂ (C₂, S₂) (by simp)).wt_eq hacr
  rw [hG.wt_chain_eq_cheb hc _ (Nat.lt_succ_self _)] at eA₀ eA₁
  rw [hG'.wt_chain_eq_cheb hc' _ (Nat.lt_succ_self _)] at eP₀ eP₁
  rw [hP₀] at eP₀
  rw [hP₁, hR₁₂] at eP₁
  rw [hP₁, hS₂] at eR₀
  rw [hB₁₂] at eA₁
  have hA01 : A₀ ≠ A₁ := by simpa using g₀.1
  have hsum := wt_add_wt_eq_cheb hG (n := m + r + 1) (by omega) hc hA01
    (fun w => by rw [show m + r + 1 = m + (r + 1) by omega]; simp [← g₀.2])
    (by rw [Nat.add_sub_cancel]; exact p₀.1) (by rw [Nat.add_sub_cancel]; exact p₀.2)
  -- the three vertices above the branches have one weight
  have hR₀ : G'.wt R₀ = G.wt B₀ := by linear_combination eP₁ - eA₁ + eA₀ - eP₀
  rw [hR₀] at eR₀
  have h01 : G.wt B₁ = G.wt B₀ :=
    mul_left_cancel₀ (sub_ne_zero.2 (show (1 : ℝ) ≠ d ^ 2 from
      (show (1 : ℝ) < d ^ 2 by linarith).ne).symm)
      (by linear_combination (-d) * eB₁ + d * eR₀ - eA₀ + eA₁ - eC₃)
  have hwt : 3 * d * G.wt A₀ = d * cheb d (m + r + 1) + cheb d (m + r) := by
    linear_combination -2 * eA₀ + eA₁ + d * hsum + h01
  exact ⟨hwt, by rw [hP₀]; exact hwt⟩

/-- **Soundness of the test.** -/
theorem false_of_weedElevenOneDead {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄} (hst : L.IsStandard) (h5 : 5 < L.modulus ^ 2)
    (h21 : L.modulus ^ 2 ≤ 21 / 4) {m r : ℕ} {c : ℕ → L.PrincipalVertex}
    {c' : ℕ → L.dual.PrincipalVertex} (hc : L.wgraph.IsChainOf (m + r + 1) c)
    (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c') {lv : ℕ → List L.PrincipalVertex}
    {lv' : ℕ → List L.dual.PrincipalVertex} {s : List LevelUnits}
    (h : IsTruncationFrom (depthMatching L hst) m lv lv' s)
    (hdead : weedElevenOneDead r s = true) : False := by
  simp only [weedElevenOneDead, Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true] at hdead
  obtain ⟨hr, hs⟩ := hdead
  have hG := L.isGraded_wgraph hst
  have hG' : L.dual.wgraph.IsGraded L.modulus :=
    L.dual_modulus ▸ L.dual.isGraded_wgraph (L.dual_isStandard hst)
  have hd := L.modulus_pos
  obtain ⟨hd1, hd2⟩ := modulus_bounds hd h5 h21
  have hlt : ∀ {b b' : ℝ}, Even r →
      3 * L.modulus * b = L.modulus * cheb L.modulus (m + r + 1) + cheb L.modulus (m + r) →
      3 * L.modulus * b' = L.modulus * cheb L.modulus (m + r + 1) + cheb L.modulus (m + r) →
      2 * (b * b') < b * b' * (cheb L.modulus (m + r + 1) - cheb L.modulus (m + r - 1)) -
        cheb L.modulus (m + r) ^ 2 * (cheb L.modulus (m + r + 1) - b - b') := by
    intro b b' he hb hb'
    obtain rfl : b' = b :=
      mul_left_cancel₀ (mul_pos (by norm_num : (0 : ℝ) < 3) hd).ne' (hb'.trans hb.symm)
    rcases (by omega : m + r = 2 ∨ 3 ≤ m + r) with hk | hk
    · -- the branch at depth three
      rw [hk, cheb_two, cheb_add_two, cheb_two, cheb_one] at hb ⊢
      have hw0 : 3 * L.modulus * b' = L.modulus ^ 4 - L.modulus ^ 2 - 1 := by
        linear_combination hb
      have hv1 : (0 : ℝ) < L.modulus ^ 2 - 1 := by linarith
      have hlo : 706 / 1000 * (L.modulus ^ 2 - 1) ≤ b' := by
        nlinarith [mul_nonneg hv1.le (sq_nonneg (L.modulus - 9 / 4)),
          mul_nonneg (sub_nonneg.2 h5.le) (sub_nonneg.2 hd1), sq_nonneg (L.modulus - 9 / 4)]
      have hcub : 0 < (706 / 1000) ^ 2 * (L.modulus * (L.modulus ^ 2 - 3) - 2) +
          2 * (706 / 1000) * (L.modulus ^ 2 - 1) - L.modulus * (L.modulus ^ 2 - 2) := by
        nlinarith [mul_nonneg (sub_nonneg.2 hd1) (sub_nonneg.2 hd2), mul_nonneg
          (mul_nonneg (sub_nonneg.2 hd1) (sub_nonneg.2 hd2)) hd.le]
      have hK : 0 ≤ L.modulus * (L.modulus ^ 2 - 3) - 2 := by nlinarith
      have hsq : (706 / 1000 * (L.modulus ^ 2 - 1)) ^ 2 ≤ b' ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlo 2
      nlinarith [mul_le_mul_of_nonneg_right hsq hK, mul_pos (pow_pos hv1 2) hcub,
        mul_le_mul_of_nonneg_left hlo (sq_nonneg (L.modulus ^ 2 - 1))]
    obtain ⟨k, hk⟩ : ∃ k, m + r = k + 3 := ⟨m + r - 3, by omega⟩
    obtain ⟨ρ, hρ, hρ1, hρ2, hv⟩ := exists_chain_ratio hd h5 h21 k
    have hu : cheb L.modulus (k + 2) =
        L.modulus * cheb L.modulus (k + 3) - cheb L.modulus (k + 4) := by
      rw [cheb_add_two _ (k + 2)]
      ring
    rw [hk, show k + 3 + 1 = k + 4 from rfl, show k + 3 - 1 = k + 2 from rfl]
    rw [hk, show k + 3 + 1 = k + 4 from rfl] at hb
    rw [hu, hρ]
    rw [hρ] at hb
    obtain ⟨β, rfl⟩ : ∃ β, b' = β * cheb L.modulus (k + 3) :=
      ⟨b' / cheb L.modulus (k + 3), (div_mul_cancel₀ _ (by linarith)).symm⟩
    have hβ : 3 * L.modulus * β = L.modulus * ρ + 1 :=
      mul_right_cancel₀ (show cheb L.modulus (k + 3) ≠ 0 by linarith) (by linear_combination hb)
    refine square_lt_of_bounds hd2 hv hρ1 hρ2 (bl := 6785 / 10000) (bh := 726 / 1000)
      (cl := 6785 / 10000) (ch := 726 / 1000) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
      (by norm_num) (by norm_num) <;>
    nlinarith
  rcases hs with hs | hs
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail hs
    obtain ⟨he, A, P, hA, hP, hb, hb'⟩ := wt_weedElevenOne hG hG' (wt_depthMatching_left hst)
      (wt_depthMatching_right hst) (fun _ hn => wt_depthMatching_across hst hn) (by linarith)
      (by omega) hc hc' hkv
    refine false_of_square_lt (hG.wt_pos A) (hG'.wt_pos P) ?_ (hlt he hb hb')
    refine sq_le_of_truncation hst (by omega) hc hc' hkv
      (by simp [length_chainState, weedElevenOneTail]) ?_ ?_ 0 0 hA hP ?_
    · exact congrArg LevelUnits.leftRows
        (levelAt_chainState_append r (i := 0) (by simp [weedElevenOneTail]))
    · exact congrArg LevelUnits.rightRows
        (levelAt_chainState_append r (i := 0) (by simp [weedElevenOneTail]))
    · rw [branchTwistedColumns, if_pos (Nat.even_iff.1 he),
        show r + 2 = r + 1 + 1 from rfl, levelAt_chainState_append r (i := 1)
          (by simp [weedElevenOneTail])]
      rfl
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail_exchange hs
    obtain ⟨he, A, P, hA, hP, hb, hb'⟩ := wt_weedElevenOne hG' hG (wt_depthMatching_right hst)
      (wt_depthMatching_left hst) (fun n hn v => by
        have := wt_depthMatching_across hst hn (((depthMatching L hst).across n hn).symm v)
        rw [Equiv.apply_symm_apply] at this
        exact this.symm) (by linarith) (by omega) hc' hc hkv
    have hk := hkv.exchange
    refine false_of_square_lt (hG.wt_pos P) (hG'.wt_pos A) ?_ (hlt he hb' hb)
    refine sq_le_of_truncation hst (by omega) hc hc' hk
      (by simp [length_chainState, weedElevenOneTail]) ?_ ?_ 0 0 hP hA ?_
    all_goals simp only [List.map_append, map_exchange_chainState]
    · exact congrArg LevelUnits.leftRows
        (levelAt_chainState_append r (i := 0) (by simp [weedElevenOneTail]))
    · exact congrArg LevelUnits.rightRows
        (levelAt_chainState_append r (i := 0) (by simp [weedElevenOneTail]))
    · rw [branchTwistedColumns, if_pos (Nat.even_iff.1 he),
        show r + 2 = r + 1 + 1 from rfl, levelAt_chainState_append r (i := 1)
          (by simp [weedElevenOneTail])]
      rfl

end FarTopology.Subf

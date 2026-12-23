import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.BranchPairs
import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.SquareBounds
import Canon.Lemmas.SmallIndexSubfactors.Completeness.WeedPrefix
import Canon.Lemmas.SmallIndexSubfactors.Duality.Matching
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.LevelEquations
import Mathlib.Tactic.LinearCombination

/-!
# The weed W11.2 between index five and `21 / 4`

A state contains the second weed of annular multiplicities `*11` in the list of Afzaly, Morrison
and Penneys if past `r ≥ 2` chain edges it has that weed's five depths in either orientation. In
such a truncation the two bivalent branches, which have no common neighbour, have equal weights,
affine in the weights of the end of the chain, and the square at the branch point fails.

## Main definitions

* `FarTopology.Subf.weedElevenTwoDead`: the test.

## Main results

* `FarTopology.Subf.wt_weedElevenTwo`: the weight of the bivalent branches.
* `FarTopology.Subf.false_of_weedElevenTwoDead`: soundness of the test.
-/

namespace FarTopology.Subf

open GapArithmetic LambdaLattice Subfactor.Gap SmallIndexSubfactors
  SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

/-- The five depths of the weed W11.2. -/
def weedElevenTwoTail : List LevelUnits :=
  [.odd [([1], [1]), ([1], [1])],
    .even [Sum.inl [1, 0], Sum.inr ([0, 1], [1, 0])] [Sum.inl [1, 0], Sum.inr ([0, 1], [1, 0])],
    .odd [([0, 0, 1], [0, 0, 1]), ([0, 1, 0], [0, 1, 0]), ([1, 0, 0], [0, 1, 0]),
      ([0, 1, 0], [1, 0, 0])],
    .even
      [Sum.inl [0, 0, 0, 1], Sum.inr ([0, 1, 0, 0], [1, 0, 0, 0]),
        Sum.inr ([0, 0, 1, 0], [1, 0, 0, 0])]
      [Sum.inl [0, 0, 1, 0], Sum.inr ([0, 1, 0, 0], [1, 0, 0, 0]),
        Sum.inr ([0, 0, 0, 1], [1, 0, 0, 0])],
    .odd [([1, 0, 0, 0, 0], [0, 0, 0, 0, 1]), ([0, 0, 0, 0, 1], [1, 0, 0, 0, 0]),
      ([0, 1, 0, 0, 0], [0, 0, 0, 1, 0]), ([0, 0, 0, 1, 0], [0, 1, 0, 0, 0]),
      ([0, 0, 0, 1, 0], [0, 0, 0, 1, 0])]]

/-- The test on a state with `r` chain edges. -/
def weedElevenTwoDead (r : ℕ) (s : List LevelUnits) : Bool :=
  Nat.ble 2 r &&
    (hasTail r weedElevenTwoTail s ||
      hasTail r (weedElevenTwoTail.map LevelUnits.exchange) s)

/-- The bivalent branches of a truncation with the depths of W11.2: the second of either
graph. -/
theorem wt_weedElevenTwo {V V' : Type*} {G : WGraph V} {G' : WGraph V'} {d : ℝ}
    (hG : G.IsGraded d) (hG' : G'.IsGraded d) {D : DepthMatching G G'}
    (hleft : ∀ n (v : {v // G.depth v = n}), G.wt (D.left n v).1 = G.wt v.1)
    (hacr : ∀ n (hn : Odd n) (v : {v // G.depth v = n}), G'.wt (D.across n hn v).1 = G.wt v.1)
    {m r : ℕ} (hr : 1 ≤ r) {c : ℕ → V} {c' : ℕ → V'}
    (hc : G.IsChainOf (m + r + 1) c) (hc' : G'.IsChainOf (m + r + 1) c') {kv : ℕ → List V}
    {kv' : ℕ → List V'}
    (h : IsTruncationFrom D m kv kv' (chainState r ++ weedElevenTwoTail)) :
    Even r ∧ ∃ A P β, (kv (r + 1))[1]? = some A ∧ (kv' (r + 1))[1]? = some P ∧
      (3 * d ^ 4 - 4 * d ^ 2 - 1) * β = (d ^ 4 - d ^ 2 - 1) *
        (d * cheb d (m + r + 1) - 2 * cheb d (m + r)) - cheb d (m + r) ∧
      d * G.wt A = cheb d (m + r) + β ∧ d * G'.wt P = cheb d (m + r) + β := by
  have hodd : Odd (m + (r + 1)) := by
    have := h.describes r (by simp [length_chainState, weedElevenTwoTail])
    rw [List.getElem_append_right (by simp [length_chainState])] at this
    simp only [length_chainState, Nat.sub_self, weedElevenTwoTail, List.getElem_cons_zero] at this
    exact this.1
  have ho : Odd (r + 1) := Nat.not_even_iff_odd.1 fun h0 =>
    Nat.not_even_iff_odd.2 hodd (h.even_add_iff.2 h0)
  have he : Even r := by
    obtain ⟨t, ht⟩ := ho
    exact ⟨t, by omega⟩
  obtain ⟨g₀, g₀', p₀, p₀'⟩ := h.rows_tail (i := 0) (by simp [weedElevenTwoTail])
  obtain ⟨g₁, g₁', p₁, p₁'⟩ := h.rows_tail (i := 1) (by simp [weedElevenTwoTail])
  obtain ⟨g₂, g₂', p₂, p₂'⟩ := h.rows_tail (i := 2) (by simp [weedElevenTwoTail])
  obtain ⟨g₃, -, p₃, -⟩ := h.rows_tail (i := 3) (by simp [weedElevenTwoTail])
  obtain ⟨g₄, -, p₄, -⟩ := h.rows_tail (i := 4) (by simp [weedElevenTwoTail])
  obtain ⟨q₁, -⟩ := h.twinList_tail (i := 1) (by simp [weedElevenTwoTail]) ho.add_one
  obtain ⟨q₃, -⟩ := h.twinList_tail (i := 3) (by simp [weedElevenTwoTail])
    (ho.add_odd (by decide : Odd 3))
  have m₀ := h.matched_tail (i := 0) (by simp [weedElevenTwoTail]) ho
  have m₂ := h.matched_tail (i := 2) (by simp [weedElevenTwoTail]) (ho.add_even even_two)
  simp only [Nat.add_zero, show r + 1 + 1 = r + 2 from rfl, show r + 2 + 1 = r + 3 from rfl,
    show r + 3 + 1 = r + 4 from rfl, show r + 4 + 1 = r + 5 from rfl, weedElevenTwoTail,
    List.getElem_cons_zero, List.getElem_cons_succ, LevelUnits.leftRows, LevelUnits.rightRows,
    LevelUnits.leftUnits, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, unitRows, List.cons_append, List.nil_append, List.append_nil]
    at g₀ g₀' g₁ g₁' g₂ g₂' g₃ g₄ p₀ p₀' p₁ p₁' p₂ p₂' p₃ p₄ q₁ q₃ m₀ m₂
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
  obtain ⟨E₀, E₁, E₂, E₃, E₄, hE⟩ : ∃ a b c d e, kv (r + 4) = [a, b, c, d, e] := by
    have hl : (kv (r + 4)).length = 5 := by simpa using congrArg List.length p₃
    match kv (r + 4), hl with
    | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
  obtain ⟨H₀, H₁, H₂, H₃, H₄, hH⟩ : ∃ a b c d e, kv (r + 5) = [a, b, c, d, e] := by
    have hl : (kv (r + 5)).length = 5 := by simpa using congrArg List.length p₄
    match kv (r + 5), hl with
    | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
  have hb := levelList_eq_chain hc (Nat.lt_succ_self _)
    (h.isLevelList_left r (by simp [length_chainState]))
  have hb' := levelList_eq_chain hc' (Nat.lt_succ_self _)
    (h.isLevelList_right r (by simp [length_chainState]))
  rw [hA] at g₀ p₀ p₁ m₀
  rw [hP] at g₀' p₀' p₁' m₀
  rw [hB] at g₁ p₁ p₂ q₁
  rw [hR] at g₁' p₁' p₂'
  rw [hC] at g₂ p₂ p₃ m₂
  rw [hS] at g₂' p₂' m₂
  rw [hE] at g₃ p₃ p₄ q₃
  rw [hH] at g₄ p₄
  rw [hb] at p₀
  rw [hb'] at p₀'
  simp only [List.map_cons, List.map_nil, twinList, List.cons.injEq, and_true] at q₁ q₃
  simp only [List.map_cons, List.map_nil, levelRow, List.cons.injEq, and_true]
    at p₀ p₁ p₂ p₃ p₄ p₀' p₁' p₂'
  refine ⟨he, A₁, P₁, G.wt B₁, by rw [hA]; rfl, by rw [hP]; rfl, ?_⟩
  have hbl : IsLevelList G (m + r) [c (m + r)] :=
    hb ▸ h.isLevelList_left r (by simp [length_chainState])
  have hbl' : IsLevelList G' (m + r) [c' (m + r)] :=
    hb' ▸ h.isLevelList_right r (by simp [length_chainState])
  -- the eigenvector equations
  have eA₀ := sum_map_add_sum_map_eq hG hbl (above := [B₀, B₁, B₂])
    (by rwa [show m + r + 2 = m + (r + 2) by omega]) (w := A₀) ((g₀.2 A₀).1 (by simp))
  have eA₁ := sum_map_add_sum_map_eq hG hbl (above := [B₀, B₁, B₂])
    (by rwa [show m + r + 2 = m + (r + 2) by omega]) (w := A₁) ((g₀.2 A₁).1 (by simp))
  have eP₁ := sum_map_add_sum_map_eq hG' hbl' (above := [R₀, R₁, R₂])
    (by rwa [show m + r + 2 = m + (r + 2) by omega]) (w := P₁) ((g₀'.2 P₁).1 (by simp))
  have eB₀ := sum_map_add_sum_map_eq hG g₀ (above := [C₀, C₁, C₂, C₃])
    (by rwa [show m + (r + 1) + 2 = m + (r + 3) by omega]) (w := B₀) ((g₁.2 B₀).1 (by simp))
  have eB₂ := sum_map_add_sum_map_eq hG g₀ (above := [C₀, C₁, C₂, C₃])
    (by rwa [show m + (r + 1) + 2 = m + (r + 3) by omega]) (w := B₂) ((g₁.2 B₂).1 (by simp))
  have eR₁ := sum_map_add_sum_map_eq hG' g₀' (above := [S₀, S₁, S₂, S₃])
    (by rwa [show m + (r + 1) + 2 = m + (r + 3) by omega]) (w := R₁) ((g₁'.2 R₁).1 (by simp))
  have eC₁ := sum_map_add_sum_map_eq hG g₁ (above := [E₀, E₁, E₂, E₃, E₄])
    (by rwa [show m + (r + 2) + 2 = m + (r + 4) by omega]) (w := C₁) ((g₂.2 C₁).1 (by simp))
  have eE₂ := sum_map_add_sum_map_eq hG g₂ (above := [H₀, H₁, H₂, H₃, H₄])
    (by rwa [show m + (r + 3) + 2 = m + (r + 5) by omega]) (w := E₂) ((g₃.2 E₂).1 (by simp))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, p₀, p₁, p₂, p₃, p₄, p₀',
    p₁', p₂', Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, zero_add, add_zero]
    at eA₀ eA₁ eP₁ eB₀ eB₂ eR₁ eC₁ eE₂
  have hB₁₂ : G.wt B₂ = G.wt B₁ := by
    rw [← q₁.2.1]
    exact hleft _ ⟨B₁, rfl⟩
  have hE₁₂ : G.wt E₂ = G.wt E₁ := by
    rw [← q₃.2.1]
    exact hleft _ ⟨E₁, rfl⟩
  have hP₁ : G'.wt P₁ = G.wt A₁ := (m₀ (A₁, P₁) (by simp)).wt_eq hacr
  have hS₁ : G'.wt S₁ = G.wt C₁ := (m₂ (C₁, S₁) (by simp)).wt_eq hacr
  have hS₂ : G'.wt S₂ = G.wt C₂ := (m₂ (C₂, S₂) (by simp)).wt_eq hacr
  rw [hG.wt_chain_eq_cheb hc _ (Nat.lt_succ_self _)] at eA₀ eA₁
  rw [hG'.wt_chain_eq_cheb hc' _ (Nat.lt_succ_self _)] at eP₁
  rw [hP₁] at eP₁
  rw [hP₁, show G'.wt R₁ = G.wt B₁ by linear_combination eP₁ - eA₁, hS₁, hS₂] at eR₁
  rw [hB₁₂] at eA₀ eB₂
  rw [hE₁₂] at eE₂
  have hA01 : A₀ ≠ A₁ := by simpa using g₀.1
  have hsum := wt_add_wt_eq_cheb hG (n := m + r + 1) (by omega) hc hA01
    (fun w => by rw [show m + r + 1 = m + (r + 1) by omega]; simp [← g₀.2])
    (by rw [Nat.add_sub_cancel]; exact p₀.1) (by rw [Nat.add_sub_cancel]; exact p₀.2)
  have hC : d ^ 2 * G.wt C₁ = 2 * (d * G.wt B₁) - G.wt A₀ := by
    linear_combination -d * eC₁ - eE₂ + eB₂
  have hC₁ : G.wt C₁ = d * G.wt B₁ - G.wt A₁ - d * G.wt B₀ + G.wt A₀ := by
    linear_combination eR₁ - eB₀
  refine ⟨?_, by linear_combination -eA₁, by rw [hP₁]; linear_combination -eA₁⟩
  linear_combination d * hC - d ^ 3 * hC₁ + d ^ 4 * eA₀ + (d ^ 4 - 2 * d ^ 2 - 1) * eA₁ +
    (d ^ 5 - d ^ 3 - d) * hsum

/-- **Soundness of the test.** -/
theorem false_of_weedElevenTwoDead {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄} (hst : L.IsStandard) (h5 : 5 < L.modulus ^ 2)
    (h21 : L.modulus ^ 2 ≤ 21 / 4) {m r : ℕ} {c : ℕ → L.PrincipalVertex}
    {c' : ℕ → L.dual.PrincipalVertex} (hc : L.wgraph.IsChainOf (m + r + 1) c)
    (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c') {lv : ℕ → List L.PrincipalVertex}
    {lv' : ℕ → List L.dual.PrincipalVertex} {s : List LevelUnits}
    (h : IsTruncationFrom (depthMatching L hst) m lv lv' s)
    (hdead : weedElevenTwoDead r s = true) : False := by
  simp only [weedElevenTwoDead, Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true] at hdead
  obtain ⟨hr, hs⟩ := hdead
  have hG := L.isGraded_wgraph hst
  have hG' : L.dual.wgraph.IsGraded L.modulus :=
    L.dual_modulus ▸ L.dual.isGraded_wgraph (L.dual_isStandard hst)
  have hd := L.modulus_pos
  obtain ⟨hd1, hd2⟩ := modulus_bounds hd h5 h21
  have hlt : ∀ {b b' β : ℝ}, Even r →
      (3 * L.modulus ^ 4 - 4 * L.modulus ^ 2 - 1) * β =
        (L.modulus ^ 4 - L.modulus ^ 2 - 1) * (L.modulus * cheb L.modulus (m + r + 1) -
          2 * cheb L.modulus (m + r)) - cheb L.modulus (m + r) →
      L.modulus * b = cheb L.modulus (m + r) + β →
      L.modulus * b' = cheb L.modulus (m + r) + β →
      2 * (b * b') < b * b' * (cheb L.modulus (m + r + 1) - cheb L.modulus (m + r - 1)) -
        cheb L.modulus (m + r) ^ 2 * (cheb L.modulus (m + r + 1) - b - b') := by
    intro b b' β he hβ hb hb'
    obtain rfl : b' = b := mul_left_cancel₀ hd.ne' (hb'.trans hb.symm)
    have hq : (54 : ℝ) ≤ 3 * L.modulus ^ 4 - 4 * L.modulus ^ 2 - 1 := by nlinarith
    have hdle : L.modulus ≤ (L.modulus ^ 2 + 507 / 100) * 10 / 45 := by
      nlinarith [sq_nonneg (L.modulus - 9 / 4)]
    rcases (by omega : m + r = 2 ∨ 3 ≤ m + r) with hk | hk
    · -- the branch at depth three
      rw [hk, cheb_two, cheb_add_two, cheb_two, cheb_one] at hβ
      rw [hk, cheb_two] at hb
      rw [hk, cheb_two, cheb_add_two, cheb_two, cheb_one]
      have hv1 : (0 : ℝ) < L.modulus ^ 2 - 1 := by linarith
      have hq' : 712 / 1000 * ((L.modulus ^ 2 + 507 / 100) * 10 / 45) * (L.modulus ^ 2 - 1) -
          (L.modulus ^ 2 - 1) ≤ β := by
        refine le_of_mul_le_mul_left ?_
          (by linarith : (0 : ℝ) < 3 * L.modulus ^ 4 - 4 * L.modulus ^ 2 - 1)
        rw [hβ]
        nlinarith [mul_nonneg (sub_nonneg.2 h5.le) (sub_nonneg.2 h21), mul_nonneg
          (mul_nonneg (sub_nonneg.2 h5.le) (sub_nonneg.2 h21)) (sq_nonneg L.modulus)]
      have hlo : 712 / 1000 * (L.modulus ^ 2 - 1) ≤ b' := by
        nlinarith [mul_le_mul_of_nonneg_right hdle hv1.le]
      have hcub : 0 < (712 / 1000) ^ 2 * (L.modulus * (L.modulus ^ 2 - 3) - 2) +
          2 * (712 / 1000) * (L.modulus ^ 2 - 1) - L.modulus * (L.modulus ^ 2 - 2) := by
        nlinarith [mul_nonneg (sub_nonneg.2 hd1) (sub_nonneg.2 hd2), mul_nonneg
          (mul_nonneg (sub_nonneg.2 hd1) (sub_nonneg.2 hd2)) hd.le]
      have hK : 0 ≤ L.modulus * (L.modulus ^ 2 - 3) - 2 := by nlinarith
      have hsq : (712 / 1000 * (L.modulus ^ 2 - 1)) ^ 2 ≤ b' ^ 2 :=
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
    rw [hk, show k + 3 + 1 = k + 4 from rfl, hρ] at hβ
    rw [hk] at hb
    rw [hu, hρ]
    have hne : cheb L.modulus (k + 3) ≠ 0 := by linarith
    obtain ⟨γ, rfl⟩ : ∃ γ, β = γ * cheb L.modulus (k + 3) :=
      ⟨β / cheb L.modulus (k + 3), (div_mul_cancel₀ _ hne).symm⟩
    obtain ⟨α, rfl⟩ : ∃ α, b' = α * cheb L.modulus (k + 3) :=
      ⟨b' / cheb L.modulus (k + 3), (div_mul_cancel₀ _ hne).symm⟩
    have hγ : (3 * L.modulus ^ 4 - 4 * L.modulus ^ 2 - 1) * γ =
        (L.modulus ^ 4 - L.modulus ^ 2 - 1) * (L.modulus * ρ - 2) - 1 :=
      mul_right_cancel₀ hne (by linear_combination hβ)
    have hα : L.modulus * α = 1 + γ := mul_right_cancel₀ hne (by linear_combination hb)
    have hc1 : 0 ≤ 682 / 1000 * (3 * L.modulus ^ 4 - 4 * L.modulus ^ 2 - 1) -
        8 / 5 * (L.modulus ^ 4 - L.modulus ^ 2 - 1) := by nlinarith
    have hc2 : (682 / 1000 * (3 * L.modulus ^ 4 - 4 * L.modulus ^ 2 - 1) -
        8 / 5 * (L.modulus ^ 4 - L.modulus ^ 2 - 1)) * ((L.modulus ^ 2 + 507 / 100) * 10 / 45) ≤
        L.modulus ^ 2 * (L.modulus ^ 2 - 2) := by
      nlinarith [mul_nonneg (sub_nonneg.2 h5.le) (sub_nonneg.2 h21)]
    have hγ0 : 682 / 1000 * L.modulus - 1 ≤ γ := by
      refine le_of_mul_le_mul_left ?_
        (by linarith : (0 : ℝ) < 3 * L.modulus ^ 4 - 4 * L.modulus ^ 2 - 1)
      rw [hγ]
      nlinarith [mul_le_mul_of_nonneg_left hdle hc1,
        mul_le_mul_of_nonneg_left hρ1 (mul_nonneg hd.le
          (show (0 : ℝ) ≤ L.modulus ^ 4 - L.modulus ^ 2 - 1 by nlinarith))]
    have hlo : 682 / 1000 ≤ α := by nlinarith
    refine square_lt_of_lower_bounds hd2 hv hρ1 (bl := 682 / 1000) (cl := 682 / 1000)
      (by norm_num) (by norm_num) hlo hlo ?_
    nlinarith
  rcases hs with hs | hs
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail hs
    obtain ⟨he, A, P, β, hA, hP, hβ, hb, hb'⟩ := wt_weedElevenTwo hG hG' (wt_depthMatching_left hst)
      (fun _ hn => wt_depthMatching_across hst hn) (by omega) hc hc' hkv
    refine false_of_square_lt (hG.wt_pos A) (hG'.wt_pos P) ?_ (hlt he hβ hb hb')
    refine sq_le_of_truncation hst (by omega) hc hc' hkv
      (by simp [length_chainState, weedElevenTwoTail]) ?_ ?_ 1 1 hA hP ?_
    · exact congrArg LevelUnits.leftRows
        (levelAt_chainState_append r (i := 0) (by simp [weedElevenTwoTail]))
    · exact congrArg LevelUnits.rightRows
        (levelAt_chainState_append r (i := 0) (by simp [weedElevenTwoTail]))
    · rw [branchTwistedColumns, if_pos (Nat.even_iff.1 he),
        show r + 2 = r + 1 + 1 from rfl, levelAt_chainState_append r (i := 1)
          (by simp [weedElevenTwoTail])]
      rfl
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail_exchange hs
    obtain ⟨he, A, P, β, hA, hP, hβ, hb, hb'⟩ :=
      wt_weedElevenTwo hG' hG (wt_depthMatching_right hst)
      (fun n hn v => by
        have := wt_depthMatching_across hst hn (((depthMatching L hst).across n hn).symm v)
        rw [Equiv.apply_symm_apply] at this
        exact this.symm) (by omega) hc' hc hkv
    have hk := hkv.exchange
    refine false_of_square_lt (hG.wt_pos P) (hG'.wt_pos A) ?_ (hlt he hβ hb' hb)
    refine sq_le_of_truncation hst (by omega) hc hc' hk
      (by simp [length_chainState, weedElevenTwoTail]) ?_ ?_ 1 1 hP hA ?_
    all_goals simp only [List.map_append, map_exchange_chainState]
    · exact congrArg LevelUnits.leftRows
        (levelAt_chainState_append r (i := 0) (by simp [weedElevenTwoTail]))
    · exact congrArg LevelUnits.rightRows
        (levelAt_chainState_append r (i := 0) (by simp [weedElevenTwoTail]))
    · rw [branchTwistedColumns, if_pos (Nat.even_iff.1 he),
        show r + 2 = r + 1 + 1 from rfl, levelAt_chainState_append r (i := 1)
          (by simp [weedElevenTwoTail])]
      rfl

end FarTopology.Subf

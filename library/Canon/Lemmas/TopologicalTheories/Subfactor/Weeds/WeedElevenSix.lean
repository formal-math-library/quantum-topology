import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.BranchPairs
import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.SquareBounds
import Canon.Lemmas.SmallIndexSubfactors.Completeness.WeedPrefix
import Canon.Lemmas.SmallIndexSubfactors.Duality.Matching
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.LevelEquations
import Mathlib.Tactic.LinearCombination

/-!
# The weed W11.6 between index five and `21 / 4`

A state contains the sixth weed of annular multiplicities `*11` in the list of Afzaly, Morrison
and Penneys if past `r ≥ 2` chain edges it has that weed's five depths in either orientation. In
such a truncation the weights of the two bivalent branches, which have no common neighbour, are
affine in the weights of the end of the chain, and with lower bounds for them the square at the
branch point fails.

## Main definitions

* `FarTopology.Subf.weedElevenSixDead`: the test.

## Main results

* `FarTopology.Subf.wt_weedElevenSix`: the weight of the bivalent branches.
* `FarTopology.Subf.false_of_weedElevenSixDead`: soundness of the test.
-/

namespace FarTopology.Subf

open GapArithmetic LambdaLattice Subfactor.Gap SmallIndexSubfactors
  SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

/-- The five depths of the weed W11.6. -/
def weedElevenSixTail : List LevelUnits :=
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
    .odd [([1, 0], [1, 0]), ([1, 0], [0, 1]), ([0, 1], [1, 0])],
    .even [Sum.inl [0, 1, 0], Sum.inl [0, 0, 1], Sum.inr ([0, 0, 1], [1, 0, 0])]
      [Sum.inl [0, 0, 1], Sum.inl [0, 1, 0], Sum.inr ([0, 1, 0], [1, 0, 0])],
    .odd [([1, 0, 0, 0], [0, 0, 0, 1]), ([0, 0, 1, 0], [0, 0, 1, 0]),
      ([0, 0, 0, 1], [1, 0, 0, 0]), ([1, 0, 0, 0], [0, 1, 0, 0])],
    .even [Sum.inl [0, 0, 1, 0], Sum.inr ([0, 1, 0, 0], [1, 0, 0, 0])]
      [Sum.inl [1, 0, 0, 0], Sum.inr ([0, 0, 1, 0], [0, 1, 0, 0]),
        Sum.inr ([0, 0, 0, 1], [1, 0, 0, 0])]]

/-- The test on a state with `r` chain edges. -/
def weedElevenSixDead (r : ℕ) (s : List LevelUnits) : Bool :=
  Nat.ble 2 r &&
    (hasTail r weedElevenSixTail s ||
      hasTail r (weedElevenSixTail.map LevelUnits.exchange) s)

/-- The bivalent branches of a truncation with the depths of W11.6: the second of either
graph. -/
theorem wt_weedElevenSix {V V' : Type*} {G : WGraph V} {G' : WGraph V'} {d : ℝ}
    (hG : G.IsGraded d) (hG' : G'.IsGraded d) {D : DepthMatching G G'}
    (hleft : ∀ n (v : {v // G.depth v = n}), G.wt (D.left n v).1 = G.wt v.1)
    (hright : ∀ n (v : {v // G'.depth v = n}), G'.wt (D.right n v).1 = G'.wt v.1)
    (hacr : ∀ n (hn : Odd n) (v : {v // G.depth v = n}), G'.wt (D.across n hn v).1 = G.wt v.1)
    {m r : ℕ} (hr : 1 ≤ r) {c : ℕ → V} {c' : ℕ → V'}
    (hc : G.IsChainOf (m + r + 1) c) (hc' : G'.IsChainOf (m + r + 1) c') {kv : ℕ → List V}
    {kv' : ℕ → List V'}
    (h : IsTruncationFrom D m kv kv' (chainState r ++ weedElevenSixTail)) :
    Even (r + 1) ∧ ∃ A P β₁ β₂, (kv (r + 1))[1]? = some A ∧ (kv' (r + 1))[1]? = some P ∧
      (2 * d ^ 2 - 3) * β₂ + d ^ 2 * β₁ =
        (d ^ 2 - 1) * (d * cheb d (m + r + 1) - 2 * cheb d (m + r)) ∧
      d ^ 2 * (3 * d ^ 4 - 14 * d ^ 2 + 13) * β₁ = (d ^ 6 - 4 * d ^ 4 + 2 * d ^ 2 + 2) *
        (d * cheb d (m + r + 1) - 2 * cheb d (m + r)) - (2 * d ^ 2 - 3) * cheb d (m + r) ∧
      d * G.wt A = cheb d (m + r) + β₂ ∧ d * G'.wt P = cheb d (m + r) + β₁ := by
  have heven : Even (m + (r + 1)) := by
    have := h.describes r (by simp [length_chainState, weedElevenSixTail])
    rw [List.getElem_append_right (by simp [length_chainState])] at this
    simp only [length_chainState, Nat.sub_self, weedElevenSixTail, List.getElem_cons_zero] at this
    exact this.1
  have he : Even (r + 1) := h.even_add_iff.1 heven
  obtain ⟨g₀, g₀', p₀, p₀'⟩ := h.rows_tail (i := 0) (by simp [weedElevenSixTail])
  obtain ⟨g₁, g₁', p₁, p₁'⟩ := h.rows_tail (i := 1) (by simp [weedElevenSixTail])
  obtain ⟨g₂, g₂', p₂, p₂'⟩ := h.rows_tail (i := 2) (by simp [weedElevenSixTail])
  obtain ⟨g₃, g₃', p₃, p₃'⟩ := h.rows_tail (i := 3) (by simp [weedElevenSixTail])
  obtain ⟨g₄, -, p₄, -⟩ := h.rows_tail (i := 4) (by simp [weedElevenSixTail])
  obtain ⟨q₂, q₂'⟩ := h.twinList_tail (i := 2) (by simp [weedElevenSixTail]) (he.add even_two)
  have m₁ := h.matched_tail (i := 1) (by simp [weedElevenSixTail]) he.add_one
  have m₃ := h.matched_tail (i := 3) (by simp [weedElevenSixTail]) (he.add_odd (by decide : Odd 3))
  simp only [Nat.add_zero, show r + 1 + 1 = r + 2 from rfl, show r + 2 + 1 = r + 3 from rfl,
    show r + 3 + 1 = r + 4 from rfl, show r + 4 + 1 = r + 5 from rfl, weedElevenSixTail,
    List.getElem_cons_zero, List.getElem_cons_succ, LevelUnits.leftRows, LevelUnits.rightRows,
    LevelUnits.leftUnits, LevelUnits.rightUnits, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, unitRows, List.cons_append, List.nil_append, List.append_nil]
    at g₀ g₀' g₁ g₁' g₂ g₂' g₃ g₃' g₄ p₀ p₀' p₁ p₁' p₂ p₂' p₃ p₃' p₄ q₂ q₂' m₁ m₃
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
  obtain ⟨E₀, E₁, E₂, E₃, hE⟩ : ∃ a b c d, kv (r + 4) = [a, b, c, d] := by
    have hl : (kv (r + 4)).length = 4 := by simpa using congrArg List.length p₃
    match kv (r + 4), hl with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  obtain ⟨F₀, F₁, F₂, F₃, hF⟩ : ∃ a b c d, kv' (r + 4) = [a, b, c, d] := by
    have hl : (kv' (r + 4)).length = 4 := by simpa using congrArg List.length p₃'
    match kv' (r + 4), hl with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  obtain ⟨H₀, H₁, H₂, hH⟩ := List.length_eq_three.1
    (show (kv (r + 5)).length = 3 by simpa using congrArg List.length p₄)
  have hb := levelList_eq_chain hc (Nat.lt_succ_self _)
    (h.isLevelList_left r (by simp [length_chainState]))
  have hb' := levelList_eq_chain hc' (Nat.lt_succ_self _)
    (h.isLevelList_right r (by simp [length_chainState]))
  rw [hA] at g₀ p₀ p₁
  rw [hP] at g₀' p₀' p₁'
  rw [hB] at g₁ p₁ p₂ m₁
  rw [hR] at g₁' p₁' p₂' m₁
  rw [hC] at g₂ p₂ p₃ q₂
  rw [hS] at g₂' p₂' p₃' q₂'
  rw [hE] at g₃ p₃ p₄ m₃
  rw [hF] at g₃' p₃' m₃
  rw [hH] at g₄ p₄
  rw [hb] at p₀
  rw [hb'] at p₀'
  simp only [List.map_cons, List.map_nil, twinList, List.cons.injEq, and_true] at q₂ q₂'
  simp only [List.map_cons, List.map_nil, levelRow, List.cons.injEq, and_true]
    at p₀ p₁ p₂ p₃ p₄ p₀' p₁' p₂' p₃'
  refine ⟨he, A₁, P₁, G.wt B₁, G.wt B₂, by rw [hA]; rfl, by rw [hP]; rfl, ?_⟩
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
  have eB₂ := sum_map_add_sum_map_eq hG g₀ (above := [C₀, C₁, C₂, C₃])
    (by rwa [show m + (r + 1) + 2 = m + (r + 3) by omega]) (w := B₂) ((g₁.2 B₂).1 (by simp))
  have eR₀ := sum_map_add_sum_map_eq hG' g₀' (above := [S₀, S₁, S₂, S₃])
    (by rwa [show m + (r + 1) + 2 = m + (r + 3) by omega]) (w := R₀) ((g₁'.2 R₀).1 (by simp))
  have eR₁ := sum_map_add_sum_map_eq hG' g₀' (above := [S₀, S₁, S₂, S₃])
    (by rwa [show m + (r + 1) + 2 = m + (r + 3) by omega]) (w := R₁) ((g₁'.2 R₁).1 (by simp))
  have eC₁ := sum_map_add_sum_map_eq hG g₁ (above := [E₀, E₁, E₂, E₃])
    (by rwa [show m + (r + 2) + 2 = m + (r + 4) by omega]) (w := C₁) ((g₂.2 C₁).1 (by simp))
  have eS₁ := sum_map_add_sum_map_eq hG' g₁' (above := [F₀, F₁, F₂, F₃])
    (by rwa [show m + (r + 2) + 2 = m + (r + 4) by omega]) (w := S₁) ((g₂'.2 S₁).1 (by simp))
  have eE₃ := sum_map_add_sum_map_eq hG g₂ (above := [H₀, H₁, H₂])
    (by rwa [show m + (r + 3) + 2 = m + (r + 5) by omega]) (w := E₃) ((g₃.2 E₃).1 (by simp))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, p₀, p₁, p₂, p₃, p₄, p₀',
    p₁', p₂', p₃', Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, zero_add, add_zero]
    at eA₀ eA₁ eP₀ eP₁ eB₀ eB₁ eB₂ eR₀ eR₁ eC₁ eS₁ eE₃
  have hC₂₃ : G.wt C₃ = G.wt C₂ := by
    rw [← q₂.2.2.1]
    exact hleft _ ⟨C₂, rfl⟩
  have hS₂₃ : G'.wt S₃ = G'.wt S₂ := by
    rw [← q₂'.2.2.1]
    exact hright _ ⟨S₂, rfl⟩
  have hR₀ : G'.wt R₀ = G.wt B₀ := (m₁ (B₀, R₀) (by simp)).wt_eq hacr
  have hR₁ : G'.wt R₁ = G.wt B₁ := (m₁ (B₁, R₁) (by simp)).wt_eq hacr
  have hR₂ : G'.wt R₂ = G.wt B₂ := (m₁ (B₂, R₂) (by simp)).wt_eq hacr
  have hF₃ : G'.wt F₃ = G.wt E₃ := (m₃ (E₃, F₃) (by simp)).wt_eq hacr
  rw [hG.wt_chain_eq_cheb hc _ (Nat.lt_succ_self _)] at eA₀ eA₁
  rw [hG'.wt_chain_eq_cheb hc' _ (Nat.lt_succ_self _)] at eP₀ eP₁
  rw [hR₀, hR₂] at eP₀
  rw [hR₁] at eP₁ eR₁
  rw [hR₀, hS₂₃] at eR₀
  rw [hR₁, hF₃] at eS₁
  rw [hC₂₃] at eB₀
  have hA01 : A₀ ≠ A₁ := by simpa using g₀.1
  have hsum := wt_add_wt_eq_cheb hG (n := m + r + 1) (by omega) hc hA01
    (fun w => by rw [show m + r + 1 = m + (r + 1) by omega]; simp [← g₀.2])
    (by rw [Nat.add_sub_cancel]; exact p₀.1) (by rw [Nat.add_sub_cancel]; exact p₀.2)
  have hD : G.wt B₀ + G.wt B₁ + G.wt B₂ = d * cheb d (m + r + 1) - 2 * cheb d (m + r) := by
    linear_combination eA₀ + eA₁ + d * hsum
  have h2 : (d ^ 2 - 2) * G.wt B₂ - (d ^ 2 - 1) * G.wt B₀ + G.wt B₁ = 0 := by
    linear_combination -d * eB₂ + d * eB₀ - eC₁ - eA₁ + eA₀
  have h1 : (d ^ 4 - 3 * d ^ 2 + 1) * G.wt B₁ - (d ^ 4 - d ^ 2 - 1) * G.wt B₀ +
      d ^ 2 * G.wt B₂ + cheb d (m + r) = 0 := by
    linear_combination -d ^ 2 * eS₁ - d * eE₃ + d * eB₁ - d ^ 3 * eR₁ + d ^ 3 * eR₀ -
      d ^ 2 * eP₁ + d ^ 2 * eP₀ + eA₀
  refine ⟨?_, ?_, by linear_combination -eA₁, by linear_combination -eP₁⟩
  · linear_combination h2 + (d ^ 2 - 1) * hD
  · linear_combination (2 * d ^ 2 - 3) * h1 + (2 * d ^ 2 - 3) * (d ^ 4 - d ^ 2 - 1) * hD -
      (d ^ 4 - 1) * h2 - (d ^ 4 - 1) * (d ^ 2 - 1) * hD

/-- A weight given by an equation affine in the chain quotient is bounded below by an affine
function of the modulus, from the value at the least quotient. -/
theorem sub_one_le_of_affine {d e ρ P q t κ γ : ℝ} (hd : 0 < d) (hρ : 8 / 5 ≤ ρ) (hP : 0 ≤ P)
    (hq : 0 < q) (he : d ≤ e) (hc : 0 ≤ κ * q - 8 / 5 * P)
    (hce : (κ * q - 8 / 5 * P) * e ≤ q - 2 * P + t) (hγ : q * γ = P * (d * ρ - 2) + t) :
    κ * d - 1 ≤ γ := by
  refine le_of_mul_le_mul_left ?_ hq
  rw [hγ]
  linarith [mul_le_mul_of_nonneg_left he hc, mul_le_mul_of_nonneg_left hρ (mul_nonneg hd.le hP)]

/-- The polynomial bounds behind the lower bounds on the branches of W11.6. -/
theorem weedElevenSix_polynomial_bounds {x : ℝ} (h5 : 5 ≤ x) (h21 : x ≤ 21 / 4) :
    (0 ≤ x ^ 3 - 4 * x ^ 2 + 2 * x + 2 ∧
      0 ≤ 7 / 10 * (x * (3 * x ^ 2 - 14 * x + 13)) - 8 / 5 * (x ^ 3 - 4 * x ^ 2 + 2 * x + 2) ∧
      (7 / 10 * (x * (3 * x ^ 2 - 14 * x + 13)) - 8 / 5 * (x ^ 3 - 4 * x ^ 2 + 2 * x + 2)) *
          ((x + 507 / 100) * 10 / 45) ≤
        x * (3 * x ^ 2 - 14 * x + 13) - 2 * (x ^ 3 - 4 * x ^ 2 + 2 * x + 2) + -(2 * x - 3)) ∧
    (0 ≤ 2 * x ^ 3 - 13 * x ^ 2 + 25 * x - 15 ∧
      0 ≤ 66 / 100 * ((2 * x - 3) * (3 * x ^ 2 - 14 * x + 13)) -
          8 / 5 * (2 * x ^ 3 - 13 * x ^ 2 + 25 * x - 15) ∧
      (66 / 100 * ((2 * x - 3) * (3 * x ^ 2 - 14 * x + 13)) -
            8 / 5 * (2 * x ^ 3 - 13 * x ^ 2 + 25 * x - 15)) * ((x + 507 / 100) * 10 / 45) ≤
        (2 * x - 3) * (3 * x ^ 2 - 14 * x + 13) - 2 * (2 * x ^ 3 - 13 * x ^ 2 + 25 * x - 15) +
          (2 * x - 3)) := by
  obtain ⟨y, rfl, hy0, hy1⟩ : ∃ y, x = 5 + y ∧ 0 ≤ y ∧ y ≤ 1 / 4 :=
    ⟨x - 5, by ring, by linarith, by linarith⟩
  have hy2 : y ^ 2 ≤ 1 / 4 * y := by nlinarith
  have hy3 : y ^ 3 ≤ 1 / 4 * y ^ 2 := by nlinarith
  have hy4 : y ^ 4 ≤ 1 / 4 * y ^ 3 := by nlinarith [pow_nonneg hy0 3]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
  nlinarith [pow_nonneg hy0 2, pow_nonneg hy0 3, pow_nonneg hy0 4]

/-- **Soundness of the test.** -/
theorem false_of_weedElevenSixDead {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄} (hst : L.IsStandard) (h5 : 5 < L.modulus ^ 2)
    (h21 : L.modulus ^ 2 ≤ 21 / 4) {m r : ℕ} {c : ℕ → L.PrincipalVertex}
    {c' : ℕ → L.dual.PrincipalVertex} (hc : L.wgraph.IsChainOf (m + r + 1) c)
    (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c') {lv : ℕ → List L.PrincipalVertex}
    {lv' : ℕ → List L.dual.PrincipalVertex} {s : List LevelUnits}
    (h : IsTruncationFrom (depthMatching L hst) m lv lv' s)
    (hdead : weedElevenSixDead r s = true) : False := by
  simp only [weedElevenSixDead, Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true] at hdead
  obtain ⟨hr, hs⟩ := hdead
  have hG := L.isGraded_wgraph hst
  have hG' : L.dual.wgraph.IsGraded L.modulus :=
    L.dual_modulus ▸ L.dual.isGraded_wgraph (L.dual_isStandard hst)
  have hd := L.modulus_pos
  obtain ⟨hd1, hd2⟩ := modulus_bounds hd h5 h21
  have hlt : ∀ {b b' β₁ β₂ : ℝ}, Even (r + 1) →
      (2 * L.modulus ^ 2 - 3) * β₂ + L.modulus ^ 2 * β₁ = (L.modulus ^ 2 - 1) *
        (L.modulus * cheb L.modulus (m + r + 1) - 2 * cheb L.modulus (m + r)) →
      L.modulus ^ 2 * (3 * L.modulus ^ 4 - 14 * L.modulus ^ 2 + 13) * β₁ =
        (L.modulus ^ 6 - 4 * L.modulus ^ 4 + 2 * L.modulus ^ 2 + 2) *
          (L.modulus * cheb L.modulus (m + r + 1) - 2 * cheb L.modulus (m + r)) -
        (2 * L.modulus ^ 2 - 3) * cheb L.modulus (m + r) →
      L.modulus * b = cheb L.modulus (m + r) + β₂ →
      L.modulus * b' = cheb L.modulus (m + r) + β₁ →
      2 * (b * b') < b * b' * (cheb L.modulus (m + r + 1) - cheb L.modulus (m + r - 1)) -
        cheb L.modulus (m + r) ^ 2 * (cheb L.modulus (m + r + 1) - b - b') := by
    intro b b' β₁ β₂ he h2 h1 hb hb'
    obtain ⟨k, hk⟩ : ∃ k, m + r = k + 3 := ⟨m + r - 3, by
      obtain ⟨t, ht⟩ := he
      omega⟩
    obtain ⟨ρ, hρ, hρ1, hρ2, hv⟩ := exists_chain_ratio hd h5 h21 k
    have hu : cheb L.modulus (k + 2) =
        L.modulus * cheb L.modulus (k + 3) - cheb L.modulus (k + 4) := by
      rw [cheb_add_two _ (k + 2)]
      ring
    rw [hk, show k + 3 + 1 = k + 4 from rfl, show k + 3 - 1 = k + 2 from rfl]
    rw [hk] at h1 h2 hb hb'
    rw [show k + 3 + 1 = k + 4 from rfl, hρ] at h1 h2
    rw [hu, hρ]
    have hne : cheb L.modulus (k + 3) ≠ 0 := by linarith
    obtain ⟨α₂, rfl⟩ : ∃ α, b = α * cheb L.modulus (k + 3) :=
      ⟨b / cheb L.modulus (k + 3), (div_mul_cancel₀ _ hne).symm⟩
    obtain ⟨α₁, rfl⟩ : ∃ α, b' = α * cheb L.modulus (k + 3) :=
      ⟨b' / cheb L.modulus (k + 3), (div_mul_cancel₀ _ hne).symm⟩
    obtain ⟨γ₁, rfl⟩ : ∃ γ, β₁ = γ * cheb L.modulus (k + 3) :=
      ⟨β₁ / cheb L.modulus (k + 3), (div_mul_cancel₀ _ hne).symm⟩
    obtain ⟨γ₂, rfl⟩ : ∃ γ, β₂ = γ * cheb L.modulus (k + 3) :=
      ⟨β₂ / cheb L.modulus (k + 3), (div_mul_cancel₀ _ hne).symm⟩
    have hα₂ : L.modulus * α₂ = 1 + γ₂ := mul_right_cancel₀ hne (by linear_combination hb)
    have hα₁ : L.modulus * α₁ = 1 + γ₁ := mul_right_cancel₀ hne (by linear_combination hb')
    have hγ₁ : L.modulus ^ 2 * (3 * L.modulus ^ 4 - 14 * L.modulus ^ 2 + 13) * γ₁ =
        (L.modulus ^ 6 - 4 * L.modulus ^ 4 + 2 * L.modulus ^ 2 + 2) * (L.modulus * ρ - 2) -
          (2 * L.modulus ^ 2 - 3) :=
      mul_right_cancel₀ hne (by linear_combination h1)
    have hγ₂ : (2 * L.modulus ^ 2 - 3) * (3 * L.modulus ^ 4 - 14 * L.modulus ^ 2 + 13) * γ₂ =
        (2 * L.modulus ^ 6 - 13 * L.modulus ^ 4 + 25 * L.modulus ^ 2 - 15) *
          (L.modulus * ρ - 2) + (2 * L.modulus ^ 2 - 3) :=
      mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hd.ne') hne) (by
        linear_combination L.modulus ^ 2 * (3 * L.modulus ^ 4 - 14 * L.modulus ^ 2 + 13) * h2 -
          L.modulus ^ 2 * h1)
    have hdle : L.modulus ≤ (L.modulus ^ 2 + 507 / 100) * 10 / 45 := by
      nlinarith [sq_nonneg (L.modulus - 9 / 4)]
    have hg : (18 : ℝ) ≤ 3 * L.modulus ^ 4 - 14 * L.modulus ^ 2 + 13 := by nlinarith
    obtain ⟨⟨hP, hc1, hce1⟩, hR, hc2, hce2⟩ := weedElevenSix_polynomial_bounds h5.le h21
    have hg' : 0 < 3 * (L.modulus ^ 2) ^ 2 - 14 * L.modulus ^ 2 + 13 := by linarith
    have hlo₁ : 7 / 10 * L.modulus - 1 ≤ γ₁ :=
      sub_one_le_of_affine (q := L.modulus ^ 2 *
          (3 * (L.modulus ^ 2) ^ 2 - 14 * L.modulus ^ 2 + 13))
        hd hρ1 hP (mul_pos (pow_pos hd 2) hg') hdle hc1 hce1 (by linear_combination hγ₁)
    have hlo₂ : 66 / 100 * L.modulus - 1 ≤ γ₂ :=
      sub_one_le_of_affine (q := (2 * L.modulus ^ 2 - 3) *
          (3 * (L.modulus ^ 2) ^ 2 - 14 * L.modulus ^ 2 + 13))
        hd hρ1 hR (mul_pos (by linarith) hg') hdle hc2 hce2 (by linear_combination hγ₂)
    refine square_lt_of_lower_bounds hd2 hv hρ1 (bl := 66 / 100) (cl := 7 / 10)
      (by norm_num) (by norm_num) (le_of_mul_le_mul_left (by linarith) hd)
      (le_of_mul_le_mul_left (by linarith) hd) ?_
    linarith
  rcases hs with hs | hs
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail hs
    obtain ⟨he, A, P, β₁, β₂, hA, hP, h2, h1, hb, hb'⟩ := wt_weedElevenSix hG hG'
      (wt_depthMatching_left hst) (wt_depthMatching_right hst)
      (fun _ hn => wt_depthMatching_across hst hn) (by omega) hc hc' hkv
    refine false_of_square_lt (hG.wt_pos A) (hG'.wt_pos P) ?_ (hlt he h2 h1 hb hb')
    refine sq_le_of_truncation hst (by omega) hc hc' hkv
      (by simp [length_chainState, weedElevenSixTail]) ?_ ?_ 1 1 hA hP ?_
    · exact congrArg LevelUnits.leftRows
        (levelAt_chainState_append r (i := 0) (by simp [weedElevenSixTail]))
    · exact congrArg LevelUnits.rightRows
        (levelAt_chainState_append r (i := 0) (by simp [weedElevenSixTail]))
    · rw [branchTwistedColumns, if_neg (by rw [Nat.even_add_one, Nat.even_iff] at he; omega),
        show r + 2 = r + 1 + 1 from rfl, levelAt_chainState_append r (i := 1)
          (by simp [weedElevenSixTail]),
        show r + 1 = r + 0 + 1 from rfl,
        levelAt_chainState_append r (i := 0) (by simp [weedElevenSixTail])]
      rfl
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail_exchange hs
    obtain ⟨he, A, P, β₁, β₂, hA, hP, h2, h1, hb, hb'⟩ := wt_weedElevenSix hG' hG
      (wt_depthMatching_right hst) (wt_depthMatching_left hst) (fun n hn v => by
        have := wt_depthMatching_across hst hn (((depthMatching L hst).across n hn).symm v)
        rw [Equiv.apply_symm_apply] at this
        exact this.symm) (by omega) hc' hc hkv
    have hk := hkv.exchange
    refine false_of_square_lt (v := cheb L.modulus (m + r)) (s := cheb L.modulus (m + r + 1))
      (u := cheb L.modulus (m + r - 1)) (hG.wt_pos P) (hG'.wt_pos A) ?_
      (by linarith [hlt he h2 h1 hb hb'])
    refine sq_le_of_truncation hst (by omega) hc hc' hk
      (by simp [length_chainState, weedElevenSixTail]) ?_ ?_ 1 1 hP hA ?_
    all_goals simp only [List.map_append, map_exchange_chainState]
    · exact congrArg LevelUnits.leftRows
        (levelAt_chainState_append r (i := 0) (by simp [weedElevenSixTail]))
    · exact congrArg LevelUnits.rightRows
        (levelAt_chainState_append r (i := 0) (by simp [weedElevenSixTail]))
    · rw [branchTwistedColumns, if_neg (by rw [Nat.even_add_one, Nat.even_iff] at he; omega),
        show r + 2 = r + 1 + 1 from rfl, levelAt_chainState_append r (i := 1)
          (by simp [weedElevenSixTail]),
        show r + 1 = r + 0 + 1 from rfl,
        levelAt_chainState_append r (i := 0) (by simp [weedElevenSixTail])]
      rfl

end FarTopology.Subf

import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.BranchPairs
import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.SquareBounds
import Canon.Lemmas.SmallIndexSubfactors.Completeness.WeedPrefix
import Canon.Lemmas.SmallIndexSubfactors.Duality.Matching
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.LevelEquations
import Mathlib.Tactic.LinearCombination

/-!
# The weed W11.5 between index five and `21 / 4`

A state contains the fifth weed of annular multiplicities `*11` in the list of Afzaly, Morrison
and Penneys if past `r ≥ 2` chain edges it has that weed's four depths in either orientation. Such
a truncation leaves one weight free; positivity of the last depth bounds it, and with it the two
bivalent branches, which have no common neighbour, and the square at the branch point fails.

## Main definitions

* `FarTopology.Subf.weedElevenFiveDead`: the test.

## Main results

* `FarTopology.Subf.wt_weedElevenFive`: the weight of the bivalent branches.
* `FarTopology.Subf.false_of_weedElevenFiveDead`: soundness of the test.
-/

namespace FarTopology.Subf

open GapArithmetic LambdaLattice Subfactor.Gap SmallIndexSubfactors
  SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

/-- The four depths of the weed W11.5. -/
def weedElevenFiveTail : List LevelUnits :=
  [.even [Sum.inl [1], Sum.inl [1]] [Sum.inl [1], Sum.inl [1]],
    .odd [([1, 0], [1, 0]), ([0, 1], [1, 0]), ([0, 1], [0, 1])],
    .even [Sum.inl [1, 0, 0], Sum.inr ([1, 0, 0], [0, 1, 0]), Sum.inl [0, 0, 1]]
      [Sum.inl [1, 0, 0], Sum.inr ([0, 1, 0], [0, 0, 1]), Sum.inl [0, 0, 1]],
    .odd [([1, 0, 0, 0], [1, 0, 0, 0]), ([0, 0, 1, 0], [1, 0, 0, 0]),
      ([0, 1, 0, 0], [0, 0, 1, 0]), ([0, 0, 0, 1], [0, 1, 0, 0])]]

/-- The test on a state with `r` chain edges. -/
def weedElevenFiveDead (r : ℕ) (s : List LevelUnits) : Bool :=
  Nat.ble 2 r &&
    (hasTail r weedElevenFiveTail s ||
      hasTail r (weedElevenFiveTail.map LevelUnits.exchange) s)

/-- The bivalent branches of a truncation with the depths of W11.5, the first of the first graph
and the second of the second, and the two inequalities of positivity on them. -/
theorem wt_weedElevenFive {V V' : Type*} {G : WGraph V} {G' : WGraph V'} {d : ℝ}
    (hG : G.IsGraded d) (hG' : G'.IsGraded d) {D : DepthMatching G G'}
    (hleft : ∀ n (v : {v // G.depth v = n}), G.wt (D.left n v).1 = G.wt v.1)
    (hacr : ∀ n (hn : Odd n) (v : {v // G.depth v = n}), G'.wt (D.across n hn v).1 = G.wt v.1)
    (h3 : 3 < d ^ 2) {m r : ℕ} (hr : 1 ≤ r) {c : ℕ → V} {c' : ℕ → V'}
    (hc : G.IsChainOf (m + r + 1) c) (hc' : G'.IsChainOf (m + r + 1) c') {kv : ℕ → List V}
    {kv' : ℕ → List V'}
    (h : IsTruncationFrom D m kv kv' (chainState r ++ weedElevenFiveTail)) :
    Even (r + 1) ∧ ∃ A P β γ, (kv (r + 1))[0]? = some A ∧ (kv' (r + 1))[1]? = some P ∧
      (2 * d ^ 2 - 3) * γ + d ^ 2 * β =
        (d ^ 2 - 1) * (d * cheb d (m + r + 1) - 2 * cheb d (m + r)) ∧
      d * G.wt A = cheb d (m + r) + β ∧ d * G'.wt P = cheb d (m + r) + γ ∧ γ ≤ β ∧
      d * cheb d (m + r + 1) - cheb d (m + r) ≤ (d ^ 2 - 1) * γ + β := by
  have heven : Even (m + (r + 1)) := by
    have := h.describes r (by simp [length_chainState, weedElevenFiveTail])
    rw [List.getElem_append_right (by simp [length_chainState])] at this
    simp only [length_chainState, Nat.sub_self, weedElevenFiveTail, List.getElem_cons_zero] at this
    exact this.1
  have he : Even (r + 1) := h.even_add_iff.1 heven
  obtain ⟨g₀, g₀', p₀, p₀'⟩ := h.rows_tail (i := 0) (by simp [weedElevenFiveTail])
  obtain ⟨g₁, g₁', p₁, p₁'⟩ := h.rows_tail (i := 1) (by simp [weedElevenFiveTail])
  obtain ⟨g₂, g₂', p₂, p₂'⟩ := h.rows_tail (i := 2) (by simp [weedElevenFiveTail])
  obtain ⟨g₃, g₃', p₃, p₃'⟩ := h.rows_tail (i := 3) (by simp [weedElevenFiveTail])
  obtain ⟨q₂, -⟩ := h.twinList_tail (i := 2) (by simp [weedElevenFiveTail]) (he.add even_two)
  have m₁ := h.matched_tail (i := 1) (by simp [weedElevenFiveTail]) he.add_one
  have m₃ := h.matched_tail (i := 3) (by simp [weedElevenFiveTail]) (he.add_odd (by decide : Odd 3))
  simp only [Nat.add_zero, show r + 1 + 1 = r + 2 from rfl, show r + 2 + 1 = r + 3 from rfl,
    show r + 3 + 1 = r + 4 from rfl, weedElevenFiveTail, List.getElem_cons_zero,
    List.getElem_cons_succ, LevelUnits.leftRows, LevelUnits.rightRows, LevelUnits.leftUnits,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    unitRows, List.cons_append, List.nil_append, List.append_nil]
    at g₀ g₀' g₁ g₁' g₂ g₂' g₃ g₃' p₀ p₀' p₁ p₁' p₂ p₂' p₃ p₃' q₂ m₁ m₃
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
  have hb := levelList_eq_chain hc (Nat.lt_succ_self _)
    (h.isLevelList_left r (by simp [length_chainState]))
  have hb' := levelList_eq_chain hc' (Nat.lt_succ_self _)
    (h.isLevelList_right r (by simp [length_chainState]))
  rw [hA] at g₀ p₀ p₁
  rw [hP] at g₀' p₀' p₁'
  rw [hB] at g₁ p₁ p₂ m₁
  rw [hR] at g₁' p₁' p₂' m₁
  rw [hC] at g₂ p₂ p₃ q₂
  rw [hS] at g₂' p₂' p₃'
  rw [hE] at g₃ p₃ m₃
  rw [hF] at g₃' p₃' m₃
  rw [hb] at p₀
  rw [hb'] at p₀'
  simp only [List.map_cons, List.map_nil, twinList, List.cons.injEq, and_true] at q₂
  simp only [List.map_cons, List.map_nil, levelRow, List.cons.injEq, and_true]
    at p₀ p₁ p₂ p₃ p₀' p₁' p₂' p₃'
  refine ⟨he, A₀, P₁, G.wt B₀, G.wt B₂, by rw [hA]; rfl, by rw [hP]; rfl, ?_⟩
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
  have eR₁ := sum_map_add_sum_map_eq hG' g₀' (above := [S₀, S₁, S₂, S₃])
    (by rwa [show m + (r + 1) + 2 = m + (r + 3) by omega]) (w := R₁) ((g₁'.2 R₁).1 (by simp))
  have eC₀ := sum_map_add_sum_map_eq hG g₁ (above := [E₀, E₁, E₂, E₃])
    (by rwa [show m + (r + 2) + 2 = m + (r + 4) by omega]) (w := C₀) ((g₂.2 C₀).1 (by simp))
  have eC₃ := sum_map_add_sum_map_eq hG g₁ (above := [E₀, E₁, E₂, E₃])
    (by rwa [show m + (r + 2) + 2 = m + (r + 4) by omega]) (w := C₃) ((g₂.2 C₃).1 (by simp))
  have eS₁ := sum_map_add_sum_map_eq hG' g₁' (above := [F₀, F₁, F₂, F₃])
    (by rwa [show m + (r + 2) + 2 = m + (r + 4) by omega]) (w := S₁) ((g₂'.2 S₁).1 (by simp))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, p₀, p₁, p₂, p₃, p₀', p₁',
    p₂', p₃', Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, zero_add, add_zero]
    at eA₀ eA₁ eP₀ eP₁ eB₀ eB₁ eB₂ eR₁ eC₀ eC₃ eS₁
  have hC₁₂ : G.wt C₂ = G.wt C₁ := by
    rw [← q₂.2.1]
    exact hleft _ ⟨C₁, rfl⟩
  have hR₀ : G'.wt R₀ = G.wt B₀ := (m₁ (B₀, R₀) (by simp)).wt_eq hacr
  have hR₁ : G'.wt R₁ = G.wt B₁ := (m₁ (B₁, R₁) (by simp)).wt_eq hacr
  have hR₂ : G'.wt R₂ = G.wt B₂ := (m₁ (B₂, R₂) (by simp)).wt_eq hacr
  have hF₃ : G'.wt F₃ = G.wt E₃ := (m₃ (E₃, F₃) (by simp)).wt_eq hacr
  rw [hG.wt_chain_eq_cheb hc _ (Nat.lt_succ_self _)] at eA₀ eA₁
  rw [hG'.wt_chain_eq_cheb hc' _ (Nat.lt_succ_self _)] at eP₀ eP₁
  rw [hR₀, hR₁] at eP₀
  rw [hR₂] at eP₁
  rw [hR₁] at eR₁
  rw [hR₁, hF₃] at eS₁
  rw [hC₁₂] at eB₁
  have hA01 : A₀ ≠ A₁ := by simpa using g₀.1
  have hsum := wt_add_wt_eq_cheb hG (n := m + r + 1) (by omega) hc hA01
    (fun w => by rw [show m + r + 1 = m + (r + 1) by omega]; simp [← g₀.2])
    (by rw [Nat.add_sub_cancel]; exact p₀.1) (by rw [Nat.add_sub_cancel]; exact p₀.2)
  have hD : G.wt B₀ + G.wt B₁ + G.wt B₂ = d * cheb d (m + r + 1) - 2 * cheb d (m + r) := by
    linear_combination eA₀ + eA₁ + d * hsum
  have h1 : (d ^ 2 - 2) * G.wt B₂ - (d ^ 2 - 1) * G.wt B₁ + G.wt B₀ = 0 := by
    linear_combination eS₁ - eC₃ + d * eR₁ - d * eB₂ + eP₀ - eA₁
  -- the weights above the last two depths are positive
  have hE₀ : G.wt E₀ = (d ^ 2 - 3) * (G.wt B₀ - G.wt B₂) := by
    linear_combination eC₀ + d * eB₀ - d * eB₁ + eA₀ - eA₁ + h1
  have hE₃ : G.wt E₃ = (d ^ 2 - 1) * G.wt B₂ + G.wt B₀ -
      (d * cheb d (m + r + 1) - cheb d (m + r)) := by
    linear_combination eC₃ + d * eB₂ + eA₁ - hD
  refine ⟨by linear_combination h1 + (d ^ 2 - 1) * hD, by linear_combination -eA₀,
    by linear_combination -eP₁, ?_, by linarith [hG.wt_pos E₃]⟩
  have := hE₀ ▸ hG.wt_pos E₀
  nlinarith

/-- The polynomial bound behind the lower bound on the second branch of W11.5. -/
theorem weedElevenFive_polynomial_bound {x : ℝ} (h5 : 5 ≤ x) (h21 : x ≤ 21 / 4) :
    0 ≤ 638 / 1000 * (x ^ 2 - 3 * x + 3) - 8 / 5 ∧
      (638 / 1000 * (x ^ 2 - 3 * x + 3) - 8 / 5) * ((x + 507 / 100) * 10 / 45) ≤
        x ^ 2 - 2 * x + 1 := by
  obtain ⟨y, rfl, hy0, hy1⟩ : ∃ y, x = 5 + y ∧ 0 ≤ y ∧ y ≤ 1 / 4 :=
    ⟨x - 5, by ring, by linarith, by linarith⟩
  have hy2 : y ^ 2 ≤ 1 / 4 * y := by nlinarith
  have hy3 : y ^ 3 ≤ 1 / 4 * y ^ 2 := by nlinarith
  constructor <;> nlinarith

/-- The bound at the square of W11.5 with the lower bounds on the two branches. -/
theorem weedElevenFive_square_bound {d ρ : ℝ} (hd : d ≤ 2292 / 1000) (hρ1 : 8 / 5 ≤ ρ)
    (hρd : 8 / 5 + 7 / 5 * (d - 2236 / 1000) ≤ ρ) :
    0 < (ρ + 436 / 1000) / 3 * (638 / 1000) * (67 / 10 * (2 * ρ - d) - 2) +
      67 / 10 * ((ρ + 436 / 1000) / 3 + 638 / 1000 - ρ) := by
  rcases le_total ρ (1678 / 1000) with h | h
  · nlinarith [mul_le_mul_of_nonneg_left hρd (show (0 : ℝ) ≤ ρ + 436 / 1000 by linarith),
      mul_nonneg (sub_nonneg.2 hρ1) (sub_nonneg.2 h)]
  · nlinarith [mul_le_mul_of_nonneg_left hd (show (0 : ℝ) ≤ ρ + 436 / 1000 by linarith),
      mul_nonneg (sub_nonneg.2 hρ1) (sub_nonneg.2 h)]

/-- **Soundness of the test.** -/
theorem false_of_weedElevenFiveDead {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄} (hst : L.IsStandard) (h5 : 5 < L.modulus ^ 2)
    (h21 : L.modulus ^ 2 ≤ 21 / 4) {m r : ℕ} {c : ℕ → L.PrincipalVertex}
    {c' : ℕ → L.dual.PrincipalVertex} (hc : L.wgraph.IsChainOf (m + r + 1) c)
    (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c') {lv : ℕ → List L.PrincipalVertex}
    {lv' : ℕ → List L.dual.PrincipalVertex} {s : List LevelUnits}
    (h : IsTruncationFrom (depthMatching L hst) m lv lv' s)
    (hdead : weedElevenFiveDead r s = true) : False := by
  simp only [weedElevenFiveDead, Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true] at hdead
  obtain ⟨hr, hs⟩ := hdead
  have hG := L.isGraded_wgraph hst
  have hG' : L.dual.wgraph.IsGraded L.modulus :=
    L.dual_modulus ▸ L.dual.isGraded_wgraph (L.dual_isStandard hst)
  have hd := L.modulus_pos
  obtain ⟨hd1, hd2⟩ := modulus_bounds hd h5 h21
  have hlt : ∀ {b b' β γ : ℝ}, Even (r + 1) →
      (2 * L.modulus ^ 2 - 3) * γ + L.modulus ^ 2 * β = (L.modulus ^ 2 - 1) *
        (L.modulus * cheb L.modulus (m + r + 1) - 2 * cheb L.modulus (m + r)) →
      L.modulus * b = cheb L.modulus (m + r) + β →
      L.modulus * b' = cheb L.modulus (m + r) + γ → γ ≤ β →
      L.modulus * cheb L.modulus (m + r + 1) - cheb L.modulus (m + r) ≤
        (L.modulus ^ 2 - 1) * γ + β →
      2 * (b * b') < b * b' * (cheb L.modulus (m + r + 1) - cheb L.modulus (m + r - 1)) -
        cheb L.modulus (m + r) ^ 2 * (cheb L.modulus (m + r + 1) - b - b') := by
    intro b b' β γ he hrel hb hb' hle hup
    obtain ⟨k, hk⟩ : ∃ k, m + r = k + 3 := ⟨m + r - 3, by
      obtain ⟨t, ht⟩ := he
      omega⟩
    obtain ⟨ρ, hρ, hρ1, hρ2, hv⟩ := exists_chain_ratio hd h5 h21 k
    have hu : cheb L.modulus (k + 2) =
        L.modulus * cheb L.modulus (k + 3) - cheb L.modulus (k + 4) := by
      rw [cheb_add_two _ (k + 2)]
      ring
    rw [hk, show k + 3 + 1 = k + 4 from rfl, show k + 3 - 1 = k + 2 from rfl]
    rw [hk] at hrel hb hb' hup
    rw [show k + 3 + 1 = k + 4 from rfl, hρ] at hrel hup
    rw [hu, hρ]
    have hvp : 0 < cheb L.modulus (k + 3) := by linarith
    -- the quotient along the chain grows with the modulus
    have hquad : 0 ≤ ρ ^ 2 - L.modulus * ρ + 1 := by
      have := cheb_cassini L.modulus (k + 3)
      rw [show k + 3 + 1 = k + 4 from rfl, hρ] at this
      nlinarith [mul_pos hvp hvp]
    have hρd : 8 / 5 + 7 / 5 * (L.modulus - 2236 / 1000) ≤ ρ := by
      by_contra! hlt
      nlinarith [mul_nonneg (sub_nonneg.2 hρ1) (sub_nonneg.2 hlt.le),
        mul_nonneg (sub_nonneg.2 hd1) (sub_nonneg.2 hd2)]
    obtain ⟨α, rfl⟩ : ∃ α, b = α * cheb L.modulus (k + 3) :=
      ⟨b / cheb L.modulus (k + 3), (div_mul_cancel₀ _ hvp.ne').symm⟩
    obtain ⟨α', rfl⟩ : ∃ α, b' = α * cheb L.modulus (k + 3) :=
      ⟨b' / cheb L.modulus (k + 3), (div_mul_cancel₀ _ hvp.ne').symm⟩
    obtain ⟨y, rfl⟩ : ∃ y, β = y * cheb L.modulus (k + 3) :=
      ⟨β / cheb L.modulus (k + 3), (div_mul_cancel₀ _ hvp.ne').symm⟩
    obtain ⟨z, rfl⟩ : ∃ z, γ = z * cheb L.modulus (k + 3) :=
      ⟨γ / cheb L.modulus (k + 3), (div_mul_cancel₀ _ hvp.ne').symm⟩
    have hα : L.modulus * α = 1 + y := mul_right_cancel₀ hvp.ne' (by linear_combination hb)
    have hα' : L.modulus * α' = 1 + z := mul_right_cancel₀ hvp.ne' (by linear_combination hb')
    have h2X : 0 < 2 * L.modulus ^ 2 - 3 := by linarith
    have hyz : (2 * L.modulus ^ 2 - 3) * z + L.modulus ^ 2 * y =
        (L.modulus ^ 2 - 1) * (L.modulus * ρ - 2) :=
      mul_right_cancel₀ hvp.ne' (by linear_combination hrel)
    have hup' : L.modulus * ρ - 1 ≤ (L.modulus ^ 2 - 1) * z + y :=
      le_of_mul_le_mul_right (by linear_combination hup) hvp
    have hle' : z ≤ y := le_of_mul_le_mul_right hle hvp
    have hβ : L.modulus * ρ - 2 ≤ 3 * y :=
      le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left hle' h2X.le])
        (show (0 : ℝ) < L.modulus ^ 2 - 1 by linarith)
    have hγ : L.modulus * ρ - 2 + L.modulus ^ 2 ≤
        (L.modulus ^ 4 - 3 * L.modulus ^ 2 + 3) * z := by
      linarith [mul_le_mul_of_nonneg_left hup' (pow_pos hd 2).le]
    have hlo : (ρ + 436 / 1000) / 3 ≤ α := le_of_mul_le_mul_left (by linarith) hd
    obtain ⟨hq, hpoly⟩ := weedElevenFive_polynomial_bound h5.le h21
    have hdle : L.modulus ≤ (L.modulus ^ 2 + 507 / 100) * 10 / 45 := by
      linarith [sq_nonneg (L.modulus - 9 / 4)]
    have hqα : (L.modulus ^ 4 - 3 * L.modulus ^ 2 + 3) * (L.modulus * α') =
        (L.modulus ^ 4 - 3 * L.modulus ^ 2 + 3) * (1 + z) := by rw [hα']
    have hlo' : 638 / 1000 ≤ α' :=
      le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left hρ1 hd.le,
        mul_le_mul_of_nonneg_left hdle hq])
        (mul_pos (show (0 : ℝ) < (L.modulus ^ 2) ^ 2 - 3 * L.modulus ^ 2 + 3 by linarith) hd)
    exact square_lt_of_lower_bounds hd2 hv hρ1 (by positivity) (by norm_num) hlo hlo'
      (weedElevenFive_square_bound hd2 hρ1 hρd)
  rcases hs with hs | hs
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail hs
    obtain ⟨he, A, P, β, γ, hA, hP, hrel, hb, hb', hle, hup⟩ :=
      wt_weedElevenFive hG hG' (wt_depthMatching_left hst)
      (fun _ hn => wt_depthMatching_across hst hn) (by linarith)
      (by omega) hc hc' hkv
    refine false_of_square_lt (hG.wt_pos A) (hG'.wt_pos P) ?_ (hlt he hrel hb hb' hle hup)
    refine sq_le_of_truncation hst (by omega) hc hc' hkv
      (by simp [length_chainState, weedElevenFiveTail]) ?_ ?_ 0 1 hA hP ?_
    · exact congrArg LevelUnits.leftRows
        (levelAt_chainState_append r (i := 0) (by simp [weedElevenFiveTail]))
    · exact congrArg LevelUnits.rightRows
        (levelAt_chainState_append r (i := 0) (by simp [weedElevenFiveTail]))
    · rw [branchTwistedColumns, if_neg (by rw [Nat.even_add_one, Nat.even_iff] at he; omega),
        show r + 2 = r + 1 + 1 from rfl, levelAt_chainState_append r (i := 1)
          (by simp [weedElevenFiveTail]),
        show r + 1 = r + 0 + 1 from rfl,
        levelAt_chainState_append r (i := 0) (by simp [weedElevenFiveTail])]
      rfl
  · obtain ⟨kv, kv', hkv⟩ := h.exists_of_hasTail_exchange hs
    obtain ⟨he, A, P, β, γ, hA, hP, hrel, hb, hb', hle, hup⟩ :=
      wt_weedElevenFive hG' hG (wt_depthMatching_right hst)
      (fun n hn v => by
        have := wt_depthMatching_across hst hn (((depthMatching L hst).across n hn).symm v)
        rw [Equiv.apply_symm_apply] at this
        exact this.symm) (by linarith) (by omega) hc' hc hkv
    have hk := hkv.exchange
    refine false_of_square_lt (v := cheb L.modulus (m + r)) (s := cheb L.modulus (m + r + 1))
      (u := cheb L.modulus (m + r - 1)) (hG.wt_pos P) (hG'.wt_pos A) ?_
      (by linarith [hlt he hrel hb hb' hle hup])
    refine sq_le_of_truncation hst (by omega) hc hc' hk
      (by simp [length_chainState, weedElevenFiveTail]) ?_ ?_ 1 0 hP hA ?_
    all_goals simp only [List.map_append, map_exchange_chainState]
    · exact congrArg LevelUnits.leftRows
        (levelAt_chainState_append r (i := 0) (by simp [weedElevenFiveTail]))
    · exact congrArg LevelUnits.rightRows
        (levelAt_chainState_append r (i := 0) (by simp [weedElevenFiveTail]))
    · rw [branchTwistedColumns, if_neg (by rw [Nat.even_add_one, Nat.even_iff] at he; omega),
        show r + 2 = r + 1 + 1 from rfl, levelAt_chainState_append r (i := 1)
          (by simp [weedElevenFiveTail]),
        show r + 1 = r + 0 + 1 from rfl,
        levelAt_chainState_append r (i := 0) (by simp [weedElevenFiveTail])]
      rfl

end FarTopology.Subf

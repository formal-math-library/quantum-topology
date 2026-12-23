/-
Operators with walls that are given on open sets.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.WallOperator

/-!
# Operators with walls on open sets

An operator may have walls on two open sets, with the same coefficients. We show that it has walls
on their union. If we change the wall at some places only, then barriers remain barriers if the
integrals over these places are the same.

## Main results

* `SeibergWitten.DiscSurface.IsWallOperator.congr`: operators with the same coefficients.
* `SeibergWitten.DiscSurface.IsWallOperator.union_of_isOpen`: **operators on two open sets**.
* `SeibergWitten.DiscSurface.isWallOperator_of_layer`: **operators in the layers**.
* `SeibergWitten.DiscSurface.IsBarrier.congr`: **barriers** of walls that change on the right.
-/

open Complex MeasureTheory Set
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.DiscSurface

variable {K K' κ ℓ r τ : ℝ} {p q : ℂ} {V V' : Set ℂ} {B B' : Set ℝ} {m m' c c' : ℂ → ℝ}
  {A A' C D D' E : ℂ → ℂ →L[ℝ] ℂ}

/-- Operators with the same coefficients, on a smaller open set and with weaker bounds. Off this set
the layers may be others. -/
theorem IsWallOperator.congr (h : IsWallOperator K κ ℓ r τ p q V B m c A A' C) (hV : V' ⊆ V)
    (hV' : IsOpen V') (hK : K ≤ K') (hκ : 0 ≤ κ) (hr : 0 < r) (hB : MeasurableSet B')
    (hBr : volume B' ≤ ENNReal.ofReal (K' * r)) (hBB : ∀ z ∈ V', z.re ∈ B' ↔ z.re ∈ B)
    (h1 : ∀ z ∈ V', m' z = m z ∧ c' z = c z ∧ D z = A z ∧ D' z = A' z ∧ E z = C z) :
    IsWallOperator K' κ ℓ r τ p q V' B' m' c' D D' E := by
  obtain ⟨M, N, S, hM, hN, hS, hw, h2⟩ := h.exists_factors
  have hm (z) (hz : z ∈ V') : fderiv ℝ m' z = fderiv ℝ m z := Filter.EventuallyEq.fderiv_eq
    (Filter.eventually_of_mem (hV'.mem_nhds hz) fun z hz => (h1 z hz).1)
  have hc (z) (hz : z ∈ V') : fderiv ℝ c' z = fderiv ℝ c z := Filter.EventuallyEq.fderiv_eq
    (Filter.eventually_of_mem (hV'.mem_nhds hz) fun z hz => (h1 z hz).2.1)
  have hKr : K / r ≤ K' / r := div_le_div_of_nonneg_right hK hr.le
  refine ⟨h.abs_sign, M, N, S, hM.mono hV, hN.mono hV, hS.mono hV, ⟨hw.norm_left, hw.norm_right, hB,
    hBr, (hw.contDiffOn_mass.mono hV).congr fun z hz => (h1 z hz).1,
    (hw.contDiffOn_shear.mono hV).congr fun z hz => (h1 z hz).2.1, hw.continuousOn.mono hV,
    fun z hz hzr => ?_, fun z hz hzr => ?_, fun z hz hzr hzr' => ?_, fun z hz hzr a => ?_,
    fun z hz hzr a => ?_⟩, fun z hz => ?_⟩
  · rw [(h1 z hz).1, (h1 z hz).2.1]
    exact hw.page z (hV hz) hzr
  · rw [hm z hz, hc z hz, (h1 z hz).1, (h1 z hz).2.1]
    obtain ⟨h3, h4, h5, h6⟩ := hw.layer z (hV hz) ((hBB z hz).1 hzr)
    refine ⟨(neg_le_neg hKr).trans h3, h4.trans hKr, h5.trans (by gcongr), h6.trans ?_⟩
    gcongr
  · rw [hm z hz, hc z hz, (h1 z hz).1, (h1 z hz).2.1]
    exact hw.mass z (hV hz) (fun h => hzr ((hBB z hz).2 h)) hzr'
  · rw [(h1 z hz).1, (h1 z hz).2.1]
    exact (hw.left z (hV hz) hzr a).trans (by gcongr)
  · rw [(h1 z hz).1, (h1 z hz).2.1]
    exact (hw.right z (hV hz) hzr a).trans (by gcongr)
  · obtain ⟨-, -, hD, hD', hE⟩ := h1 z hz
    rw [hD, hD', hE]
    obtain ⟨h3, h4, h5, h6⟩ := h2 z (hV hz)
    exact ⟨h3, h4, h5.trans hK, h6⟩

/-- **Operators on two open sets.** -/
theorem IsWallOperator.union_of_isOpen (h : IsWallOperator K κ ℓ r τ p q V B m c A A' C)
    (h' : IsWallOperator K κ ℓ r τ p q V' B m c A A' C) (hV : IsOpen V) (hV' : IsOpen V') :
    IsWallOperator K κ ℓ r τ p q (V ∪ V') B m c A A' C := by
  let M (z : ℂ) : ℂ := A z 1 / I
  let N (z : ℂ) : ℂ := A' z 1 / M z
  let S (z : ℂ) : ℂ →L[ℝ] ℂ := (M z)⁻¹ • C z
  -- the factors are determined by the coefficients
  have h1 {V : Set ℂ} (h : IsWallOperator K κ ℓ r τ p q V B m c A A' C) (hV : IsOpen V) :
      ContDiffOn ℝ ∞ M V ∧ ContDiffOn ℝ ∞ N V ∧ ContDiffOn ℝ ∞ S V ∧
        IsWalled K κ ℓ r p q V B m c S ∧ ∀ z ∈ V,
          ‖M z - 1‖ ≤ 1 / 8 ∧ ‖N z - τ‖ ≤ 1 / 8 ∧ ‖fderiv ℝ N z I‖ ≤ K ∧
          (z.re ∈ Icc 0 ℓ → M z = 1 ∧ N z = τ) ∧
          ∀ b, A z b = M z * (I * b) ∧ A' z b = M z * (N z * b) ∧ C z b = M z * S z b := by
    obtain ⟨M', N', S', hM, hN, hS, hw, h2⟩ := h.exists_factors
    have h3 (z) (hz : z ∈ V) : M z = M' z ∧ N z = N' z ∧ S z = S' z := by
      obtain ⟨h3, -, -, -, h4⟩ := h2 z hz
      have h5 : M' z ≠ 0 := fun h0 => by norm_num [h0] at h3
      have h6 : M z = M' z := by
        simp only [M]
        rw [(h4 1).1, mul_one, mul_div_cancel_right₀ _ I_ne_zero]
      refine ⟨h6, ?_, ContinuousLinearMap.ext fun b => ?_⟩
      · simp [N, h6, (h4 1).2.1, h5]
      · simp [S, h6, (h4 b).2.2, h5]
    have h4 (z) (hz : z ∈ V) : fderiv ℝ N z = fderiv ℝ N' z := Filter.EventuallyEq.fderiv_eq
      (Filter.eventually_of_mem (hV.mem_nhds hz) fun z hz => (h3 z hz).2.1)
    refine ⟨hM.congr fun z hz => (h3 z hz).1, hN.congr fun z hz => (h3 z hz).2.1,
      hS.congr fun z hz => (h3 z hz).2.2, { hw with
        continuousOn := hw.continuousOn.congr fun z hz => (h3 z hz).2.2
        page := fun z hz hzr => ?_
        left := fun z hz hzr a => ?_
        right := fun z hz hzr a => ?_ }, fun z hz => ?_⟩
    · rw [(h3 z hz).2.2]
      exact hw.page z hz hzr
    · rw [(h3 z hz).2.2]
      exact hw.left z hz hzr a
    · rw [(h3 z hz).2.2]
      exact hw.right z hz hzr a
    · rw [h4 z hz, (h3 z hz).1, (h3 z hz).2.1, (h3 z hz).2.2]
      exact h2 z hz
  obtain ⟨hM, hN, hS, hw, h2⟩ := h1 h hV
  obtain ⟨hM', hN', hS', hw', h2'⟩ := h1 h' hV'
  exact ⟨h.abs_sign, M, N, S, hM.union_of_isOpen hM' hV hV', hN.union_of_isOpen hN' hV hV',
    hS.union_of_isOpen hS' hV hV', ⟨hw.norm_left, hw.norm_right, hw.measurableSet, hw.volume_le,
      hw.contDiffOn_mass.union_of_isOpen hw'.contDiffOn_mass hV hV',
      hw.contDiffOn_shear.union_of_isOpen hw'.contDiffOn_shear hV hV',
      hw.continuousOn.union_of_isOpen hw'.continuousOn hV hV', fun z hz => hz.elim (hw.page z)
        (hw'.page z), fun z hz => hz.elim (hw.layer z) (hw'.layer z),
      fun z hz => hz.elim (hw.mass z) (hw'.mass z), fun z hz => hz.elim (hw.left z) (hw'.left z),
      fun z hz => hz.elim (hw.right z) (hw'.right z)⟩, fun z hz => hz.elim (h2 z) (h2' z)⟩

/-- **Operators in the layers** of a wall. -/
theorem isWallOperator_of_layer {M N : ℂ → ℂ} {S : ℂ → ℂ →L[ℝ] ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hτ : |τ| = 1) (hκ : 0 ≤ κ) (hB : MeasurableSet B)
    (hBr : volume B ≤ ENNReal.ofReal (K * r)) (hM : ContDiffOn ℝ ∞ M V) (hN : ContDiffOn ℝ ∞ N V)
    (hS : ContDiffOn ℝ ∞ S V) (hm : ContDiffOn ℝ ∞ m V)
    (hV : ∀ z ∈ V, z.re ∈ B ∧ z.re ∉ Icc 0 ℓ ∧ |m z| ≤ K / r ∧ |fderiv ℝ m z I| ≤ κ * (K / r) ∧
      ‖M z - 1‖ ≤ 1 / 8 ∧ ‖N z - τ‖ ≤ 1 / 8 ∧ ‖fderiv ℝ N z I‖ ≤ K ∧
      (z.re < 0 → ∀ a, ‖S z a + m z * I * p * conj a‖ ≤ K * ‖a‖) ∧
      (ℓ < z.re → ∀ a, ‖S z a - m z * I * q * conj a‖ ≤ K * ‖a‖)) :
    IsWallOperator K κ ℓ r τ p q V B m (fun _ => 0) (fun z => .mul ℝ ℂ (M z * I))
      (fun z => .mul ℝ ℂ (M z * N z)) fun z => M z • S z := by
  refine ⟨hτ, M, N, S, hM, hN, hS, ⟨hp, hq, hB, hBr, hm, contDiffOn_const, hS.continuousOn,
    fun z hz h => absurd h (hV z hz).2.1, fun z hz _ => ?_, fun z hz h => absurd (hV z hz).1 h,
    fun z hz h a => ?_, fun z hz h a => ?_⟩, fun z hz => ?_⟩
  all_goals obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hV z hz
  · have h10 : 0 ≤ K / r := (abs_nonneg _).trans h3
    refine ⟨(abs_le.1 h3).1, by rwa [abs_zero], h4.trans (by gcongr; simp), ?_⟩
    rw [fderiv_fun_const, mul_div_assoc]
    simpa using mul_nonneg hκ h10
  · simpa [sub_neg_eq_add] using h8 h a
  · simpa using h9 h a
  · exact ⟨h5, h6, h7, fun h => absurd h h2, fun b => ⟨mul_assoc _ _ _, mul_assoc _ _ _, rfl⟩⟩

/-- **Barriers** of a wall that changes between `s` and `t` only, if the integrals over this part
remain the same. -/
theorem IsBarrier.congr {a x₀ x₁ s t : ℝ} (h : IsBarrier a r V B m x₀ x₁) (hs : x₀ ≤ s)
    (hst : s ≤ t) (ht : t ≤ 0) (hB : Disjoint B' (Iio x₀)) (hm : Continuous m)
    (hm' : Continuous m') (h1 : ∀ z : ℂ, z.re ≤ 0 → z.re ∉ Ioo s t → m' z = m z)
    (h2 : ∀ z ∈ V, ∫ x in s..t, m' (x + z.im * I) = ∫ x in s..t, m (x + z.im * I)) :
    IsBarrier a r V B' m' x₀ x₁ := by
  have h3 (y : ℝ) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) (hd : Disjoint (Icc a b) (Ioo s t)) :
      ∫ x in a..b, m' (x + y * I) = ∫ x in a..b, m (x + y * I) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    refine h1 _ ?_ ?_
    · simpa using hx.2.trans hb
    · simpa using disjoint_left.1 hd hx
  have h4 {m : ℂ → ℝ} (hm : Continuous m) (y a b : ℝ) :
      IntervalIntegrable (fun x : ℝ => m (x + y * I)) volume a b :=
    (by fun_prop : Continuous fun x : ℝ => m (x + y * I)).intervalIntegrable a b
  refine ⟨h.le, h.nonpos, hB, fun z hz => ?_, fun z hz => ?_⟩
  · rw [h3 z.im h.le h.nonpos (disjoint_left.2 fun x hx hx' => by linarith [hx.2, hx'.1])]
    exact h.le_integral z hz
  · have h5 {m : ℂ → ℝ} (hm : Continuous m) := intervalIntegral.integral_add_adjacent_intervals
      ((h4 hm z.im x₁ s).trans (h4 hm z.im s t)) (h4 hm z.im t 0)
    have h6 {m : ℂ → ℝ} (hm : Continuous m) := intervalIntegral.integral_add_adjacent_intervals
      (h4 hm z.im x₁ s) (h4 hm z.im s t)
    refine (h.log_le_integral z hz).trans_eq ?_
    rw [← h5 hm, ← h5 hm', ← h6 hm, ← h6 hm', h2 z hz, h3 z.im (h.le.trans hs) (hst.trans ht)
      (disjoint_left.2 fun x hx hx' => by linarith [hx.2, hx'.1]), h3 z.im ht le_rfl
        (disjoint_left.2 fun x hx hx' => by linarith [hx.1, hx'.2])]

end SeibergWitten.DiscSurface

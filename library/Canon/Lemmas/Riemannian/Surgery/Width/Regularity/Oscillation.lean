/-
The inequality of small oscillation for weak solutions of quasilinear systems in the plane.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.Regularity.Coefficients
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Small oscillation

A weak solution `(u, P)` whose values lie within `δ` of one point, `C δ` small against `c`, has
`∫ (1 + |P|) ^ (2 + m) |w|² ≤ 64 C² δ² / c² ∫ (1 + |P|) ^ m |Dw|² + 8 ∫ (1 + |P|) ^ m |w|²`
for every approximable `w`: test with `|w|² (u - x₀)`.  This replaces the embeddings of Sobolev
spaces in the estimate of difference quotients.

## Main results

* `Riemannian.Width.integrable_weight_mul_sq`: the integrals are finite.
* `Riemannian.Width.IsCriticalOn.integral_weight_le`: the inequality.
-/

open Complex MeasureTheory Filter Set Metric
open scoped ContDiff Topology InnerProductSpace

noncomputable section

namespace Riemannian.Width

/-- Young's inequality for the exponents `(2 + m) / m` and `(2 + m) / 2`. -/
theorem rpow_mul_sq_le {a t m : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hm : 0 ≤ m) :
    a ^ m * t ^ 2 ≤ a ^ (2 + m) + t ^ (2 + m) := by
  rcases le_total t a with h | h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [rpow_two_add ha]
    gcongr
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [rpow_two_add (lt_of_lt_of_le ha h)]
    gcongr

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : Set ℂ} {K : Set E} {m c C : ℝ}
  {A : ℂ → E → (ℂ →L[ℝ] E) → (ℂ →L[ℝ] E) →L[ℝ] ℝ}
  {B : ℂ → E → (ℂ →L[ℝ] E) → E →L[ℝ] ℝ}
  {u : ℂ → E} {P : ℂ → ℂ →L[ℝ] E} {Lu : Set ℂ}

/-- The weighted squares of an approximable map and of its derivative are integrable. -/
theorem integrable_weight_mul_sq {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (hu : IsApproximable (2 + m) u P Lu) (hm : 0 ≤ m) {w : ℂ → E'}
    {w' : ℂ → ℂ →L[ℝ] E'} {L : Set ℂ} (hw : IsApproximable (2 + m) w w' L) :
    Integrable (fun z => (1 + ‖P z‖) ^ (2 + m) * ‖w z‖ ^ 2) ∧
      Integrable (fun z => (1 + ‖P z‖) ^ m * ‖w z‖ ^ 2) ∧
      Integrable (fun z => (1 + ‖P z‖) ^ m * ‖w' z‖ ^ 2) := by
  obtain ⟨e, he⟩ := hw.hasCompactSupport.exists_bound_of_continuous hw.continuous
  have hN : AEStronglyMeasurable (fun z => 1 + ‖P z‖) volume := hu.measurable.norm.const_add 1
  have hW := integrable_indicator_weight hu hm hw.isCompact
  have hz : ∀ z, z ∉ L → w z = 0 := fun z => hw.eq_zero
  refine ⟨(hW.const_mul (e ^ 2)).mono' ?_ (.of_forall fun z => ?_),
    (hW.const_mul (e ^ 2)).mono' ?_ (.of_forall fun z => ?_),
    (hW.add hw.integrable).mono' ?_ ?_⟩
  · exact ((Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable hN).mul
      ((hw.continuous.norm.pow 2).aestronglyMeasurable)
  · rw [Real.norm_of_nonneg (by positivity)]
    by_cases h : z ∈ L
    · rw [indicator_of_mem h, mul_comm]
      gcongr
      exact he z
    · simp [hz z h, h]
  · exact ((Real.continuous_rpow_const hm).comp_aestronglyMeasurable hN).mul
      ((hw.continuous.norm.pow 2).aestronglyMeasurable)
  · rw [Real.norm_of_nonneg (by positivity)]
    by_cases h : z ∈ L
    · rw [indicator_of_mem h, mul_comm]
      have h1 : 1 ≤ 1 + ‖P z‖ := le_add_of_nonneg_right (norm_nonneg _)
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (he z) 2)
        (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (by positivity) (sq_nonneg _)
    · simp [hz z h, h]
  · exact ((Real.continuous_rpow_const hm).comp_aestronglyMeasurable hN).mul
      (hw.measurable.norm.pow 2)
  · filter_upwards [hw.ae_eq_zero (by linarith)] with z h0
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases h : z ∈ L
    · simp only [Pi.add_apply, indicator_of_mem h]
      exact rpow_mul_sq_le (by positivity) (norm_nonneg _) hm
    · simp [h0 h, h, show (2 + m) ≠ 0 by linarith]

/-- The derivative of `|w|²` has length at most `2 |w| |Dw|`. -/
theorem norm_bilinDeriv_innerSL_le (w : ℂ → E) (w' : ℂ → ℂ →L[ℝ] E) (z : ℂ) :
    ‖bilinDeriv (innerSL ℝ (E := E)) w w' w w' z‖ ≤ 2 * ‖w z‖ * ‖w' z‖ := by
  have e : ∀ v, bilinDeriv (innerSL ℝ (E := E)) w w' w w' z v =
      ⟪w z, w' z v⟫_ℝ + ⟪w' z v, w z⟫_ℝ := fun v => by simp [bilinDeriv]; rfl
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [e, Real.norm_eq_abs, real_inner_comm (w z) (w' z v)]
  calc |⟪w z, w' z v⟫_ℝ + ⟪w z, w' z v⟫_ℝ|
      ≤ 2 * (‖w z‖ * ‖w' z v‖) := by
        rw [← two_mul, abs_mul, abs_two]
        gcongr
        exact abs_real_inner_le_norm _ _
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left ((w' z).le_opNorm v) (norm_nonneg (w z))]

set_option maxHeartbeats 800000 in
/-- **The inequality of small oscillation.** -/
theorem IsCriticalOn.integral_weight_le (h : IsCriticalOn S A B u P)
    (hq : IsQuasilinear S K m c C A B) (hu : IsApproximable (2 + m) u P Lu)
    (huK : ∀ z ∈ S, u z ∈ K) {x₀ : E} {δ : ℝ} (hosc : ∀ z ∈ S, ‖u z - x₀‖ ≤ δ)
    (hδ : C * δ ≤ c / 4) {w : ℂ → E} {w' : ℂ → ℂ →L[ℝ] E} {L : Set ℂ}
    (hw : IsApproximable (2 + m) w w' L) (hLS : L ⊆ S) :
    ∫ z, (1 + ‖P z‖) ^ (2 + m) * ‖w z‖ ^ 2 ≤
      64 * C ^ 2 * δ ^ 2 / c ^ 2 * (∫ z, (1 + ‖P z‖) ^ m * ‖w' z‖ ^ 2) +
        8 * ∫ z, (1 + ‖P z‖) ^ m * ‖w z‖ ^ 2 := by
  have hm := hq.growth_nonneg
  have hp : 0 < 2 + m := by linarith
  have hc := hq.pos
  have hC := hq.nonneg
  obtain ⟨r, hr, hLr⟩ := hw.isCompact.isBounded.subset_ball_lt 0 (0 : ℂ)
  let χ : ContDiffBump (0 : ℂ) := ⟨r, r + 1, hr, by linarith⟩
  have hχ1 : ∀ z ∈ L, χ z • x₀ = x₀ ∧ fderiv ℝ (fun z => χ z • x₀) z = 0 := fun z hz => by
    refine ⟨by rw [χ.one_of_mem_closedBall (ball_subset_closedBall (hLr hz)), one_smul], ?_⟩
    have : (fun z => χ z • x₀) =ᶠ[𝓝 z] fun _ => x₀ := by
      filter_upwards [isOpen_ball.mem_nhds (hLr hz)] with y hy
      rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy), one_smul]
    rw [this.fderiv_eq, fderiv_const_apply]
  have hX : IsApproximable (2 + m) (fun z => χ z • x₀) (fderiv ℝ fun z => χ z • x₀)
      (tsupport fun z => χ z • x₀) :=
    isApproximable_of_contDiff hp (χ.contDiff.smul contDiff_const)
      (χ.hasCompactSupport.smul_right (f' := fun _ => x₀))
  set ξ : ℂ → E := fun z => ContinuousLinearMap.lsmul ℝ ℝ (innerSL ℝ (w z) (w z))
    (u z - χ z • x₀)
  set ξ' : ℂ → ℂ →L[ℝ] E := bilinDeriv (ContinuousLinearMap.lsmul ℝ ℝ)
    (fun z => innerSL ℝ (w z) (w z)) (bilinDeriv (innerSL ℝ (E := E)) w w' w w')
    (fun z => u z - χ z • x₀) (fun z => P z - fderiv ℝ (fun z => χ z • x₀) z)
  have happ : IsApproximable (2 + m) ξ ξ' L :=
    (hw.bilin (innerSL ℝ (E := E)) hw hp).bilin _ (hu.sub hX hp) hp
  obtain ⟨hTi, hT⟩ := h.integral_eq_zero hq hu huK happ hLS
  obtain ⟨i1, i2, i3⟩ := integrable_weight_mul_sq hu hm hw
  have key : ∀ᵐ z, c / 8 * ((1 + ‖P z‖) ^ (2 + m) * ‖w z‖ ^ 2) ≤
      (A z (u z) (P z) (ξ' z) + B z (u z) (P z) (ξ z)) +
        8 * C ^ 2 * δ ^ 2 / c * ((1 + ‖P z‖) ^ m * ‖w' z‖ ^ 2) +
        c * ((1 + ‖P z‖) ^ m * ‖w z‖ ^ 2) := by
    filter_upwards [hw.ae_eq_zero hp, happ.ae_eq_zero hp] with z h0 h0'
    by_cases hzL : z ∈ L
    swap
    · simp [hw.eq_zero hzL, h0 hzL, h0' hzL, happ.eq_zero hzL]
    obtain ⟨hχz, hχ'⟩ := hχ1 z hzL
    set p := P z
    set a := u z - x₀
    set N := 1 + ‖p‖
    have hN : 0 < N := by positivity
    have ha : ‖a‖ ≤ δ := hosc z (hLS hzL)
    set φ' := bilinDeriv (innerSL ℝ (E := E)) w w' w w' z
    have hφ' : ‖φ'‖ ≤ 2 * ‖w z‖ * ‖w' z‖ := norm_bilinDeriv_innerSL_le w w' z
    have hξ : ξ' z = ‖w z‖ ^ 2 • p + (ContinuousLinearMap.lsmul ℝ ℝ).precompL ℂ φ' a := by
      refine ContinuousLinearMap.ext fun v => ?_
      simp [ξ', bilinDeriv, hχz, hχ', p, a, φ']
    rw [hξ]
    simp only [ξ, innerSL_apply_apply, ContinuousLinearMap.lsmul_apply, real_inner_self_eq_norm_sq,
      hχz, map_add, map_smul, smul_eq_mul]
    have hA : c * N ^ m * ‖p‖ ^ 2 ≤ A z (u z) p p := by
      simpa [hq.principal_zero z (hLS hzL) (u z) (huK z (hLS hzL))] using
        hq.monotone z (hLS hzL) (u z) (huK z (hLS hzL)) p 0
    have hA' : |A z (u z) p ((ContinuousLinearMap.lsmul ℝ ℝ).precompL ℂ φ' a)| ≤
        C * N ^ m * N * (δ * (2 * ‖w z‖ * ‖w' z‖)) := by
      refine ((A z (u z) p).le_opNorm _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
      · refine (hq.norm_principal_le (hLS hzL) (huK z (hLS hzL)) p).trans ?_
        gcongr
        linarith [norm_nonneg p]
      · refine (((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).precompL ℂ).le_opNorm₂
          _ _).trans ?_
        refine le_trans ?_ (le_of_eq (mul_comm _ _))
        refine mul_le_mul ?_ ha (norm_nonneg _) (by positivity)
        refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) hφ'
        exact (ContinuousLinearMap.norm_precompL_le _ _).trans
          ContinuousLinearMap.opNorm_lsmul_le
    have hB : |B z (u z) p a| ≤ c / 4 * N ^ (2 + m) := by
      refine ((B z (u z) p).le_opNorm _).trans ?_
      refine (mul_le_mul (hq.norm_lower_le (hLS hzL) (huK z (hLS hzL)) p) ha (norm_nonneg _)
        (by positivity)).trans ?_
      rw [rpow_two_add hN]
      calc C * N ^ m * N * ‖p‖ * δ ≤ C * N ^ m * N * N * δ := by
            gcongr
            · exact (norm_nonneg _).trans ha
            · linarith [norm_nonneg p]
        _ = C * δ * (N ^ m * N ^ 2) := by ring
        _ ≤ _ := by gcongr
    rw [rpow_two_add hN] at hB ⊢
    have hy : 2 * C * δ * N * ‖w z‖ * ‖w' z‖ ≤
        c / 8 * (N ^ 2 * ‖w z‖ ^ 2) + 8 * C ^ 2 * δ ^ 2 / c * ‖w' z‖ ^ 2 := by
      have : 0 ≤ (c * N * ‖w z‖ - 8 * C * δ * ‖w' z‖) ^ 2 / (8 * c) := by positivity
      refine le_of_sub_nonneg (this.trans_eq ?_)
      field_simp
      ring
    have hNp : N ^ 2 ≤ 2 * ‖p‖ ^ 2 + 2 := by nlinarith [sq_nonneg (‖p‖ - 1)]
    have hNm : 0 ≤ N ^ m := by positivity
    have e1 := (abs_le.1 hA').1
    have e2 := (abs_le.1 hB).1
    nlinarith [mul_le_mul_of_nonneg_left hy hNm, mul_le_mul_of_nonneg_left hA (sq_nonneg ‖w z‖),
      mul_le_mul_of_nonneg_left e2 (sq_nonneg ‖w z‖),
      mul_le_mul_of_nonneg_left hNp (mul_nonneg (mul_nonneg hc.le hNm) (sq_nonneg ‖w z‖))]
  have hR := (hTi.add (i3.const_mul (8 * C ^ 2 * δ ^ 2 / c))).add (i2.const_mul c)
  have hmono := integral_mono_ae (i1.const_mul (c / 8)) hR key
  simp only [Pi.add_apply] at hmono
  rw [integral_add ?_ (i2.const_mul c), integral_add hTi (i3.const_mul _), hT,
    integral_const_mul, integral_const_mul, integral_const_mul, zero_add] at hmono
  · rw [← sub_nonneg]
    have : 0 ≤ 8 / c * ((8 * C ^ 2 * δ ^ 2 / c * ∫ z, (1 + ‖P z‖) ^ m * ‖w' z‖ ^ 2) +
        (c * ∫ z, (1 + ‖P z‖) ^ m * ‖w z‖ ^ 2) -
        c / 8 * ∫ z, (1 + ‖P z‖) ^ (2 + m) * ‖w z‖ ^ 2) :=
      mul_nonneg (by positivity) (sub_nonneg.2 hmono)
    refine this.trans_eq ?_
    field_simp
    ring
  · exact hTi.add (i3.const_mul _)

end Riemannian.Width

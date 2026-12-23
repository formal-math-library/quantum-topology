/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# A bump form of total mass `4π` with a primitive

For `δ > 0` the functions below depend on the squared radius `u` of `ℝ³` and on the fourth
coordinate `w`.  The cut-off solid-angle form `H (u) · det (a, b, x)` has exterior derivative
`Q (u) dx dy dz`, agrees with the solid-angle form for `u ≥ 2δ`, and `Q (u) c (w)` is a smooth
density on `ℝ⁴` of integral `4π`, supported in `u ≤ 2δ`, `0 ≤ w ≤ δ`.

## Main results

* `TopologicalFour.InfiniteCyclic.exists_linkingCutoff`: the functions and their properties.
-/

open MeasureTheory Set Filter Topology Real
open scoped ContDiff

noncomputable section

namespace TopologicalFour.InfiniteCyclic

/-- The radial integral of the density of a cut-off solid-angle form. -/
theorem integral_radial_density {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ u, u ≤ δ → χ u = 0) (h1 : ∀ u, 2 * δ ≤ u → χ u = 1) :
    ∫ x : Fin 3 → ℝ, 2 * deriv χ (∑ i, x i ^ 2) / √(∑ i, x i ^ 2) = 4 * π := by
  have hd0 : ∀ u, 2 * δ < u → deriv χ u = 0 := fun u hu => by
    have e : χ =ᶠ[𝓝 u] fun _ => (1 : ℝ) :=
      (eventually_gt_nhds hu).mono fun v hv => h1 v hv.le
    rw [e.deriv_eq, deriv_const]
  rw [← (PiLp.volume_preserving_ofLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding]
  have e : ∀ y : EuclideanSpace ℝ (Fin 3), ∑ i, y.ofLp i ^ 2 = ‖y‖ ^ 2 := fun y => by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  simp only [e, sqrt_sq (norm_nonneg _)]
  rw [integral_fun_norm_addHaar volume (fun r : ℝ => 2 * deriv χ (r ^ 2) / r)]
  have hball : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = 4 / 3 * π := by
    rw [Measure.real, InnerProductSpace.volume_ball_of_dim_odd (k := 1) (by simp)]
    norm_num [Nat.doubleFactorial, ENNReal.toReal_ofReal, pi_nonneg]
    ring_nf
    rw [ENNReal.toReal_ofReal (by positivity)]
  have hint : ∫ r in Ioi (0 : ℝ), 2 * r * deriv χ (r ^ 2) = 1 := by
    have hder : ∀ r ∈ Ici (0 : ℝ),
        HasDerivAt (fun r => χ (r ^ 2)) (2 * r * deriv χ (r ^ 2)) r := fun r _ => by
      have := ((hχ.differentiable (by simp)).differentiableAt (x := r ^ 2)).hasDerivAt.comp r
        ((hasDerivAt_pow 2 r))
      refine this.congr_deriv ?_
      push_cast
      ring
    have hcont : Continuous fun r : ℝ => 2 * r * deriv χ (r ^ 2) :=
      (continuous_const.mul continuous_id).mul
        ((hχ.continuous_deriv (by simp)).comp (continuous_pow 2))
    have hsupp : HasCompactSupport fun r : ℝ => 2 * r * deriv χ (r ^ 2) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := -√(2 * δ)) (b := √(2 * δ))) fun r hr => ?_
      have hr2 : r ^ 2 ≤ 2 * δ := not_lt.1 fun h => hr (by simp [hd0 _ h])
      exact abs_le.1 (by rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt hr2)
    have hev : Tendsto (fun r => χ (r ^ 2)) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_pow_atTop (two_ne_zero)).eventually (eventually_ge_atTop (2 * δ))]
        with r hr
      exact (h1 _ hr).symm
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hder
      (hcont.integrable_of_hasCompactSupport hsupp).integrableOn hev]
    simp [h0 0 hδ.le]
  rw [hball, finrank_euclideanSpace_fin]
  have e2 : ∀ r ∈ Ioi (0 : ℝ), r ^ (3 - 1) • (2 * deriv χ (r ^ 2) / r) =
      2 * r * deriv χ (r ^ 2) := fun r hr => by
    rw [smul_eq_mul]
    field_simp [(ne_of_gt hr : r ≠ 0)]
  rw [setIntegral_congr_fun measurableSet_Ioi e2, hint]
  simp [nsmul_eq_mul]
  ring

/-- **The cut-off functions.**  For `δ > 0` there are smooth `H`, `Q`, `C`, `c` with: `Q` is
`3 H + 2 u H'` and `c` is the derivative of `C`; `H u = 1 / (u √u)` for `u ≥ 2δ`; `Q` vanishes
outside `[δ, 2δ]`; `C` is `0` on `w ≤ 0` and `1` on `w ≥ δ`; and `Q (|x|²) c (w)` has integral
`4π` over `ℝ⁴`. -/
theorem exists_linkingCutoff {δ : ℝ} (hδ : 0 < δ) :
    ∃ H Q C c : ℝ → ℝ, ContDiff ℝ ∞ H ∧ Continuous Q ∧ ContDiff ℝ ∞ C ∧ Continuous c ∧
      (∀ u, Q u = 3 * H u + 2 * u * deriv H u) ∧ (∀ w, c w = deriv C w) ∧
      (∀ u, 2 * δ ≤ u → H u = 1 / (u * √u)) ∧ (∀ u, 2 * δ < u → Q u = 0) ∧
      (∀ w, w ≤ 0 → C w = 0) ∧ (∀ w, δ ≤ w → C w = 1) ∧ (∀ w, w < 0 ∨ δ < w → c w = 0) ∧
      ∫ y : Fin 4 → ℝ, Q (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) * c (y 3) = 4 * π := by
  set χ : ℝ → ℝ := fun u => Real.smoothTransition (u / δ - 1) with hχdef
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.div_const δ).sub contDiff_const)
  have h0 : ∀ u, u ≤ δ → χ u = 0 := fun u hu =>
    Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_one hδ]; exact hu)
  have h1 : ∀ u, 2 * δ ≤ u → χ u = 1 := fun u hu =>
    Real.smoothTransition.one_of_one_le (by rw [le_sub_iff_add_le, le_div_iff₀ hδ]; linarith)
  set H : ℝ → ℝ := fun u => χ u / (u * √u) with hH
  have hHs : ContDiff ℝ ∞ H := by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : u < δ
    · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => (0 : ℝ)) ?_
      filter_upwards [eventually_lt_nhds hu] with v hv
      simp [hH, h0 v hv.le]
    · have hu0 : 0 < u := hδ.trans_le (not_lt.1 hu)
      exact hχ.contDiffAt.div (contDiffAt_id.mul (contDiffAt_id.sqrt hu0.ne'))
        (mul_pos hu0 (sqrt_pos.2 hu0)).ne'
  set C : ℝ → ℝ := fun w => Real.smoothTransition (w / δ) with hC
  have hCs : ContDiff ℝ ∞ C := Real.smoothTransition.contDiff.comp (contDiff_id.div_const δ)
  have hC0 : ∀ w, w ≤ 0 → C w = 0 := fun w hw =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hw hδ.le)
  have hC1 : ∀ w, δ ≤ w → C w = 1 := fun w hw =>
    Real.smoothTransition.one_of_one_le (by rwa [le_div_iff₀ hδ, one_mul])
  have hQc : Continuous fun u => 3 * H u + 2 * u * deriv H u :=
    (continuous_const.mul hHs.continuous).add
      ((continuous_const.mul continuous_id).mul (hHs.continuous_deriv (by simp)))
  -- the density is twice `χ' / √u`
  have hQ : ∀ u, 0 < u → 3 * H u + 2 * u * deriv H u = 2 * deriv χ u / √u := fun u hu => by
    have hs : 0 < √u := sqrt_pos.2 hu
    have hd : HasDerivAt H _ u := ((hχ.differentiable (by simp)).differentiableAt.hasDerivAt.div
      ((hasDerivAt_id u).mul (Real.hasDerivAt_sqrt hu.ne')) (mul_pos hu hs).ne')
    rw [hd.deriv, hH]
    simp only [id]
    field_simp
    rw [sq_sqrt hu.le]
    ring
  have hQ' : ∀ u, 0 ≤ u → 3 * H u + 2 * u * deriv H u = 2 * deriv χ u / √u := fun u hu => by
    rcases hu.eq_or_lt with rfl | hu
    · simp [hH, h0 0 hδ.le]
    · exact hQ u hu
  have hQ0 : ∀ u, 2 * δ < u → 3 * H u + 2 * u * deriv H u = 0 := fun u hu => by
    have e : χ =ᶠ[𝓝 u] fun _ => (1 : ℝ) := (eventually_gt_nhds hu).mono fun v hv => h1 v hv.le
    rw [hQ u (by linarith), e.deriv_eq, deriv_const, mul_zero, zero_div]
  have hc0 : ∀ w, w < 0 ∨ δ < w → deriv C w = 0 := by
    rintro w (hw | hw)
    · have e : C =ᶠ[𝓝 w] fun _ => (0 : ℝ) := (eventually_lt_nhds hw).mono fun v hv => hC0 v hv.le
      rw [e.deriv_eq, deriv_const]
    · have e : C =ᶠ[𝓝 w] fun _ => (1 : ℝ) := (eventually_gt_nhds hw).mono fun v hv => hC1 v hv.le
      rw [e.deriv_eq, deriv_const]
  refine ⟨H, _, C, deriv C, hHs, hQc, hCs, hCs.continuous_deriv (by simp), fun _ => rfl,
    fun _ => rfl, fun u hu => by simp [hH, h1 u hu], hQ0, hC0, hC1, hc0, ?_⟩
  have hCint : ∫ w, deriv C w = 1 := by
    have hb : Tendsto C atBot (𝓝 0) :=
      tendsto_const_nhds.congr' ((eventually_le_atBot 0).mono fun w hw => (hC0 w hw).symm)
    have ht : Tendsto C atTop (𝓝 1) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop δ).mono fun w hw => (hC1 w hw).symm)
    rw [integral_of_hasDerivAt_of_tendsto
      (fun w => (hCs.differentiable (by simp) w).hasDerivAt) ?_ hb ht, sub_zero]
    refine (hCs.continuous_deriv (by simp)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 0) (b := δ))
        fun w hw => ?_)
    exact ⟨not_lt.1 fun h => hw (hc0 w (Or.inl h)), not_lt.1 fun h => hw (hc0 w (Or.inr h))⟩
  have hQint : ∫ x : Fin 3 → ℝ,
      (3 * H (∑ i, x i ^ 2) + 2 * (∑ i, x i ^ 2) * deriv H (∑ i, x i ^ 2)) = 4 * π := by
    rw [← integral_radial_density hχ hδ h0 h1]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      hQ' _ (Finset.sum_nonneg fun i _ => sq_nonneg (x i)))
  rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 3).symm.integral_comp
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 3).symm.measurableEmbedding]
  have e : ∀ p : ℝ × (Fin 3 → ℝ),
      (3 : Fin 4).insertNth p.1 p.2 = ![p.2 0, p.2 1, p.2 2, p.1] := fun p => by
    ext i
    fin_cases i <;> simp [Fin.insertNth, Fin.succAboveCases]
    rfl
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk, e]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  rw [Measure.volume_eq_prod, integral_congr_ae (Eventually.of_forall fun p : ℝ × (Fin 3 → ℝ) =>
    (by simp only [Fin.sum_univ_three]; ring :
      (3 * H (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2) + 2 * (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2) *
          deriv H (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2)) * deriv C p.1 =
        deriv C p.1 * (3 * H (∑ i, p.2 i ^ 2) + 2 * (∑ i, p.2 i ^ 2) *
          deriv H (∑ i, p.2 i ^ 2))))]
  rw [integral_prod_mul (deriv C) fun x : Fin 3 → ℝ =>
    3 * H (∑ i, x i ^ 2) + 2 * (∑ i, x i ^ 2) * deriv H (∑ i, x i ^ 2), hCint, one_mul, hQint]

end TopologicalFour.InfiniteCyclic

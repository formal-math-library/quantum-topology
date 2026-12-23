/-
The Cauchy transform of a compactly supported function solves the inhomogeneous CR equation.
-/
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The Cauchy transform

`dbar f = ∂f/∂x + i ∂f/∂y` is twice the Wirtinger derivative in the conjugate variable.  The
kernel `1 / (2π z)` is locally integrable and is a fundamental solution: the Cauchy transform
`T a = ∫ (2π ζ)⁻¹ a (z - ζ) dζ` of a continuously differentiable compactly supported `a` has
`dbar (T a) = a`.

## Main results

* `CauchyTransform.integral_dbar_mul_inv`: the Cauchy–Pompeiu formula on the whole plane.
* `CauchyTransform.dbar_transform`: the transform solves the equation.
-/

open MeasureTheory Set Filter Complex
open scoped Real Topology Convolution

noncomputable section

namespace CauchyTransform

/-- `∂f/∂x + i ∂f/∂y`. -/
def dbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  fderiv ℝ f z 1 + I * fderiv ℝ f z I

/-- The fundamental solution `1 / (2π z)`. -/
def kernel (z : ℂ) : ℂ :=
  ((2 * π : ℝ) * z)⁻¹

/-- The norm of the kernel. -/
theorem norm_kernel (z : ℂ) : ‖kernel z‖ = (2 * π)⁻¹ * ‖z‖⁻¹ := by
  rw [kernel, norm_inv, norm_mul, norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos two_pos Real.pi_pos), mul_inv]

/-- The kernel is locally integrable. -/
theorem locallyIntegrable_kernel : LocallyIntegrable kernel := by
  refine locallyIntegrable_of_norm_le_rpow (by simp [Complex.finrank_real_complex])
    (C := (2 * π)⁻¹) (α := 1) (by simp [Complex.finrank_real_complex]) (Eventually.of_forall fun z => ?_) ?_
  · rw [norm_kernel, Real.rpow_neg_one]
  · exact (measurable_const.mul measurable_id).inv.aestronglyMeasurable

/-- In polar coordinates the derivative along and across the ray add up to `dbar`. -/
theorem dbar_polar (f : ℂ → ℂ) (z : ℂ) (c s : ℝ) :
    fderiv ℝ f z (c + s * I) + I * fderiv ℝ f z (I * (c + s * I)) =
      (c - s * I) * dbar f z := by
  have h1 : (c : ℂ) + s * I = c • (1 : ℂ) + s • I := by simp [Complex.real_smul]
  have h2 : I * ((c : ℂ) + s * I) = (-s) • (1 : ℂ) + c • I := by
    simp [Complex.real_smul]; ring_nf; rw [I_sq]; ring
  rw [h2, h1, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  simp only [Complex.real_smul, dbar, ofReal_neg]
  ring_nf
  rw [I_sq]
  ring

/-- **The Cauchy–Pompeiu formula** on the whole plane. -/
theorem integral_dbar_mul_inv {φ : ℂ → ℂ} (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) :
    ∫ z, dbar φ z * z⁻¹ = -(2 * π : ℝ) * φ 0 := by
  obtain ⟨R, hR, hφR⟩ := hsupp.exists_pos_le_norm
  set e : ℝ → ℂ := fun θ => (Real.cos θ : ℂ) + Real.sin θ * I with he
  have hec : Continuous e := by fun_prop
  have hnorm : ∀ r θ : ℝ, ‖(r : ℂ) * e θ‖ = |r| := fun r θ => by
    simp [he, ← exp_mul_I, Complex.norm_exp_ofReal_mul_I]
  have hfd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  set A : ℝ → ℝ → ℂ := fun r θ => fderiv ℝ φ (r * e θ) (e θ) with hA
  set B : ℝ → ℝ → ℂ := fun r θ => fderiv ℝ φ (r * e θ) (I * e θ) with hB
  have hAc : Continuous fun p : ℝ × ℝ => A p.1 p.2 :=
    (hfd.comp (by fun_prop)).clm_apply (by fun_prop)
  have hBc : Continuous fun p : ℝ × ℝ => B p.1 p.2 :=
    (hfd.comp (by fun_prop)).clm_apply (by fun_prop)
  have hzero : ∀ w : ℂ, R < ‖w‖ → fderiv ℝ φ w = 0 := fun w hw =>
    (Filter.EventuallyEq.fderiv_eq (((continuous_norm.tendsto w).eventually
      (eventually_gt_nhds hw)).mono fun x hx => hφR x (le_of_lt hx))).trans
        (fderiv_const_apply 0)
  -- the integrand in polar coordinates
  have hpolar : ∀ p ∈ polarCoord.target, p.1 • (dbar φ (Complex.polarCoord.symm p) *
      (Complex.polarCoord.symm p)⁻¹) = A p.1 p.2 + I * B p.1 p.2 := by
    rintro ⟨r, θ⟩ ⟨hr, -⟩
    have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
    have hcs : e θ * ((Real.cos θ : ℂ) - Real.sin θ * I) = 1 := by
      have h : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq θ
      simp only [he]
      ring_nf
      rw [I_sq]
      linear_combination h
    simp only [hA, hB]
    rw [show Complex.polarCoord.symm (r, θ) = (r : ℂ) * e θ by simp [he],
      dbar_polar φ _ (Real.cos θ) (Real.sin θ), Complex.real_smul, mul_inv,
      inv_eq_of_mul_eq_one_right hcs]
    field_simp
  rw [← Complex.integral_comp_polarCoord_symm, setIntegral_congr_fun
    polarCoord.open_target.measurableSet hpolar, polarCoord_target, Measure.volume_eq_prod]
  have hsuppInt : ∀ F : ℝ → ℝ → ℂ, Continuous (fun p : ℝ × ℝ => F p.1 p.2) →
      (∀ r θ, R < r → F r θ = 0) →
      IntegrableOn (fun p : ℝ × ℝ => F p.1 p.2) (Ioi 0 ×ˢ Ioo (-π) π) (volume.prod volume) := by
    intro F hF hF0
    refine IntegrableOn.of_forall_sdiff_eq_zero (s := Icc 0 R ×ˢ Icc (-π) π) ?_
      (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    · rw [← Measure.volume_eq_prod]
      exact hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    · rintro ⟨r, θ⟩ ⟨⟨hr, hθ⟩, hn⟩
      exact hF0 r θ (lt_of_not_ge fun h => hn ⟨⟨le_of_lt hr, h⟩, Ioo_subset_Icc_self hθ⟩)
  have hA0 : ∀ r θ, R < r → A r θ = 0 := fun r θ h => by
    rw [hA]
    simp only
    rw [hzero _ (by rw [hnorm]; exact h.trans_le (le_abs_self r))]
    rfl
  have hB0 : ∀ r θ, R < r → B r θ = 0 := fun r θ h => by
    rw [hB]
    simp only
    rw [hzero _ (by rw [hnorm]; exact h.trans_le (le_abs_self r))]
    rfl
  rw [integral_add (hsuppInt A hAc hA0) ((hsuppInt B hBc hB0).const_mul I),
    integral_const_mul, ← Measure.prod_restrict, integral_prod_symm, integral_prod]
  rotate_left
  · rw [Measure.prod_restrict]; exact hsuppInt B hBc hB0
  · rw [Measure.prod_restrict]; exact hsuppInt A hAc hA0
  have hd : ∀ w : ℂ, HasFDerivAt φ (fderiv ℝ φ w) w := fun w =>
    ((hφ.differentiable one_ne_zero) w).hasFDerivAt
  have hr : ∀ θ, ∫ r in Ioi (0 : ℝ), A r θ = -φ 0 := by
    intro θ
    have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt (fun r : ℝ => φ (r * e θ)) (A r θ) r := fun r _ =>
      (hd _).comp_hasDerivAt r (by simpa using (ofRealCLM.hasDerivAt (x := r)).mul_const (e θ))
    have hlim : Tendsto (fun r : ℝ => φ (r * e θ)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop R] with r h
      exact (hφR _ (by rw [hnorm]; exact h.trans (le_abs_self r))).symm
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv ?_ hlim]
    · simp
    refine IntegrableOn.of_forall_sdiff_eq_zero (s := Icc 0 R) ?_ measurableSet_Ioi ?_
    · exact (hAc.comp (by fun_prop : Continuous fun r : ℝ => (r, θ))).continuousOn.integrableOn_compact
        isCompact_Icc
    · exact fun r hr => hA0 r θ (lt_of_not_ge fun h => hr.2 ⟨le_of_lt hr.1, h⟩)
  have hθ : ∀ r ∈ Ioi (0 : ℝ), ∫ θ in Ioo (-π) π, B r θ = 0 := by
    intro r hr0
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hderiv : ∀ θ ∈ uIcc (-π) π,
        HasDerivAt (fun θ : ℝ => φ (r * e θ)) (r * B r θ) θ := by
      intro θ _
      have he' : HasDerivAt e (I * e θ) θ := by
        have := ((Real.hasDerivAt_cos θ).ofReal_comp).add
          ((Real.hasDerivAt_sin θ).ofReal_comp.mul_const I)
        refine this.congr_deriv ?_
        simp only [he, ofReal_neg]
        ring_nf
        rw [I_sq]
        ring
      refine ((hd _).comp_hasDerivAt θ (he'.const_mul (r : ℂ))).congr_deriv ?_
      rw [hB]
      simp only [← Complex.real_smul, map_smul]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul (hBc.comp
        (by fun_prop : Continuous fun θ : ℝ => (r, θ)))).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul, show e π = e (-π) by simp [he], sub_self] at h
    exact (mul_eq_zero.1 h).resolve_left (ofReal_ne_zero.2 (ne_of_gt hr0))
  rw [setIntegral_congr_fun measurableSet_Ioi hθ, setIntegral_congr_fun measurableSet_Ioo
    fun θ _ => hr θ]
  simp [Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos] : -π ≤ π), Complex.real_smul,
    two_mul]
  ring

/-- The Cauchy transform. -/
def transform (a : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ ζ, kernel ζ * a (z - ζ)

/-- The transform is the convolution with the kernel. -/
theorem transform_eq_convolution (a : ℂ → ℂ) :
    transform a = kernel ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] a := by
  funext z
  simp [transform, convolution_def]

/-- The transform of a continuously differentiable compactly supported function is differentiable,
and its derivative is the transform of the derivative. -/
theorem hasFDerivAt_transform {a : ℂ → ℂ} (ha : ContDiff ℝ 1 a) (hsupp : HasCompactSupport a)
    (z : ℂ) : HasFDerivAt (transform a) (fderiv ℝ (transform a) z) z ∧
      ∀ v, fderiv ℝ (transform a) z v = transform (fun ζ => fderiv ℝ a ζ v) z := by
  have h := hsupp.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
    locallyIntegrable_kernel ha z
  rw [← transform_eq_convolution] at h
  refine ⟨h.differentiableAt.hasFDerivAt, fun v => ?_⟩
  rw [h.fderiv, convolution_precompR_apply _ locallyIntegrable_kernel (hsupp.fderiv ℝ)
    (ha.continuous_fderiv one_ne_zero), ← transform_eq_convolution]

/-- **The transform solves `dbar T = a`.** -/
theorem dbar_transform {a : ℂ → ℂ} (ha : ContDiff ℝ 1 a) (hsupp : HasCompactSupport a) (z : ℂ) :
    dbar (transform a) z = a z := by
  have hint : ∀ v : ℂ, Integrable fun ζ => kernel ζ * fderiv ℝ a (z - ζ) v := fun v => by
    have hc : Continuous fun ζ => fderiv ℝ a (z - ζ) v :=
      ((ha.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
    exact locallyIntegrable_kernel.integrable_smul_right_of_hasCompactSupport hc
      (((hsupp.fderiv ℝ).comp_left (g := fun T : ℂ →L[ℝ] ℂ => T v) rfl).comp_homeomorph
        (Homeomorph.subLeft z))
  rw [dbar, (hasFDerivAt_transform ha hsupp z).2, (hasFDerivAt_transform ha hsupp z).2,
    transform, transform, ← integral_const_mul, ← integral_add (hint 1) ((hint I).const_mul I)]
  set ψ : ℂ → ℂ := fun ζ => a (z - ζ) with hψ
  have hψd : ContDiff ℝ 1 ψ := ha.comp (contDiff_const.sub contDiff_id)
  have hψs : HasCompactSupport ψ := hsupp.comp_homeomorph (Homeomorph.subLeft z)
  have hdψ : ∀ ζ v, fderiv ℝ ψ ζ v = -fderiv ℝ a (z - ζ) v := fun ζ v => by
    have h := (ha.differentiable one_ne_zero (z - ζ)).hasFDerivAt.comp ζ
      ((hasFDerivAt_id ζ).const_sub z)
    rw [hψ, show (fun ζ => a (z - ζ)) = a ∘ HSub.hSub z from rfl, h.fderiv]
    simp
  have h := integral_dbar_mul_inv hψd hψs
  simp only [dbar, hdψ] at h
  simp only [hψ, sub_zero] at h
  have hk : ∀ ζ, kernel ζ * fderiv ℝ a (z - ζ) 1 + I * (kernel ζ * fderiv ℝ a (z - ζ) I) =
      -((2 * π : ℝ) : ℂ)⁻¹ *
        ((-fderiv ℝ a (z - ζ) 1 + I * -fderiv ℝ a (z - ζ) I) * ζ⁻¹) := fun ζ => by
    rw [kernel, mul_inv]
    ring
  simp_rw [hk]
  rw [integral_const_mul, h]
  have : ((2 * π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (mul_pos two_pos Real.pi_pos).ne'
  field_simp

end CauchyTransform

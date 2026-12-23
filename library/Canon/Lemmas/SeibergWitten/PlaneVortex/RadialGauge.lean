/-
Connections on the plane in the radial gauge.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Plane

/-!
# The radial gauge on the plane

A connection `d - i a` on a disc, read as the function `q = a 1 + i a i`, is in the radial gauge if
the form `a` vanishes on the rays from the origin.  It is then determined by its curvature
`2 Im ∂q`.

## Main results

* `SeibergWitten.PlaneVortex.hasDerivAt_radialGauge`: the curvature is a derivative along the rays.
* `SeibergWitten.PlaneVortex.eq_integral_of_radialGauge`: the connection from the curvature.
-/

open Complex Set Metric StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {q : ℂ → ℂ} {R : ℝ}

/-- In the radial gauge a connection vanishes on the rays: the derivative of this across the ray. -/
private theorem im_add_re_fderiv (hq : DifferentiableOn ℝ q (ball 0 R))
    (hr : ∀ z ∈ ball 0 R, (conj z * q z).re = 0) {z : ℂ} {s : ℝ} (hs : s * z ∈ ball 0 R) :
    (conj z * q (s * z)).im + s * (conj z * fderiv ℝ q (s * z) (I * z)).re = 0 := by
  have hd := (hq.differentiableAt (isOpen_ball.mem_nhds hs)).hasFDerivAt
  have h0 : (s * z + (0 : ℝ) * (I * z) : ℂ) = s * z := by simp
  have h1 : HasDerivAt (fun t : ℝ => (s * z + t * (I * z) : ℂ)) (I * z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (I * z)).const_add (s * z : ℂ)
  have h2 := (reCLM.hasFDerivAt.comp_hasDerivAt 0 ((conjCLE.hasFDerivAt.comp_hasDerivAt 0 h1).mul
    (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (h0.symm ▸ hd) h1))).unique
    ((hasDerivAt_const 0 0).congr_of_eventuallyEq (by
      filter_upwards [h1.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (h0.symm ▸ hs))] with t ht using hr _ ht))
  simp only [Function.comp_apply, h0, ContinuousLinearEquiv.coe_coe, reCLM_apply, conjCLE_apply,
    map_mul, conj_I, conj_ofReal] at h2
  simp only [mul_re, mul_im, add_re, conj_re, conj_im, I_re, I_im, ofReal_re, ofReal_im, neg_re,
    neg_im] at h2 ⊢
  linear_combination h2

/-- **In the radial gauge** the curvature is a derivative along the rays. -/
theorem hasDerivAt_radialGauge (hq : DifferentiableOn ℝ q (ball 0 R))
    (hr : ∀ z ∈ ball 0 R, (conj z * q z).re = 0) {z : ℂ} {s : ℝ} (hs : s * z ∈ ball 0 R) :
    HasDerivAt (fun t : ℝ => t * (conj z * q (t * z)).im)
      (‖z‖ ^ 2 * (s * (2 * (wirtinger q (s * z)).im))) s := by
  have hd := (hq.differentiableAt (isOpen_ball.mem_nhds hs)).hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => (t * z : ℂ)) z s := by
    simpa using (hasDerivAt_id s).ofReal_comp.mul_const z
  refine ((hasDerivAt_id s).mul (imCLM.hasFDerivAt.comp_hasDerivAt s
    ((hd.comp_hasDerivAt s h1).const_mul (conj z)))).congr_deriv ?_
  have h2 := im_add_re_fderiv hq hr hs
  rw [← normSq_eq_norm_sq, normSq_apply]
  simp only [Function.comp_apply, fderiv_apply_eq, imCLM_apply, map_mul, conj_I, id_eq, one_mul,
    mul_re, mul_im, add_re, add_im, conj_re, conj_im, I_re, I_im, neg_re, neg_im] at h2 ⊢
  linear_combination h2

/-- **In the radial gauge** a connection is determined by its curvature. -/
theorem eq_integral_of_radialGauge (hq : ContDiffOn ℝ 1 q (ball 0 R))
    (hr : ∀ z ∈ ball 0 R, (conj z * q z).re = 0) {z : ℂ} (hz : z ∈ ball 0 R) :
    q z = I * z * ∫ s in (0 : ℝ)..1, s * ((2 * (wirtinger q (s * z)).im : ℝ) : ℂ) := by
  have hd := hq.differentiableOn one_ne_zero
  have hm : ∀ s ∈ uIcc (0 : ℝ) 1, s * z ∈ ball (0 : ℂ) R := fun s hs => by
    rw [uIcc_of_le zero_le_one] at hs
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, norm_real, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) hs.2).trans_lt hz
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hasDerivAt_radialGauge hd hr (hm s hs)) (ContinuousOn.intervalIntegrable
      (continuousOn_const.mul (continuousOn_id.mul (continuousOn_const.mul
        (continuous_im.comp_continuousOn ((continuousOn_wirtinger isOpen_ball hq).1.comp
          (by fun_prop) hm))))))
  rw [intervalIntegral.integral_const_mul] at h1
  simp only [ofReal_one, one_mul, zero_mul, sub_zero] at h1
  simp only [← ofReal_mul, intervalIntegral.integral_ofReal]
  rcases eq_or_ne z 0 with rfl | hz0
  · have h2 (v : ℂ) : (conj v * q 0).im = 0 := by
      simpa using im_add_re_fderiv hd hr (z := v) (s := 0) (by simpa using hz)
    have h3 := h2 1
    have h4 := h2 I
    simp only [map_one, one_mul, conj_I, neg_mul, neg_im, mul_im, I_re, I_im, zero_mul,
      zero_add] at h3 h4
    simp [Complex.ext_iff, h3, neg_eq_zero.1 h4]
  · refine mul_left_cancel₀ ((map_ne_zero _).2 hz0 : conj z ≠ 0) ?_
    rw [show ∀ J : ℂ, conj z * (I * z * J) = conj z * z * J * I by intro J; ring,
      conj_mul', ← ofReal_pow, ← ofReal_mul, h1]
    exact Complex.ext (by simpa using hr z hz) (by simp)

end SeibergWitten.PlaneVortex

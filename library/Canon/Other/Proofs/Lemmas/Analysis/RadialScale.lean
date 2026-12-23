import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Radial maps of the plane and a bounded push of the half-line

An increasing positive function of the radius gives a radial map of the punctured plane, which is
injective and preserves orientation. A smooth increasing function fixes the negative half-line and
stays below `1 / 10`.

## Main definitions

* `Canon.boundedPush`: the bounded push;
* `Canon.rescaleRadius g`: the radial map with radius function `g`.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff InnerProductSpace

namespace Canon

/-- The identity on the negative half-line, bent smoothly to stay below `1 / 10` after it. -/
def boundedPush (u : ℝ) : ℝ := u / (1 + 10 * expNegInvGlue (10 * u) * u)

/-- The denominator of the push is at least one. -/
theorem one_le_boundedPush_denom (u : ℝ) : 1 ≤ 1 + 10 * expNegInvGlue (10 * u) * u := by
  rcases le_or_gt u 0 with h | h
  · simp [expNegInvGlue.zero_of_nonpos (by linarith : 10 * u ≤ 0)]
  · nlinarith [mul_nonneg (expNegInvGlue.nonneg (10 * u)) h.le]

/-- The push is smooth. -/
theorem contDiff_boundedPush : ContDiff ℝ ∞ boundedPush :=
  contDiff_id.div (contDiff_const.add ((contDiff_const.mul
    (expNegInvGlue.contDiff.comp (contDiff_const.mul contDiff_id))).mul contDiff_id))
    fun u => (zero_lt_one.trans_le (one_le_boundedPush_denom u)).ne'

/-- The push fixes the negative half-line. -/
theorem boundedPush_of_nonpos {u : ℝ} (h : u ≤ 0) : boundedPush u = u := by
  simp [boundedPush, expNegInvGlue.zero_of_nonpos (by linarith : 10 * u ≤ 0)]

/-- The push keeps the positive half-line. -/
theorem boundedPush_pos {u : ℝ} (h : 0 < u) : 0 < boundedPush u :=
  div_pos h (zero_lt_one.trans_le (one_le_boundedPush_denom u))

/-- The push stays below one tenth. -/
theorem boundedPush_lt (u : ℝ) : boundedPush u < 1 / 10 := by
  rcases le_or_gt u 0 with h | h
  · rw [boundedPush_of_nonpos h]; linarith
  rw [boundedPush, div_lt_iff₀ (zero_lt_one.trans_le (one_le_boundedPush_denom u))]
  have hy : 0 < (10 * u)⁻¹ := by positivity
  have he : 1 - (10 * u)⁻¹ < expNegInvGlue (10 * u) := by
    have := Real.add_one_lt_exp (neg_ne_zero.2 hy.ne')
    simp only [expNegInvGlue, show ¬ 10 * u ≤ 0 by linarith, if_false]
    linarith
  have h1 := mul_lt_mul_of_pos_left he (by linarith : (0 : ℝ) < 10 * u)
  rw [mul_sub, mul_one, mul_inv_cancel₀ (by linarith : (10 * u) ≠ 0)] at h1
  nlinarith

/-- The push increases with positive slope. -/
theorem deriv_boundedPush_pos (u : ℝ) : 0 < deriv boundedPush u := by
  set e := expNegInvGlue (10 * u) with he
  have hd : 0 < 1 + 10 * e * u := zero_lt_one.trans_le (one_le_boundedPush_denom u)
  have hglue : HasDerivAt expNegInvGlue (((10 * u)⁻¹) ^ 2 * e) (10 * u) := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (10 * u)
  have hin : HasDerivAt (fun v => expNegInvGlue (10 * v)) (((10 * u)⁻¹) ^ 2 * e * 10) u := by
    simpa [Function.comp_def] using hglue.comp u ((hasDerivAt_id u).const_mul 10)
  have h : HasDerivAt boundedPush _ u :=
    (hasDerivAt_id' u).div (((hin.const_mul 10).mul (hasDerivAt_id' u)).const_add 1) hd.ne'
  rw [h.deriv]
  refine div_pos ?_ (pow_pos hd 2)
  rcases le_or_gt u 0 with h | h
  · simp [he, expNegInvGlue.zero_of_nonpos (by linarith : 10 * u ≤ 0)]
  · have h1 : e < 1 := by
      simp only [he, expNegInvGlue, show ¬ 10 * u ≤ 0 by linarith, if_false]
      exact Real.exp_lt_one_iff.2 (neg_neg_of_pos (by positivity))
    field_simp
    linarith

/-- The push increases strictly. -/
theorem strictMono_boundedPush : StrictMono boundedPush :=
  strictMono_of_deriv_pos deriv_boundedPush_pos

/-- A linear map of the plane with positive quadratic form has positive determinant. -/
theorem det_pos_of_forall_inner_pos (L : ℂ →L[ℝ] ℂ) (h : ∀ v, v ≠ 0 → 0 < ⟪L v, v⟫_ℝ) :
    0 < LinearMap.det L.toLinearMap := by
  set a := (L 1).re
  set b := (L Complex.I).re
  set c := (L 1).im
  set d := (L Complex.I).im
  have hL : ∀ x y : ℝ, L (x • (1 : ℂ) + y • Complex.I) = x • L 1 + y • L Complex.I := fun x y => by
    rw [map_add, map_smul, map_smul]
  have hq : ∀ x y : ℝ, x • (1 : ℂ) + y • Complex.I ≠ 0 →
      0 < a * x ^ 2 + (b + c) * x * y + d * y ^ 2 := fun x y hxy => by
    have := h _ hxy
    rw [hL, Complex.inner] at this
    simp [Complex.mul_re] at this
    linarith [this]
  have ha : 0 < a := by simpa using hq 1 0 (by simp)
  have h4 := hq (-(b + c)) (2 * a) fun e => by
    have := congrArg Complex.im e
    simp at this
    linarith
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ContinuousLinearMap.coe_coe]
  show 0 < a * d - b * c
  nlinarith [sq_nonneg (b - c)]

/-- The radial map of the plane with radius function `g`. -/
def rescaleRadius (g : ℝ → ℝ) (w : ℂ) : ℂ := (g ‖w‖ / ‖w‖) • w

variable {g : ℝ → ℝ} {w : ℂ}

/-- A radial map gives the radius by its function. -/
theorem norm_rescaleRadius (hw : w ≠ 0) (hg : 0 ≤ g ‖w‖) : ‖rescaleRadius g w‖ = g ‖w‖ := by
  rw [rescaleRadius, norm_smul, Real.norm_of_nonneg (div_nonneg hg (norm_nonneg w)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw)]

/-- A radial map fixes the points whose radius the function fixes. -/
theorem rescaleRadius_eq_self (h : g ‖w‖ = ‖w‖) : rescaleRadius g w = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [rescaleRadius]
  · rw [rescaleRadius, h, div_self (norm_ne_zero_iff.2 hw), one_smul]

/-- A radial map with positive increasing function is injective off the centre. -/
theorem injOn_rescaleRadius (hg : StrictMono g) (hpos : ∀ r, 0 < r → 0 < g r) :
    InjOn (rescaleRadius g) {0}ᶜ := fun v (hv : v ≠ 0) w (hw : w ≠ 0) h => by
  have hn := congrArg (‖·‖) h
  simp only [norm_rescaleRadius hv (hpos _ (norm_pos_iff.2 hv)).le,
    norm_rescaleRadius hw (hpos _ (norm_pos_iff.2 hw)).le] at hn
  have hr := hg.injective hn
  rw [rescaleRadius, rescaleRadius, hr] at h
  exact smul_right_injective ℂ (div_ne_zero (hpos _ (norm_pos_iff.2 hw)).ne'
    (norm_ne_zero_iff.2 hw)) h

/-- A radial map with smooth function is smooth off the centre. -/
theorem contDiffAt_rescaleRadius (hg : ContDiff ℝ ∞ g) (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (rescaleRadius g) w :=
  ((hg.contDiffAt.comp w (contDiffAt_norm ℝ hw)).div (contDiffAt_norm ℝ hw)
    (norm_ne_zero_iff.2 hw)).smul contDiffAt_id

/-- Off the centre the differential of a radial map with positive increasing function has
positive quadratic form. -/
theorem inner_fderiv_rescaleRadius_pos (hd : DifferentiableAt ℝ g ‖w‖) (hg : 0 < g ‖w‖)
    (hg' : 0 < deriv g ‖w‖) (hw : w ≠ 0) {v : ℂ} (hv : v ≠ 0) :
    0 < ⟪fderiv ℝ (rescaleRadius g) w v, v⟫_ℝ := by
  set r := ‖w‖
  have hr : 0 < r := norm_pos_iff.2 hw
  have hn : HasFDerivAt (fun z : ℂ => ‖z‖) (r⁻¹ • innerSL ℝ w) w := by
    have h := ((hasStrictFDerivAt_norm_sq w).hasFDerivAt).sqrt (pow_pos hr 2).ne'
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    refine h.congr_fderiv ?_
    ext z
    simp [r]
    field_simp
  have hφ : HasDerivAt (fun t => g t / t) ((deriv g r * r - g r * 1) / r ^ 2) r :=
    hd.hasDerivAt.div (hasDerivAt_id' r) hr.ne'
  have hc : HasFDerivAt (fun z : ℂ => g ‖z‖ / ‖z‖)
      (((deriv g r * r - g r * 1) / r ^ 2) • r⁻¹ • innerSL ℝ w) w :=
    hφ.comp_hasFDerivAt (f := fun z : ℂ => ‖z‖) w hn
  have hf : HasFDerivAt (rescaleRadius g) _ w := hc.smul (hasFDerivAt_id (𝕜 := ℝ) w)
  rw [hf.fderiv]
  rw [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_apply, innerSL_apply_apply, ContinuousLinearMap.id_apply, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [smul_eq_mul]
  have hcs : ⟪w, v⟫_ℝ ^ 2 ≤ r ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow]
    exact sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm w v)) (real_inner_le_norm w v)
  have hv2 : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv) 2
  have key : 0 < g r * (r ^ 2 * ‖v‖ ^ 2 - ⟪w, v⟫_ℝ ^ 2) + deriv g r * r * ⟪w, v⟫_ℝ ^ 2 := by
    rcases hcs.lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos hg (by linarith))
        (mul_nonneg (mul_pos hg' hr).le (sq_nonneg _))
    · rw [h, sub_self, mul_zero, zero_add]
      exact mul_pos (mul_pos hg' hr) (mul_pos (pow_pos hr 2) hv2)
  have : 0 < (g r * (r ^ 2 * ‖v‖ ^ 2 - ⟪w, v⟫_ℝ ^ 2) + deriv g r * r * ⟪w, v⟫_ℝ ^ 2) / r ^ 3 :=
    div_pos key (pow_pos hr 3)
  convert this using 1
  field_simp
  ring

/-- Off the centre a radial map with positive increasing function preserves orientation. -/
theorem det_fderiv_rescaleRadius_pos (hd : DifferentiableAt ℝ g ‖w‖) (hg : 0 < g ‖w‖)
    (hg' : 0 < deriv g ‖w‖) (hw : w ≠ 0) :
    0 < LinearMap.det (fderiv ℝ (rescaleRadius g) w).toLinearMap :=
  det_pos_of_forall_inner_pos _ fun _ hv => inner_fderiv_rescaleRadius_pos hd hg hg' hw hv

end Canon

end

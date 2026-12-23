/-
The parameter of a point along an upper or a lower half circle.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Half turns

A point of the plane off the origin lies on the upper or the lower half circle through it about the
origin, at a parameter from `0`, on the positive real axis, to `1`, on the negative one.

## Main definitions and results

* `StatementNotions.FrontSurgery.halfTurns`: the parameter.
* `StatementNotions.FrontSurgery.norm_mul_exp_halfTurns`: the point of the upper half circle.
-/

open Set
open scoped Real

noncomputable section

namespace StatementNotions.FrontSurgery

/-- The parameter of a point along the half circle through it, from the positive real axis to the
negative one. -/
def halfTurns (z : ℂ) : ℝ :=
  Real.arccos (z.re / ‖z‖) / π

theorem halfTurns_mem (z : ℂ) : halfTurns z ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩

theorem continuousAt_halfTurns {z : ℂ} (hz : z ≠ 0) : ContinuousAt halfTurns z :=
  (Real.continuous_arccos.continuousAt.comp (Complex.continuous_re.continuousAt.div
    continuous_norm.continuousAt (norm_ne_zero_iff.2 hz))).div_const _

theorem re_exp (θ : ℝ) : (Circle.exp θ : ℂ).re = Real.cos θ := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

theorem im_exp (θ : ℝ) : (Circle.exp θ : ℂ).im = Real.sin θ := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

theorem pi_mul_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ π * x ∧ π * x ≤ π :=
  ⟨mul_nonneg Real.pi_pos.le hx.1, mul_le_of_le_one_right Real.pi_pos.le hx.2⟩

theorem halfTurns_of_re {r x : ℝ} (hr : 0 < r) (hx : x ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ = r)
    (h : z.re = r * Real.cos (π * x)) : halfTurns z = x := by
  rw [halfTurns, hz, h, mul_div_cancel_left₀ _ hr.ne',
    Real.arccos_cos (pi_mul_mem hx).1 (pi_mul_mem hx).2, mul_div_cancel_left₀ _ Real.pi_ne_zero]

theorem norm_mul_exp {r : ℝ} (hr : 0 < r) (θ : ℝ) : ‖(r : ℂ) * Circle.exp θ‖ = r := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]

/-- The parameter along the upper half circle. -/
theorem halfTurns_mul_exp {r x : ℝ} (hr : 0 < r) (hx : x ∈ Icc (0 : ℝ) 1) :
    halfTurns (r * Circle.exp (π * x)) = x :=
  halfTurns_of_re hr hx (norm_mul_exp hr _) (by rw [Complex.re_ofReal_mul, re_exp])

/-- The parameter along the lower half circle. -/
theorem halfTurns_mul_exp_neg {r x : ℝ} (hr : 0 < r) (hx : x ∈ Icc (0 : ℝ) 1) :
    halfTurns (r * Circle.exp (-(π * x))) = x :=
  halfTurns_of_re hr hx (norm_mul_exp hr _) (by
    rw [Complex.re_ofReal_mul, re_exp, Real.cos_neg])

theorem abs_re_div_le (z : ℂ) : -1 ≤ z.re / ‖z‖ ∧ z.re / ‖z‖ ≤ 1 := by
  rw [← abs_le, abs_div, abs_norm]
  exact div_le_one_of_le₀ (Complex.abs_re_le_norm z) (norm_nonneg z)

theorem norm_mul_cos_halfTurns (z : ℂ) : ‖z‖ * Real.cos (π * halfTurns z) = z.re := by
  rw [halfTurns, mul_div_cancel₀ _ Real.pi_ne_zero,
    Real.cos_arccos (abs_re_div_le z).1 (abs_re_div_le z).2]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · exact mul_div_cancel₀ _ (norm_ne_zero_iff.2 hz)

theorem norm_mul_sin_halfTurns (z : ℂ) : ‖z‖ * Real.sin (π * halfTurns z) = |z.im| := by
  have h0 : 0 ≤ ‖z‖ * Real.sin (π * halfTurns z) := mul_nonneg (norm_nonneg z)
    (Real.sin_nonneg_of_nonneg_of_le_pi (pi_mul_mem (halfTurns_mem z)).1
      (pi_mul_mem (halfTurns_mem z)).2)
  rw [← abs_of_nonneg h0, ← sq_eq_sq_iff_abs_eq_abs, mul_pow, Real.sin_sq, mul_sub, mul_one,
    ← mul_pow, norm_mul_cos_halfTurns, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- A point of the upper half plane by its parameter. -/
theorem norm_mul_exp_halfTurns {z : ℂ} (hz : 0 ≤ z.im) :
    (‖z‖ : ℂ) * Circle.exp (π * halfTurns z) = z :=
  Complex.ext (by rw [Complex.re_ofReal_mul, re_exp, norm_mul_cos_halfTurns])
    (by rw [Complex.im_ofReal_mul, im_exp, norm_mul_sin_halfTurns, abs_of_nonneg hz])

/-- A point of the lower half plane by its parameter. -/
theorem norm_mul_exp_neg_halfTurns {z : ℂ} (hz : z.im ≤ 0) :
    (‖z‖ : ℂ) * Circle.exp (-(π * halfTurns z)) = z :=
  Complex.ext (by rw [Complex.re_ofReal_mul, re_exp, Real.cos_neg, norm_mul_cos_halfTurns])
    (by rw [Complex.im_ofReal_mul, im_exp, Real.sin_neg, mul_neg, norm_mul_sin_halfTurns,
      abs_of_nonpos hz, neg_neg])

/-- The ends of the half circles lie on the real axis. -/
theorem halfTurns_end_iff {z : ℂ} (hz : z ≠ 0) : halfTurns z = 0 ∨ halfTurns z = 1 ↔ z.im = 0 := by
  have h := norm_mul_sin_halfTurns z
  constructor
  · rintro (e | e) <;> simpa [e, eq_comm] using h
  · intro h0
    rw [h0, abs_zero, mul_eq_zero, or_iff_right (norm_ne_zero_iff.2 hz)] at h
    by_contra hc
    push Not at hc
    have hm := halfTurns_mem z
    exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (lt_of_le_of_ne hm.1 hc.1.symm))
      (mul_lt_of_lt_one_right Real.pi_pos (lt_of_le_of_ne hm.2 hc.2))).ne' h

end StatementNotions.FrontSurgery

end

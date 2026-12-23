/-
The integral of `exp (-(a ^ 2 x ^ 2 + b ^ 2 / x ^ 2))` over the half-line.
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# A Gaussian integral with a reciprocal square

For positive `a` and `b` the substitutions `z = a x - b / x` and `x ↦ b / (a x)` give
`∫ (b / x ^ 2) exp (-(a ^ 2 x ^ 2 + b ^ 2 / x ^ 2)) = √π / 2 exp (-2 a b)` over `x > 0`.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.integral_glasser`
-/

open MeasureTheory Set Real

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {a b : ℝ}

/-- The substitution `x ↦ b / (a x)` takes the half-line onto itself. -/
theorem image_div_Ioi (ha : 0 < a) (hb : 0 < b) : (fun x => b / (a * x)) '' Ioi 0 = Ioi 0 := by
  refine Subset.antisymm ?_ fun y (hy : 0 < y) =>
    ⟨b / (a * y), by simp only [mem_Ioi]; positivity, ?_⟩
  · rintro _ ⟨x, hx : 0 < x, rfl⟩
    simp only [mem_Ioi]
    positivity
  · field_simp

/-- The substitution `z = a x - b / x` takes the half-line onto the line. -/
theorem image_sub_div_Ioi (ha : 0 < a) (hb : 0 < b) :
    (fun x => a * x - b / x) '' Ioi 0 = univ := by
  refine eq_univ_of_forall fun z => ⟨(z + √(z ^ 2 + 4 * a * b)) / (2 * a), ?_, ?_⟩
  · have h : |z| < √(z ^ 2 + 4 * a * b) :=
      Real.lt_sqrt (abs_nonneg _) |>.2 (by rw [sq_abs]; nlinarith [mul_pos ha hb])
    simp only [mem_Ioi]
    exact div_pos (by linarith [(abs_lt.1 h).1]) (by positivity)
  · have hs : √(z ^ 2 + 4 * a * b) ^ 2 = z ^ 2 + 4 * a * b := Real.sq_sqrt (by positivity)
    have h : |z| < √(z ^ 2 + 4 * a * b) :=
      Real.lt_sqrt (abs_nonneg _) |>.2 (by rw [sq_abs]; nlinarith [mul_pos ha hb])
    have hpos : 0 < z + √(z ^ 2 + 4 * a * b) := by linarith [(abs_lt.1 h).1]
    set x := (z + √(z ^ 2 + 4 * a * b)) / (2 * a) with hxdef
    have hx : 0 < x := div_pos hpos (by positivity)
    have h2 : 2 * a * x = z + √(z ^ 2 + 4 * a * b) := by
      rw [hxdef]
      field_simp
    have h3 : (2 * a * x - z) ^ 2 = z ^ 2 + 4 * a * b := by rw [h2, add_sub_cancel_left, hs]
    have h4 : (a * x ^ 2 - b - z * x) * (4 * a) = 0 := by linear_combination h3
    have h5 : a * x ^ 2 - b - z * x = 0 :=
      (mul_eq_zero.1 h4).resolve_right (by positivity)
    field_simp
    linear_combination h5

/-- The square of `a x - b / x` written out. -/
theorem exp_neg_sq_sub_div {x : ℝ} (hx : 0 < x) :
    exp (-(a * x - b / x) ^ 2) =
      exp (2 * a * b) * exp (-(a ^ 2 * x ^ 2 + b ^ 2 / x ^ 2)) := by
  rw [← exp_add]
  congr 1
  field_simp
  ring

/-- `exp (-(a x - b / x) ^ 2)` is integrable on the half-line. -/
theorem integrableOn_exp_neg_sq_sub_div (ha : 0 < a) :
    IntegrableOn (fun x => exp (-(a * x - b / x) ^ 2)) (Ioi 0) := by
  have h := ((integrable_exp_neg_mul_sq (show 0 < a ^ 2 by positivity)).const_mul
    (exp (2 * a * b))).integrableOn (s := Ioi (0 : ℝ))
  refine h.mono' (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 0 < x) => ?_)
  rw [norm_of_nonneg (exp_nonneg _), exp_neg_sq_sub_div hx]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (exp_nonneg _)
  have : 0 ≤ b ^ 2 / x ^ 2 := by positivity
  linarith

/-- The integral of `exp (-(a ^ 2 x ^ 2 + b ^ 2 / x ^ 2))` against `b / x ^ 2`. -/
theorem integral_glasser (ha : 0 < a) (hb : 0 < b) :
    ∫ x in Ioi 0, b / x ^ 2 * exp (-(a ^ 2 * x ^ 2 + b ^ 2 / x ^ 2)) =
      √π / 2 * exp (-(2 * (a * b))) := by
  set g : ℝ → ℝ := fun x => exp (-(a * x - b / x) ^ 2) with hg
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x => b / (a * x)) (-(b / (a * x ^ 2)))
      (Ioi 0) x := fun x (hx : 0 < x) => by
    have h := (((hasDerivAt_id x).const_mul a).inv (mul_ne_zero ha.ne' hx.ne')).const_mul b
    simp only [Pi.inv_apply, id_eq, ← div_eq_mul_inv] at h
    refine (h.congr_deriv ?_).hasDerivWithinAt
    field_simp
  have hi : InjOn (fun x => b / (a * x)) (Ioi 0) := fun x (hx : 0 < x) y (hy : 0 < y) h => by
    field_simp at h
    exact h.symm
  have hflip : ∀ x ∈ Ioi (0 : ℝ), |-(b / (a * x ^ 2))| • g (b / (a * x)) =
      b / (a * x ^ 2) * g x := fun x (hx : 0 < x) => by
    rw [abs_neg, abs_of_pos (by positivity), smul_eq_mul, hg]
    refine congrArg (fun z => b / (a * x ^ 2) * exp (-z)) ?_
    field_simp
    ring
  have hint : IntegrableOn g (Ioi 0) := integrableOn_exp_neg_sq_sub_div ha
  have hint' : IntegrableOn (fun x => b / (a * x ^ 2) * g x) (Ioi 0) :=
    ((integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hi g).1
      ((image_div_Ioi ha hb).symm ▸ hint)).congr_fun hflip measurableSet_Ioi
  have hsame : ∫ x in Ioi 0, g x = ∫ x in Ioi 0, b / (a * x ^ 2) * g x := by
    have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi g
    rw [image_div_Ioi ha hb] at h
    rw [h, setIntegral_congr_fun measurableSet_Ioi hflip]
  have htotal : ∫ x in Ioi 0, (a * g x + a * (b / (a * x ^ 2) * g x)) = √π := by
    have hd' : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x => a * x - b / x) (a + b / x ^ 2)
        (Ioi 0) x := fun x (hx : 0 < x) => by
      have h := ((hasDerivAt_id x).const_mul a).sub ((hasDerivAt_inv hx.ne').const_mul b)
      simp only [id_eq, ← div_eq_mul_inv] at h
      refine (h.congr_deriv ?_).hasDerivWithinAt
      field_simp
      ring
    have hi' : InjOn (fun x => a * x - b / x) (Ioi 0) := fun x (hx : 0 < x) y (hy : 0 < y) h => by
      have h' : a * x - b / x = a * y - b / y := h
      field_simp at h'
      have : (x - y) * (a * (x * y) + b) = 0 := by linear_combination h'
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (by positivity))
    have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd' hi'
      fun z => exp (-1 * z ^ 2)
    rw [image_sub_div_Ioi ha hb, Measure.restrict_univ, integral_gaussian] at h
    rw [show √π = √(π / 1) by rw [div_one], h]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
    rw [abs_of_pos (by positivity), smul_eq_mul, neg_one_mul, hg]
    field_simp
  rw [integral_add (hint.const_mul a) (hint'.const_mul a), integral_const_mul, integral_const_mul,
    hsame] at htotal
  have hval : ∫ x in Ioi 0, b / x ^ 2 * exp (-(a ^ 2 * x ^ 2 + b ^ 2 / x ^ 2)) =
      exp (-(2 * (a * b))) * (a * ∫ x in Ioi 0, b / (a * x ^ 2) * g x) := by
    rw [← mul_assoc, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
    rw [hg]
    simp only [exp_neg_sq_sub_div hx]
    rw [show exp (-(2 * (a * b))) * a *
        (b / (a * x ^ 2) * (exp (2 * a * b) * exp (-(a ^ 2 * x ^ 2 + b ^ 2 / x ^ 2)))) =
      exp (-(2 * (a * b))) * exp (2 * a * b) *
        (a * (b / (a * x ^ 2))) * exp (-(a ^ 2 * x ^ 2 + b ^ 2 / x ^ 2)) by ring,
      ← exp_add, show -(2 * (a * b)) + 2 * a * b = 0 by ring, exp_zero]
    field_simp
  rw [hval]
  linear_combination (exp (-(2 * (a * b))) / 2) * htotal

end QuantisationTheory.BVBFV.CrossPropagator

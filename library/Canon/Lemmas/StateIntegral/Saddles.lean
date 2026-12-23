/-
The roots of `g = 1` and their lifts to a band.
-/
import Canon.Lemmas.StateIntegral.Summand
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The saddles of a state integral

For `0 < A < B` the equation `g(z) = 1` has finitely many solutions, none of them real and
negative, and all of them simple.  Their lifts `w` with `exp (2πsw) = z` to a band
`0 < s Im w - h < 1` are finite in number.

## Main results

* `StateIntegral.finite_gluingFunction_eq_one`, `StateIntegral.finite_saddles`: finiteness.
* `StateIntegral.gluingFunction_ne_one_of_neg`: no negative real solution, so no saddle on the
  line `s Im w = -1/2`.
* `StateIntegral.saddle_denom_ne_zero`, `StateIntegral.hasDerivAt_gluingFunction_exp`: simplicity.
-/

noncomputable section

open Complex

namespace StateIntegral

variable {A B : ℕ} {z : ℂ} {s h : ℝ}

/-- The equation `g = 1` forces `z ≠ 1`. -/
theorem ne_one_of_gluingFunction_eq_one (hB : 0 < B) (h1 : gluingFunction A B z = 1) : z ≠ 1 := by
  rintro rfl
  simp [gluingFunction, zero_pow hB.ne'] at h1

/-- The equation `g = 1` forces `z ≠ 0`. -/
theorem ne_zero_of_gluingFunction_eq_one (hA : 0 < A) (h1 : gluingFunction A B z = 1) :
    z ≠ 0 := by
  rintro rfl
  simp [gluingFunction_zero hA] at h1

/-- The equation `g = 1` in cleared form. -/
theorem pow_eq_of_gluingFunction_eq_one (hB : 0 < B) (h1 : gluingFunction A B z = 1) :
    (-z) ^ A = (1 - z) ^ B := by
  have := sub_ne_zero.2 (ne_one_of_gluingFunction_eq_one hB h1).symm
  rwa [gluingFunction, div_eq_one_iff_eq (pow_ne_zero _ this)] at h1

/-- The equation `g = 1` has finitely many solutions. -/
theorem finite_gluingFunction_eq_one (hA : 0 < A) (hAB : A < B) :
    {z : ℂ | gluingFunction A B z = 1}.Finite := by
  let p : Polynomial ℂ := (1 - Polynomial.X) ^ B - (-Polynomial.X) ^ A
  have hp : p ≠ 0 := fun h => by
    have := congrArg (Polynomial.eval (0 : ℂ)) h
    simp [p, zero_pow hA.ne'] at this
  refine (Polynomial.finite_setOfPred_isRoot hp).subset fun z hz => ?_
  simp [p, pow_eq_of_gluingFunction_eq_one (hA.trans hAB) hz]

/-- The equation `g = 1` has no negative real solution. -/
theorem gluingFunction_ne_one_of_neg (hA : 0 < A) (hAB : A < B) {r : ℝ} (hr : 0 < r) :
    gluingFunction A B (-(r : ℂ)) ≠ 1 := by
  intro h1
  have h2 := pow_eq_of_gluingFunction_eq_one (hA.trans hAB) h1
  rw [neg_neg, sub_neg_eq_add] at h2
  have h3 : r ^ A = (1 + r) ^ B := by exact_mod_cast h2
  have h4 : r ^ A < (1 + r) ^ A := pow_lt_pow_left₀ (by linarith) hr.le hA.ne'
  have h5 : (1 + r) ^ A ≤ (1 + r) ^ B := pow_le_pow_right₀ (by linarith) hAB.le
  linarith

/-- On the line `s Im w = -1/2` the value of `g` is never `1`. -/
theorem gluingFunction_ne_one_of_im_eq (hA : 0 < A) (hAB : A < B) {w : ℂ}
    (hw : s * w.im = -(1 / 2)) : gluingFunction A B (exp (2 * Real.pi * s * w)) ≠ 1 := by
  have e : 2 * (Real.pi : ℂ) * s * w =
      ((2 * Real.pi * (s * w.re) : ℝ) : ℂ) + ((-Real.pi : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
    · ring
    · linear_combination (2 * Real.pi) * hw
  rw [e, exp_add, ← ofReal_exp, ofReal_neg, neg_mul, exp_neg, exp_pi_mul_I, inv_neg, inv_one,
    mul_neg, mul_one]
  exact gluingFunction_ne_one_of_neg hA hAB (Real.exp_pos _)

/-- The denominator `A + B z / (1 - z)` of the evaluation does not vanish at a solution. -/
theorem saddle_denom_ne_zero (hA : 0 < A) (hAB : A < B) (h1 : gluingFunction A B z = 1) :
    (A : ℂ) + B * z / (1 - z) ≠ 0 := by
  intro h0
  have hz := sub_ne_zero.2 (ne_one_of_gluingFunction_eq_one (hA.trans hAB) h1).symm
  rw [div_eq_mul_inv] at h0
  have hBA : (0 : ℝ) < (B : ℝ) - A := sub_pos.2 (by exact_mod_cast hAB)
  have hne : ((B : ℂ) - A) ≠ 0 := by
    rw [show (B : ℂ) - A = (((B : ℝ) - A : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_ne_zero.2 hBA.ne'
  have e : z = -(((A : ℝ) / ((B : ℝ) - A) : ℝ) : ℂ) := by
    push_cast
    field_simp at h0 ⊢
    linear_combination h0
  exact gluingFunction_ne_one_of_neg hA hAB (div_pos (by exact_mod_cast hA) hBA) (e ▸ h1)

/-- The derivative of the gluing function off `0` and `1`. -/
theorem hasDerivAt_gluingFunction (hz : z ≠ 0) (hz1 : z ≠ 1) :
    HasDerivAt (gluingFunction A B) (gluingFunction A B z * (A / z + B / (1 - z))) z := by
  have h1 := (hasDerivAt_neg z).fun_pow A
  have h2 := ((hasDerivAt_id z).const_sub 1).fun_pow B
  have hne : (1 - z) ≠ 0 := sub_ne_zero.2 hz1.symm
  refine (h1.fun_div h2 (pow_ne_zero _ hne)).congr_deriv ?_
  rcases A with _ | A <;> rcases B with _ | B <;>
    simp only [gluingFunction, id, Nat.cast_zero, Nat.add_sub_cancel, pow_zero, pow_succ] <;>
    field_simp <;> ring

/-- The derivative of `w ↦ g (exp (2πsw))`. -/
theorem hasDerivAt_gluingFunction_exp {w : ℂ} (hw : exp (2 * Real.pi * s * w) ≠ 1) :
    HasDerivAt (fun v : ℂ => gluingFunction A B (exp (2 * Real.pi * s * v)))
      (gluingFunction A B (exp (2 * Real.pi * s * w)) * (2 * Real.pi * s) *
        ((A : ℂ) + B * exp (2 * Real.pi * s * w) / (1 - exp (2 * Real.pi * s * w)))) w := by
  have h1 : HasDerivAt (fun v : ℂ => exp (2 * Real.pi * s * v))
      (exp (2 * Real.pi * s * w) * (2 * Real.pi * s)) w := by
    simpa using ((hasDerivAt_id w).const_mul (2 * Real.pi * s : ℂ)).cexp
  refine ((hasDerivAt_gluingFunction (exp_ne_zero _) hw).comp w h1).congr_deriv ?_
  have := exp_ne_zero (2 * Real.pi * s * w)
  field_simp

/-- The exponential map is injective on a band of height less than `1 / s`. -/
theorem eq_of_exp_eq_of_abs_im_lt (hs : s ≠ 0) {v w : ℂ}
    (he : exp (2 * Real.pi * s * v) = exp (2 * Real.pi * s * w))
    (hvw : |s * v.im - s * w.im| < 1) : v = w := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 he
  have him := congrArg im hn
  simp at him
  have hn1 : s * v.im - s * w.im = n := by
    have : (2 * Real.pi) * (s * v.im - s * w.im) = 2 * Real.pi * n := by linarith
    exact mul_left_cancel₀ (by positivity) this
  rw [hn1] at hvw
  have hn0 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hvw)
  rw [hn0] at hn
  simp only [Int.cast_zero, zero_mul, add_zero] at hn
  refine mul_left_cancel₀ ?_ hn
  simpa [Real.pi_ne_zero] using hs

/-- The saddles in a band are finitely many. -/
theorem finite_saddles (hA : 0 < A) (hAB : A < B) (hs : s ≠ 0) : (saddles A B s h).Finite := by
  refine Set.Finite.of_finite_image (f := fun w : ℂ => exp (2 * Real.pi * s * w))
    ((finite_gluingFunction_eq_one hA hAB).subset ?_) ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact hw.1
  · intro v hv w hw he
    refine eq_of_exp_eq_of_abs_im_lt hs he (abs_lt.2 ⟨?_, ?_⟩) <;>
      linarith [hv.2.1, hv.2.2, hw.2.1, hw.2.2]

end StateIntegral

/-
The cyclic quantum dilogarithm as an analytic function.
-/
import Canon.Lemmas.SpineCalculus.Dilogarithm.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The cyclic dilogarithm near the origin

Inside the unit disc every factor `1 - x ζ ^ j` has positive real part, so the function `g` is
holomorphic there. The function `h` takes the value `0` at the origin for `N > 2`.

## Main results

* `SpineCalculus.Dilogarithm.differentiableOn_dilogG`: `g` is holomorphic in the unit disc.
* `SpineCalculus.Dilogarithm.dilogH_zero`: the value at the origin.
-/

noncomputable section

open QuantumHyperbolic

namespace SpineCalculus.Dilogarithm

variable {N : ℕ} [NeZero N]

/-- The function `g` is holomorphic in the open unit disc. -/
theorem differentiableOn_dilogG : DifferentiableOn ℂ (dilogG N) (Metric.ball 0 1) := by
  unfold dilogG
  refine DifferentiableOn.fun_finsetProd fun j _ =>
    DifferentiableOn.cpow (by fun_prop) (by fun_prop) fun x hx => Or.inl ?_
  have h1 : ‖x * ZMod.stdAddChar (j : ZMod N)‖ < 1 := by
    rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
    simpa using hx
  have h2 := Complex.re_le_norm (x * ZMod.stdAddChar (j : ZMod N))
  simp only [Complex.sub_re, Complex.one_re]
  linarith

/-- The function `h` is `0` at the origin for `N > 2`. -/
theorem dilogH_zero (hN : 2 < N) : dilogH N 0 = 0 := by
  rw [dilogH, zero_zpow _ (by omega), zero_mul, zero_div]

end SpineCalculus.Dilogarithm

/-
The points of the circle by the tangents of their half angles.
-/
import Canon.Lemmas.FundamentalGroup.PuncturedTorus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Half angles

`Circle.ofTan x` is the point of the circle whose half angle has the tangent `x`.

## Main results

* `ComparisonTheorems.Walker.ofTan_eq_exp`: it is the exponential of twice the arctangent.
* `ComparisonTheorems.Walker.ofTan_injective`: it determines `x`.
-/

namespace ComparisonTheorems.Walker

/-- The point with a given tangent of the half angle. -/
theorem ofTan_eq_exp (x : ℝ) : Circle.ofTan x = Circle.exp (2 * Real.arctan x) := by
  have h : (0 : ℝ) < 1 + x ^ 2 := by positivity
  refine Circle.ext (Complex.ext ?_ ?_)
  · rw [Circle.re_exp, Circle.re_ofTan, Real.cos_two_mul, Real.cos_sq_arctan]
    field_simp
    ring
  · rw [Circle.im_exp, Circle.im_ofTan, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have h' : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt h.le
    field_simp
    rw [h']

/-- The tangent of the half angle determines a point. -/
theorem ofTan_injective : Function.Injective Circle.ofTan := by
  have h : ∀ x : ℝ, x = Circle.tanHalf (Circle.ofTan x) := fun x => by
    have h1 : 1 + x ^ 2 ≠ 0 := by positivity
    rw [Circle.tanHalf, Circle.re_ofTan, Circle.im_ofTan]
    field_simp
    ring
  intro x y hxy
  rw [h x, h y, hxy]

end ComparisonTheorems.Walker

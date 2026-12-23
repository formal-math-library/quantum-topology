import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Setoid.Basic

/-!
# The angle of a point of the unit circle as a fraction of a full turn

A point of the unit circle written as `exp (2 π i t)` stands at the fraction `t` of a full turn,
counted from `1` in the positive sense and taken in `[0, 1)`.  Polygon models of surfaces read the
side of the polygon on which a boundary point of the disc lies off this fraction.
-/

/-- Two points have the same class in the quotient by the kernel of a function iff the function
takes the same value at them. -/
@[simp]
theorem Setoid.mk_ker_eq_mk_ker_iff {α β : Type*} {f : α → β} {x y : α} :
    Quotient.mk (Setoid.ker f) x = Quotient.mk (Setoid.ker f) y ↔ f x = f y :=
  Quotient.eq

namespace Surface

open Real

/-- The points `exp (i θ)` of the unit circle lie in the closed unit disc. -/
theorem circleExp_mem_closedBall (θ : ℝ) :
    ((Circle.exp θ : Circle) : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.2 (Circle.norm_coe _).le

/-- The principal argument of `exp (2 π i t)`, which lies in `(-π, π]`, through the fractional
part: it is `2 π (1/2 - {1/2 - t})`. -/
theorem arg_circleExp_two_pi_mul (t : ℝ) :
    Complex.arg (Circle.exp (2 * π * t)) = 2 * (1 / 2 - Int.fract (1 / 2 - t)) * π := by
  have hpi := Real.pi_pos
  have hs0 : 0 ≤ Int.fract (1 / 2 - t) := Int.fract_nonneg _
  have hs1 : Int.fract (1 / 2 - t) < 1 := Int.fract_lt_one _
  have hexp : Circle.exp (2 * π * t) =
      Circle.exp (2 * (1 / 2 - Int.fract (1 / 2 - t)) * π) :=
    Circle.exp_eq_exp.2 ⟨-⌊1 / 2 - t⌋, by rw [Int.fract]; push_cast; ring⟩
  rw [hexp, Circle.arg_exp (by nlinarith) (by nlinarith)]

/-- The principal argument of `exp (2 π i t)`, divided by `2 π`, has the same fractional part as
`t`: the point stands at the fraction `t` of a full turn. -/
theorem fract_arg_circleExp (t : ℝ) :
    Int.fract (Complex.arg (Circle.exp (2 * π * t)) / (2 * π)) = Int.fract t := by
  have hpi := Real.pi_pos
  rw [arg_circleExp_two_pi_mul,
    show 2 * (1 / 2 - Int.fract (1 / 2 - t)) * π / (2 * π) = t + (⌊1 / 2 - t⌋ : ℝ) by
      rw [Int.fract]
      field_simp
      ring,
    Int.fract_add_intCast]

/-- On the polygon with `4 g` sides inscribed in the unit circle, the boundary point
`exp (2 π i u / (4 g))` with `0 ≤ u < 4 g` has the side parameter `u`: four times `g` times its
fraction of a full turn. -/
theorem polygonParam_circleExp {g : ℕ} (hg : 0 < g) {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 4 * g) :
    4 * (g : ℝ) * Int.fract (Complex.arg (Circle.exp (2 * π * (u / (4 * g)))) / (2 * π)) = u := by
  have hg' : (0 : ℝ) < 4 * g := by positivity
  rw [fract_arg_circleExp, Int.fract_eq_self.2 ⟨div_nonneg h0 hg'.le, (div_lt_one hg').2 h1⟩]
  field_simp

end Surface

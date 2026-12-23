import Canon.Other.Proofs.Knot.KnotType
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Data.Int.Order.Units

/-!
# Singular knots

A singular knot is a closed curve in space which is embedded apart from finitely many transverse
double points. Each double point can be resolved into a positive or a negative crossing by a small
perturbation.
-/

noncomputable section

open scoped ContDiff
open Function

namespace Canon

/-- The determinant of the three vectors `u`, `v`, `w` of `ℝ³`, in this order. -/
def tripleProduct (u v w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (Matrix.of ![u.ofLp, v.ofLp, w.ofLp]).det

/-- An oriented singular knot: a smooth closed curve in `ℝ³` with nowhere vanishing velocity whose
only self-intersections are finitely many double points, each the image of two parameters of the
circle at which the velocities are linearly independent.

-/
structure SingularKnot where
  /-- The curve. -/
  toFun : ℝ → EuclideanSpace ℝ (Fin 3)
  smooth : ContDiff ℝ ∞ toFun
  periodic : Periodic toFun 1
  deriv_ne_zero : ∀ t, deriv toFun t ≠ 0
  eq_or_eq : ∀ r s t, toFun r = toFun s → toFun r = toFun t →
    (r : UnitAddCircle) = s ∨ (r : UnitAddCircle) = t ∨ (s : UnitAddCircle) = t
  transverse : ∀ s t, toFun s = toFun t → (s : UnitAddCircle) ≠ t →
    LinearIndependent ℝ ![deriv toFun s, deriv toFun t]
  finite_doublePoints :
    {p | ∃ s t : ℝ, (s : UnitAddCircle) ≠ t ∧ toFun s = p ∧ toFun t = p}.Finite

namespace SingularKnot

/-- The double points of a singular knot: the points of space which are the image of two
parameters that differ modulo the period.
-/
def doublePoints (S : SingularKnot) : Finset (EuclideanSpace ℝ (Fin 3)) :=
  S.finite_doublePoints.toFinset

/-- The number of double points of a singular knot. -/
def numDoublePoints (S : SingularKnot) : ℕ := S.doublePoints.card

/-- `H` is a resolving family of `S` for the signs `ε`: a smooth family of closed curves that
starts at `S`, consists of knots at the times in `(0, 1]`, and moves the two branches through each
double point `p` apart, at first order, so that they form a crossing of sign `ε p`.

-/
def IsResolvingFamily (S : SingularKnot) (ε : S.doublePoints → ℤˣ)
    (H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContDiff ℝ ∞ (uncurry H) ∧ H 0 = S.toFun ∧
    (∀ u ∈ Set.Ioc (0 : ℝ) 1, ∃ K : Knot, K.curve = H u) ∧
    ∀ (p : S.doublePoints) (s t : ℝ), S.toFun s = p → S.toFun t = p → (s : UnitAddCircle) ≠ t →
      0 < ((ε p : ℤ) : ℝ) * tripleProduct (deriv S.toFun s) (deriv S.toFun t)
        (deriv (fun u => H u s - H u t) 0)

/-- `S.IsResolution ε k` says that the knot type `k` is the result of resolving every double point
`p` of `S` into a crossing of sign `ε p`: a resolving family for `ε` ends at a knot of type `k`.

-/
def IsResolution (S : SingularKnot) (ε : S.doublePoints → ℤˣ) (k : KnotType) : Prop :=
  ∃ H, S.IsResolvingFamily ε H ∧ ∃ K : Knot, K.curve = H 1 ∧ K.type = k

open scoped Classical in
/-- The alternating sum over all choices of signs at the double points: the signs `ε` contribute
the value of `v` at the knot type `K ε`, times the product of the signs. When each `K ε` is a
resolution for `ε` this is the value at `S` of `vassilievExtension`. -/
def resolutionSum {A : Type*} [AddCommGroup A] (S : SingularKnot)
    (K : (S.doublePoints → ℤˣ) → KnotType) (v : KnotType → A) : A :=
  ∑ ε : S.doublePoints → ℤˣ, ((∏ p, ε p : ℤˣ) : ℤ) • v (K ε)

end SingularKnot

end Canon

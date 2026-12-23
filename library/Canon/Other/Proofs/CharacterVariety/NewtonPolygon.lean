import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.RingTheory.Int.Basic

/-!
# Newton polygons of polynomials in two variables

The exponents of a polynomial in two variables, their convex hull, its sides and their slopes.
-/

noncomputable section

open Polynomial

namespace Canon.CharacterVariety

/-- The support of a polynomial `F(x, y)` in two variables, `x` the outer one: the pairs `(a, b)`
of exponents of the monomials `x ^ a y ^ b` with a nonzero coefficient.

-/
def exponentSupport {R : Type*} [Semiring R] (p : R[X][X]) : Set (ℤ × ℤ) :=
  {e | ∃ i j : ℕ, e = ((i : ℤ), (j : ℤ)) ∧ (p.coeff i).coeff j ≠ 0}

/-- A lattice point as a point of the real plane. -/
def realPoint (e : ℤ × ℤ) : ℝ × ℝ :=
  ((e.1 : ℝ), (e.2 : ℝ))

/-- The Newton polygon of a set of exponent pairs: their convex hull in the plane.
-/
def newtonPolygon (s : Set (ℤ × ℤ)) : Set (ℝ × ℝ) :=
  convexHull ℝ (realPoint '' s)

/-- The segment between two exponent pairs is a side of the Newton polygon: it is non-degenerate
and exposed, that is, where some linear functional is largest on the polygon.

-/
def IsNewtonSide (s : Set (ℤ × ℤ)) (a b : ℤ × ℤ) : Prop :=
  a ∈ s ∧ b ∈ s ∧ a ≠ b ∧
    IsExposed ℝ (newtonPolygon s) (segment ℝ (realPoint a) (realPoint b))

/-- The direction from `a` to `b` has slope `p / q`, second coordinate over first, for coprime
`p` and `q`; the slope is infinite when `q = 0`.

-/
def HasSlope (a b : ℤ × ℤ) (p q : ℤ) : Prop :=
  a ≠ b ∧ IsCoprime p q ∧ q * (b.2 - a.2) = p * (b.1 - a.1)

end Canon.CharacterVariety

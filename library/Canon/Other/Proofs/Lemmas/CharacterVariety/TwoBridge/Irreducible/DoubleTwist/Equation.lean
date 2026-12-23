import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The equation of the non-abelian curve of a double twist knot

A band of `k` half twists turns the trace `t` of a loop around it into the ratio of two
consecutive members of a Chebyshev sequence. For the double twist knot `J(k, l)` the non-abelian
characters are the pairs of traces at which the ratios of the two bands agree.

## Main definitions

* `Canon.CharacterVariety.DoubleTwist.twistTop`, `twistBottom`, `twistEquation`
-/

noncomputable section

open Polynomial
open Polynomial.Chebyshev (S)

namespace Canon.CharacterVariety.DoubleTwist

/-- The numerator of the ratio of a band of `k` half twists: with `t = z + 1 / z` it is
`(z ^ (k + 1) + 1) / (z ^ (k / 2) * (z + 1))` for even `k`. -/
def twistTop (R : Type*) [CommRing R] (k : ℤ) : R[X] :=
  if Even k then S R (k / 2) - S R (k / 2 - 1) else S R (k / 2)

/-- The denominator of the ratio of a band of `k` half twists. -/
def twistBottom (R : Type*) [CommRing R] (k : ℤ) : R[X] :=
  if Even k then S R (k / 2 - 1) - S R (k / 2 - 2) else S R (k / 2 - 1)

theorem twistTop_two_mul (R : Type*) [CommRing R] (a : ℤ) :
    twistTop R (2 * a) = S R a - S R (a - 1) ∧
      twistBottom R (2 * a) = S R (a - 1) - S R (a - 2) := by
  simp [twistTop, twistBottom]

theorem twistTop_two_mul_add_one (R : Type*) [CommRing R] (a : ℤ) :
    twistTop R (2 * a + 1) = S R a ∧ twistBottom R (2 * a + 1) = S R (a - 1) := by
  have h : ¬Even (2 * a + 1) := Int.not_even_two_mul_add_one a
  have h' : (2 * a + 1) / 2 = a := by omega
  simp [twistTop, twistBottom, h, h']

/-- The equality of the two ratios, with the trace at the band of `k` half twists as the outer
variable and the trace at that of `l` as the inner one. -/
def twistEquation (k l : ℤ) : ℂ[X][X] :=
  C (twistTop ℂ l) * (twistBottom ℂ k).map C - C (twistBottom ℂ l) * (twistTop ℂ k).map C

end Canon.CharacterVariety.DoubleTwist

end

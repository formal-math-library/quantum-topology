import Canon.NumberTheory.EllipticCurve.Weierstrass.Elementary
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import Mathlib.Computability.RE

open Polynomial
open scoped Polynomial.Bivariate

noncomputable section

/-- A rational number `n` is a *congruent number* if it is nonzero and `±n` is the area of a
right triangle with rational sides: there are `a b c : ℚ` with `a² + b² = c²` and `ab/2 = n`.
The signs of `a` and `b` are free, so the area `|ab|/2` is `±n`. As in the source, `0` is
excluded; otherwise the degenerate triangle `a = 0` would make it congruent.
See more: stein-ent, Definition 6.5.6 (Congruent Number).
Catalogue: nt-def-congruent-number. -/
def IsCongruentNumber (n : ℚ) : Prop :=
  n ≠ 0 ∧ ∃ a b c : ℚ, a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = n

/-- The congruent number problem as an algorithmic decision problem: the proposition that some
algorithm, given a rational number `n`, decides whether `n` is a congruent number. A rational is
given by a code `(p, m, q) : ℕ × ℕ × ℕ` standing for `(p − m)/q` (every rational has a code;
`q = 0` codes `0`), and an algorithm is a computable decision procedure (`ComputablePred`). The
explicit code is used because Mathlib's only `Primcodable ℚ`, `Primcodable.ofDenumerable` (from
`Rat.instDenumerable`), codes `ℚ` through `Denumerable.ofEncodableOfInfinite`, which Mathlib does
not relate computably to numerator and denominator. The problem is open (Tunnell's theorem
answers it conditionally on the Birch–Swinnerton-Dyer conjecture); this is the proposition, not
asserted.
See more: stein-ent, Open Problem 6.5.8.
Catalogue: nt-def-congruent-number-problem-algorithmic-decision-problem. -/
def CongruentNumberProblem : Prop :=
  ComputablePred fun t : ℕ × ℕ × ℕ ↦ IsCongruentNumber (((t.1 : ℚ) - t.2.1) / t.2.2)

namespace WeierstrassCurve

variable {K : Type*} [Field K] (W : WeierstrassCurve K)

open Classical in
/-- The `2`-descent map of a Weierstrass curve `W` over a field `K`. Descent uses this map to
compute `E(K)/2E(K)`, and together with heights it gives generators of `E(ℚ)`.

Let `A = K[T]/(Ψ₂Sq)`, where `Ψ₂Sq = 4T³ + b₂T² + 2b₄T + b₆`, so that `W` is
`(2y + a₁x + a₃)² = Ψ₂Sq(x)`. The map sends `O` to `1` and an affine point `(x, y)` to the class
of `x − T` in `A^×/(A^×)²`.

At a `2`-torsion point (`y = −y − a₁x − a₃`) we have `Ψ₂Sq(x) = 0`, so `x − T` is a zero divisor.
There the factor `x − T` of `A` is replaced by `g(x) = Ψ₂Sq'(x)`, and the element is
`x − T + g(T)`. Here `Ψ₂Sq(T) − Ψ₂Sq(x) = (T − x) g(T)` with
`g(T) = 4T² + (4x + b₂)T + 4x² + b₂x + 2b₄`.

When `W` is elliptic and `char K ≠ 2` the element is always a unit; otherwise the junk value
`1` is used.
See more: stein-ent, §6.5, prose.
See more: gaitsgory-rozenblyum-vol1, §2.3.1.
Catalogue: nt-def-descent-for-mordell-weil-groups. -/
def twoDescentMap :
    W.toAffine.Point → (AdjoinRoot W.Ψ₂Sq)ˣ ⧸ (powMonoidHom 2 : (AdjoinRoot W.Ψ₂Sq)ˣ →* _).range
  | .zero => 1
  | .some x y _ =>
    if h : IsUnit (AdjoinRoot.of W.Ψ₂Sq x - AdjoinRoot.root W.Ψ₂Sq +
        if y = W.toAffine.negY x y then
          AdjoinRoot.mk W.Ψ₂Sq
            (C 4 * X ^ 2 + C (4 * x + W.b₂) * X + C (4 * x ^ 2 + W.b₂ * x + 2 * W.b₄))
        else 0) then
      QuotientGroup.mk h.unit
    else 1

end WeierstrassCurve

namespace FlynnCurve

variable (R : Type*) [CommRing R]

/-- The defining polynomial `y² − (x² + 1)(x⁴ + 1) ∈ R[X][Y]` of the affine curve
`C : y² = (x² + 1)(x⁴ + 1)` (over `ℚ` in the source; a genus-`2` curve), whose rational points Poonen determines by descent after Flynn. The
`K`-points of `C` are the `(x, y)` with `(polynomial K).evalEval x y = 0`.
Original citation: Poonen (2017), Rational points on varieties, §8.3.
See more: Poonen, Lectures on rational points on curves (March 5, 2006 version), §7.4.1–7.4.2.
Catalogue: nt-con-the-quartic-curve-y-2-x-2-1-x-4-1. -/
def polynomial : R[X][Y] :=
  Y ^ 2 - C ((X ^ 2 + 1) * (X ^ 4 + 1))

/-- The coordinate ring `R[x, y]/(y² − (x² + 1)(x⁴ + 1))` of the affine curve
`C : y² = (x² + 1)(x⁴ + 1)`; `C` is its spectrum, and ring maps to `K` are the `K`-points of `C`.
Original citation: Poonen (2017), Rational points on varieties, §8.3.
See more: Poonen, Lectures on rational points on curves (March 5, 2006 version), §7.4.1–7.4.2.
Catalogue: nt-con-the-quartic-curve-y-2-x-2-1-x-4-1. -/
abbrev CoordinateRing : Type _ :=
  AdjoinRoot (polynomial R)

namespace Y₁

/-- The defining polynomial `w² − (x⁴ + 1) ∈ R[X][Y]` of the affine curve `Y₁ : w² = x⁴ + 1`, one
of the two curves to which descent reduces `y² = (x² + 1)(x⁴ + 1)`.
Original citation: Poonen (2017), Rational points on varieties, §8.3.
See more: Poonen, Lectures on rational points on curves (March 5, 2006 version), §7.4.1.
Catalogue: nt-con-the-curve-y1-w-2-x-4-1. -/
def polynomial : R[X][Y] :=
  Y ^ 2 - C (X ^ 4 + 1)

/-- The coordinate ring `R[x, w]/(w² − (x⁴ + 1))` of the affine curve `Y₁ : w² = x⁴ + 1`.
Original citation: Poonen (2017), Rational points on varieties, §8.3.
See more: Poonen, Lectures on rational points on curves (March 5, 2006 version), §7.4.1.
Catalogue: nt-con-the-curve-y1-w-2-x-4-1. -/
abbrev CoordinateRing : Type _ :=
  AdjoinRoot (polynomial R)

end Y₁

namespace Y₂

/-- The defining polynomial `2w² − (x⁴ + 1) ∈ R[X][Y]` of the affine curve `Y₂ : 2w² = x⁴ + 1`,
the other curve to which descent reduces `y² = (x² + 1)(x⁴ + 1)`.
Original citation: Poonen (2017), Rational points on varieties, §8.3.
See more: Poonen, Lectures on rational points on curves (March 5, 2006 version), §7.4.1.
Catalogue: nt-con-the-curve-y2-2w-2-x-4-1. -/
def polynomial : R[X][Y] :=
  C (C 2) * Y ^ 2 - C (X ^ 4 + 1)

/-- The coordinate ring `R[x, w]/(2w² − (x⁴ + 1))` of the affine curve `Y₂ : 2w² = x⁴ + 1`.
Original citation: Poonen (2017), Rational points on varieties, §8.3.
See more: Poonen, Lectures on rational points on curves (March 5, 2006 version), §7.4.1.
Catalogue: nt-con-the-curve-y2-2w-2-x-4-1. -/
abbrev CoordinateRing : Type _ :=
  AdjoinRoot (polynomial R)

end Y₂

end FlynnCurve

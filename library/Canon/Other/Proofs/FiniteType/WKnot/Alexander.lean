import Canon.Other.Proofs.FiniteType.WKnot.GaussDiagram
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# The Alexander polynomial and the self-linking number of a long w-knot diagram

The Alexander polynomial of a Gauss diagram on a line as the determinant built from the spans of
its arrows, the sum of the signs, and Laurent polynomials evaluated at the exponential series.
-/

noncomputable section

namespace Canon.FiniteType.WKnot

open ArrowEnd

namespace GaussDiagram

variable (D : GaussDiagram)

/-- The self-linking number of a diagram: the sum of the signs of its crossings.
-/
def selfLinking : ℤ := ∑ a ∈ D.arrows, (D.sign a : ℤ)

/-- The place of an end of an arrow on the line. -/
def place (a : ℕ) (x : ArrowEnd) : ℕ := D.ends.idxOf (a, x)

/-- The matrix `T`: its entry at `(i, j)` is one if the head of `j` lies strictly between the two
ends of `i`, and zero otherwise.
-/
def spanMatrix : Matrix D.arrows D.arrows ℤ := fun i j =>
  if min (D.place i tail) (D.place i head) < D.place j head ∧
      D.place j head < max (D.place i tail) (D.place i head) then 1 else 0

/-- The direction of an arrow: `1` if its tail, on the upper strand, comes first, else `-1`. -/
def direction (a : ℕ) : ℤ := if D.place a tail < D.place a head then 1 else -1

/-- The Alexander polynomial `det (1 + T (1 - X ^ (-S)))` of a diagram, `T` the matrix of spans
and `S` diagonal with the sign times the direction of each arrow.

-/
def alexander : LaurentPolynomial ℤ :=
  (1 + D.spanMatrix.map LaurentPolynomial.C *
    (1 - Matrix.diagonal fun a : D.arrows =>
      LaurentPolynomial.T (-((D.sign a : ℤ) * D.direction a)))).det

end GaussDiagram

/-- The power series `p (exp x)` of a Laurent polynomial `p`: the power `X ^ n` becomes the
exponential series of `n x`.
-/
def expSubst (p : LaurentPolynomial ℤ) : PowerSeries ℚ :=
  p.coeff.sum fun n c => (c : ℚ) • PowerSeries.rescale (n : ℚ) (PowerSeries.exp ℚ)

end Canon.FiniteType.WKnot

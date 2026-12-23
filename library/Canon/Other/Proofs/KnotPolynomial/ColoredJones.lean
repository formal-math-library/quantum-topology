import Canon.Other.Proofs.Knot.Diagram.Cable
import Canon.Other.Proofs.KnotPolynomial.KauffmanBracket
import Canon.Other.Proofs.QuantumGroup.QuantumInteger
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Coloured Jones polynomials

The coloured Jones polynomials of a diagram, computed from the Kauffman brackets of its blackboard
cables weighted by Chebyshev polynomials. The variable is the bracket variable `A = T 1`. Degrees
of the framing-zero polynomial of a knot are taken in `q = A⁻⁴`, as in the sources on slopes; the
framed function and the values at complex numbers use `q = A⁴`, as in the sources that define
them by the R-matrix, so that a positive kink multiplies by `q^((n²-1)/4)`.
The colour `n` stands for the `n`-dimensional representation of `sl₂`.
-/

noncomputable section

namespace Canon

open LaurentPolynomial

/-- The highest exponent of `q = A⁻⁴` in a Laurent polynomial in `A`.

-/
def maxQDegree (p : ℤ[T;T⁻¹]) : ℚ := (((invert p).degree.unbotD 0 : ℤ) : ℚ) / 4

/-- The lowest exponent of `q = A⁻⁴` in a Laurent polynomial in `A`.

-/
def minQDegree (p : ℤ[T;T⁻¹]) : ℚ := -((p.degree.unbotD 0 : ℤ) : ℚ) / 4

/-- The quantum integer `[n] = (A^(2n) - A^(-2n)) / (A² - A⁻²)` in the bracket variable. -/
def bracketQInt (n : ℤ) : ℤ[T;T⁻¹] := qInt (isUnit_T (R := ℤ) 2).unit n

/-- Laurent polynomials in `A` inside the field of rational functions in `A`. -/
def intLaurentToRatFunc : ℤ[T;T⁻¹] →+* RatFunc ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom _) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)

namespace LinkDiagram

variable (D : LinkDiagram)

/-- The bracket of a diagram decorated with one polynomial on each component, extended linearly
from the monomials: a power `x^j` on a component stands for `j` blackboard parallels of it. -/
def decoratedBracket (P : D.Component → Polynomial ℤ) : ℤ[T;T⁻¹] :=
  ∑ j ∈ Fintype.piFinset fun i => (P i).support,
    C (∏ i, (P i).coeff (j i)) * (D.cable j).kauffmanBracket

/-- The coloured bracket: component `i` is replaced by the Chebyshev combination `S_(c i)` of its
blackboard parallels and the Kauffman bracket is extended linearly.

-/
def coloredBracket (c : D.Component → ℤ) : ℤ[T;T⁻¹] :=
  D.decoratedBracket fun i => Polynomial.Chebyshev.S ℤ (c i)

/-- The coloured Jones polynomial of a knot diagram for the `n`-dimensional representation, with
framing zero: `(-1)^(n-1) ((-1)^(n-1) A^(n²-1))^(-w)` times the bracket of `S_(n-1)` of the
diagram, `w` the writhe.

-/
def coloredJones (n : ℤ) : ℤ[T;T⁻¹] :=
  C (((n - 1) * (1 + D.writhe)).negOnePow : ℤ) * T (-((n ^ 2 - 1) * D.writhe)) *
    D.coloredBracket fun _ => n - 1

/-- The coloured Jones function of a diagram as a framed link with blackboard framing, component
`i` coloured by the `n i`-dimensional representation: the coloured bracket at `n i - 1` times
`(-1)^((n i - 1)(f i + 1))` for each component, `f i` its writhe with itself.

-/
def framedColoredJones (n : D.Component → ℕ) : ℤ[T;T⁻¹] :=
  C (∏ i, ((((n i : ℤ) - 1) * (D.selfWrithe i + 1)).negOnePow : ℤ)) *
    D.coloredBracket fun i => (n i : ℤ) - 1

/-- The reduced coloured Jones polynomial of a knot diagram: the coloured Jones polynomial
divided by its value on the unknot, as an element of the field of rational functions in `A`.

-/
def reducedColoredJones (n : ℤ) : RatFunc ℚ :=
  intLaurentToRatFunc (D.coloredJones n) / intLaurentToRatFunc (bracketQInt n)

/-- The highest degree in `q` of the reduced coloured Jones polynomial: that of the coloured
Jones polynomial less that of the unknot's.

-/
def reducedColoredJonesMaxDegree (n : ℕ) : ℚ :=
  maxQDegree (D.coloredJones n) - maxQDegree (bracketQInt n)

/-- The lowest degree in `q` of the reduced coloured Jones polynomial: that of the coloured
Jones polynomial less that of the unknot's.

-/
def reducedColoredJonesMinDegree (n : ℕ) : ℚ :=
  minQDegree (D.coloredJones n) - minQDegree (bracketQInt n)

/-- The value `J_n(L; q)` at `q = exp θ` of the coloured Jones polynomial of a link with every
component of colour `n`, normalised to be `1` on the unknot, `q = A⁴` the variable of the
R-matrix: the link sign `(-1)^((n-1)(c-1))`, `c` the number of components, times the value at
`A = exp (θ/4)` of the rational function `reducedColoredJones` in lowest terms.

-/
def reducedColoredJonesValue (n : ℤ) (θ : ℂ) : ℂ :=
  ((((n - 1) * ((D.numComponents : ℤ) - 1)).negOnePow : ℤ) : ℂ) *
    RatFunc.eval (Rat.castHom ℂ) (Complex.exp (θ / 4)) (D.reducedColoredJones n)

end LinkDiagram

end Canon

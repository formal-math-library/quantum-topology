/-
Highest and lowest powers of `q` in rational functions of the variable of the Kauffman bracket.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.FieldTheory.RatFunc.Degree

/-!
# Powers of `q` in rational functions of the bracket variable

The link polynomials built from the Kauffman bracket are Laurent polynomials in the variable `A`
of the bracket, or quotients of two of them.  The variable `q` of the coloured Jones polynomials
(also written `t` or `v`) is `A ^ (-4)`, so `A ^ k` is the power `q ^ (-k / 4)`: the highest power
of `q` in such an expression comes from its lowest power of `A`, and the lowest power of `q` from
its highest power of `A`.

## Main definitions

* `LinkPoly.toRatFunc`: a Laurent polynomial in `A` with integer coefficients, read as a rational
  function of `A`.
* `LinkPoly.maxQDegree`, `LinkPoly.minQDegree`: the highest and the lowest power of `q` in a
  rational function of `A`; these are rational numbers.
-/

open scoped LaurentPolynomial

namespace LinkPoly

/-- A Laurent polynomial in the variable `A` with integer coefficients, read as a rational
function of `A` with rational coefficients: the ring homomorphism from `ℤ[A, A⁻¹]` to the field
`ℚ(A)` that sends `A` to the variable of the rational functions.

See more: standard textbooks -/
noncomputable def toRatFunc : ℤ[T;T⁻¹] →+* RatFunc ℚ :=
  LaurentPolynomial.eval₂ (algebraMap ℤ (RatFunc ℚ)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)

/-- The highest power of `q = A ^ (-4)` in a rational function `f` of `A`, a rational number.
For a Laurent polynomial in `A` it is the largest of the numbers `-k / 4` over the powers `A ^ k`
that occur, that is, minus a quarter of the lowest exponent of `A`.  For a quotient `P / Q` of
polynomials the lowest exponent is that of `P` minus that of `Q`; here it is read off from the
numerator and the denominator of `f` in lowest terms.

See more: kalfagianni-tran-knot-cabling p.10
See more: futer-kalfagianni-purcell-slopes p.5
Convention: the variable of `f` is the variable `A` of the Kauffman bracket and `q = A ^ (-4)`; rational functions are allowed, with lowest exponent of `P / Q` that of `P` minus that of `Q`; the zero function gets the value `0`. -/
noncomputable def maxQDegree {K : Type*} [Field K] (f : RatFunc K) : ℚ :=
  -((f.num.natTrailingDegree : ℚ) - (f.denom.natTrailingDegree : ℚ)) / 4

/-- The lowest power of `q = A ^ (-4)` in a rational function `f` of `A`, a rational number.
For a Laurent polynomial in `A` it is the smallest of the numbers `-k / 4` over the powers `A ^ k`
that occur, that is, minus a quarter of the highest exponent of `A`.  For a quotient `P / Q` of
polynomials the highest exponent is the degree of `P` minus the degree of `Q`.

See more: kalfagianni-tran-knot-cabling p.10
See more: futer-kalfagianni-purcell-slopes p.5
Convention: the variable of `f` is the variable `A` of the Kauffman bracket and `q = A ^ (-4)`; rational functions are allowed, with highest exponent of `P / Q` the degree of `P` minus the degree of `Q`; the zero function gets the value `0`. -/
noncomputable def minQDegree {K : Type*} [Field K] (f : RatFunc K) : ℚ :=
  -(f.intDegree : ℚ) / 4

end LinkPoly

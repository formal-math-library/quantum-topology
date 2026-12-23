/-
The symmetrised Alexander polynomial of an oriented link diagram.
-/
import Canon.LinkPoly.Conway
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The symmetrised Alexander polynomial of an oriented link diagram

The Conway polynomial `C(z)` of an oriented link differs from its Alexander polynomial only by a
change of variable: the Alexander polynomial in Conway's normalisation, which the sources also
call the symmetrised Alexander polynomial or the Alexander–Conway polynomial, is
`Δ(t) = C(t^{1/2} - t^{-1/2})`.  Since half-integral powers of `t` occur for links with an even
number of components, it is written here in the variable `T = t^{1/2}`.

## Main definitions

* `LinkPoly.symmetrizedAlexander D o`: the Laurent polynomial `C(T - T⁻¹)`, where `C` is the
  Conway polynomial of the oriented diagram `(D, o)`.
-/

open LaurentPolynomial

namespace LinkPoly

/-- The symmetrised Alexander polynomial `Δ(t) = C(t^{1/2} - t^{-1/2})` of an oriented link
diagram `(D, o)`: the Laurent polynomial that the change of variable `z = t^{1/2} - t^{-1/2}`
makes of the Conway polynomial `C(z)` of the diagram.  It is written in the variable
`T = t^{1/2}`, as `C(T - T⁻¹)`; the coefficient of `t ^ s` in `Δ(t)` is the coefficient of
`T ^ (2 * s)`.

See more: cdm-vassiliev-book p.45
Convention: the value is the Laurent polynomial C(T - T⁻¹) in the variable T = t^(1/2), with integer coefficients, where C is the Conway polynomial LinkPoly.conway of the diagram. -/
noncomputable def symmetrizedAlexander (D : Diagram.PD) (o : D.Orientation) : ℤ[T;T⁻¹] :=
  Polynomial.aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) (conway D o)

end LinkPoly

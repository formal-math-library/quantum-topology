/-
Kauffman's regular isotopy polynomial of link diagrams, as a Laurent polynomial in two variables.
-/
import Canon.LinkPoly.Kauffman
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Kauffman's regular isotopy polynomial

Kauffman's polynomial `Λ` assigns to every unoriented link diagram a Laurent polynomial in two
variables `a` and `z` with integer coefficients.  It is an invariant of regular isotopy, and it is
determined by its behaviour under the second and third Reidemeister moves, by a relation between
the four diagrams that differ at one crossing, by its behaviour under the addition of a curl and
by its value on a circle.  This file states these conditions for functions with values in the
Laurent polynomials in two variables.

## Main definitions

* `LinkPoly.IsKauffmanRegularIsotopyPolynomial Λ`: the function `Λ` from link diagrams to Laurent
  polynomials in `a` and `z` is Kauffman's regular isotopy polynomial.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- The function `Λ`, which assigns to every unoriented link diagram a Laurent polynomial in two
variables `a` and `z` with integer coefficients, is Kauffman's regular isotopy polynomial:

1. `Λ` takes the same value on two diagrams that differ by a planar isotopy or by a Reidemeister
   move of the second or third kind;
2. `Λ(D₊) + Λ(D₋) = z (Λ(D₀) + Λ(D∞))` for every four diagrams that differ at one crossing only,
   where `D₊` and `D₋` have the crossing with its two strands exchanged and `D₀` and `D∞` are the
   two smoothings of the crossing;
3. adding a positive curl to a diagram multiplies `Λ` by `a`, adding a negative curl multiplies it
   by `a⁻¹`;
4. `Λ` is `1` on a circle without crossings.

These are the conditions of `LinkPoly.IsKauffmanLambda` in the ring of Laurent polynomials, for the
parameters `a` and `z` equal to the two variables.  There is one such function on the diagrams of
links; its existence and its uniqueness are theorems and are not part of the definition.

See more: cdm-vassiliev-book p.59
See more: cdm-vassiliev-book p.60
See more: cdm-vassiliev-book p.59
See more: cdm-vassiliev-book p.60
Convention: the Laurent polynomials in `a` and `z` are taken as Laurent polynomials in `z` with coefficients the Laurent polynomials in `a`, so that `a` is `C (T 1)` and `z` is `T 1`; a curl is positive when its crossing has writhe `+1`; as for `LinkPoly.IsKauffmanLambda`, the code without components is not constrained. -/
def IsKauffmanRegularIsotopyPolynomial (Λ : PD → ℤ[T;T⁻¹][T;T⁻¹]) : Prop :=
  ∃ a : (ℤ[T;T⁻¹][T;T⁻¹])ˣ, (a : ℤ[T;T⁻¹][T;T⁻¹]) = C (T 1) ∧ IsKauffmanLambda a (T 1) Λ

end LinkPoly

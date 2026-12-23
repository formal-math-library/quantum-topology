/-
The evaluation of closed decorated foams by Robert and Wagner.
-/
import Canon.LinkPoly.FoamEvaluation.Colouring
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The evaluation of foams

Robert and Wagner evaluate a closed decorated foam as a sum over its colourings of a signed
quotient of two products: the decorations at the pigments of their facets above, and the
differences of the variables, raised to half the Euler characteristics of the bichrome surfaces,
below.

## Main definitions

* `GlFoam.eulerChar`: the Euler characteristic of a set of triangles with its edges and vertices.
* `GlFoam.Colouring.sign`, `GlFoam.DecoratedFoam.colourValue`: the parts of a summand.
* `GlFoam.DecoratedFoam.evaluation`: the evaluation.
-/

namespace GlFoam

open Triangulation

variable {α : Type} [DecidableEq α]

/-- The Euler characteristic of the union of some triangles of a triangulation: the number of its
vertices minus that of its edges plus that of the triangles. -/
def eulerChar {T : ℕ} (vertex : Fin T → Fin 3 → α) (A : Finset (Fin T)) : ℤ :=
  ((A ×ˢ Finset.univ).image fun s => tail vertex s).card -
    ((A ×ˢ Finset.univ).image fun s => edge vertex s).card + A.card

namespace Colouring

variable {N : ℕ} {F : Foam α} (c : Colouring N F)

/-- The exponent `s(F, c)` of the sign: the sum of `i` times half the Euler characteristic of the
monochrome surface of `i`, the pigments being counted from `1`, and of the numbers of positive
circles of the pairs `i < j`.

See more: robert-wagner-closed-formula-evaluation p.24
Convention: the halves are halves of even numbers, the surfaces of a closed foam being closed and oriented; outside the source's domain, on a foam that is not closed, the same expression with halves rounded down is the default. -/
noncomputable def sign : ℤ :=
  ∑ i : Fin N, ((i : ℕ) + 1 : ℤ) * (eulerChar F.vertex (c.monochrome i) / 2) +
    ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
      (c.positiveCircleCount p.1 p.2 : ℤ)

/-- The product `Q(F, c)` of the differences `xᵢ - xⱼ`, `i < j`, each raised to half the Euler
characteristic of the bichrome surface of `i` and `j`.

See more: robert-wagner-closed-formula-evaluation p.24
Convention: on a foam that is not closed, outside the source's domain, the halves are rounded down. -/
noncomputable def denominator : FractionRing (MvPolynomial (Fin N) ℤ) :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
    algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
      (MvPolynomial.X p.1 - MvPolynomial.X p.2) ^ (eulerChar F.vertex (c.bichrome p.1 p.2) / 2)

end Colouring

namespace DecoratedFoam

variable (F : DecoratedFoam α) {N : ℕ}

/-- The product `P(F, c)` over the facets of the decoration evaluated at the variables of the
pigments of the facet.  As decorations are symmetric, the order of these variables does not
matter.

See more: robert-wagner-closed-formula-evaluation p.24 -/
noncomputable def numerator (c : Colouring N F.toFoam) : MvPolynomial (Fin N) ℤ :=
  haveI : Fintype (Facet F.vertex) := Fintype.ofFinite _
  ∏ f : Facet F.vertex,
    MvPolynomial.rename ((c.1 f).orderEmbOfFin (c.2.1 f)) (F.decoration f).1

/-- The value of a closed decorated foam on one colouring: the signed quotient `P / Q`.

See more: robert-wagner-closed-formula-evaluation p.24
Convention: on a foam that is not closed, outside the source's domain, the same quotient with halves rounded down is the default. -/
noncomputable def colourValue (c : Colouring N F.toFoam) :
    FractionRing (MvPolynomial (Fin N) ℤ) :=
  (-1) ^ c.sign *
    (algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ)) (F.numerator c) /
      c.denominator)

variable (N) in
/-- The Robert–Wagner evaluation of a closed decorated foam in `N` variables: the sum over all
colourings of their values, an element of the field of rational functions `ℚ(x₁, …, x_N)`, taken
as the field of fractions of the integral polynomials.

See more: robert-wagner-closed-formula-evaluation p.24
Convention: the source defines the value for closed foams only; for a foam that is not closed the same sum, with halves rounded down in the exponents, is the default; the rational functions are taken as the fractions of integral polynomials. -/
noncomputable def evaluation : FractionRing (MvPolynomial (Fin N) ℤ) :=
  ∑ c : Colouring N F.toFoam, F.colourValue c

end DecoratedFoam

end GlFoam

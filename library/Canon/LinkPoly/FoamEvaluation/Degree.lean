/-
The degree of a foam.
-/
import Canon.LinkPoly.FoamEvaluation.Foam
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Finset.Lattice.Fold

/-!
# The degree of a foam

For a facet of label `a` the weight is `a (N - a)`, for a binding of labels `a`, `b`, `a + b` it
is `a b + (a + b) (N - a - b)`, and for a singular point of labels `a`, `b`, `c`,
`a + b`, `b + c`, `a + b + c` it is the sum of the six products of two of `a`, `b`, `c`,
`d = N - a - b - c`: in each case the number of pairs of pigments whose bichrome surfaces pass
there in a colouring.  The degree is minus the sum of the Euler characteristics of the open
strata, each times its weight.  It is written here over the vertices, edges and triangles of the
triangulation.  With `T` the greatest thickness at a stratum, all three weights are `T (N - T)`
plus the products of the thin thicknesses: `a b` at a binding, and `a b + b c + a c` at a singular
point, half the sum of these products over its four bindings.

## Main definitions

* `GlFoam.Foam.degree`: the degree of a foam for `N`.
* `GlFoam.DecoratedFoam.IsHomogeneous`, `GlFoam.DecoratedFoam.degree`: a decorated foam with
  homogeneous decorations and its degree.
-/

namespace GlFoam

open Triangulation

variable {α : Type} [DecidableEq α]

namespace Foam

variable (F : Foam α) (N : ℕ)

/-- The weight `T (N - T)` of the greatest thickness `T` among the triangles in `A`. -/
def topWeight (A : Finset (Fin F.numTriangles)) : ℤ :=
  ((A.sup fun t => F.thickness (F.facet t) : ℕ) : ℤ) *
    ((N : ℤ) - (A.sup fun t => F.thickness (F.facet t) : ℕ))

/-- The product of the two thin thicknesses at the thick side `s` of a binding. -/
def thinProduct (s : Fin F.numTriangles × Fin 3) : ℤ :=
  (F.thickness (F.facet (F.prev s).1) : ℤ) * F.thickness (F.facet (F.prev (F.prev s)).1)

open Classical in
/-- The weight of an edge of the triangulation. -/
noncomputable def edgeWeight (e : Sym2 α) : ℤ :=
  F.topWeight N ((Finset.univ.filter fun s => edge F.vertex s = e).image Prod.fst) +
    ∑ s ∈ Finset.univ.filter (fun s => edge F.vertex s = e ∧ IsThick F.vertex F.prev s),
      F.thinProduct s

open Classical in
/-- The weight of a vertex of the triangulation: as for an edge, the products of thin thicknesses
being those of the one binding edge that ends there, of the two that pass through, or half the sum
over the four at a singular point. -/
noncomputable def vertexWeight (v : α) : ℤ :=
  F.topWeight N (Finset.univ.filter fun t => ∃ k, F.vertex t k = v) +
    (∑ s ∈ Finset.univ.filter (fun s => v ∈ edge F.vertex s ∧ IsThick F.vertex F.prev s),
      F.thinProduct s) /
      max 1 (min 2 ((Finset.univ.filter fun s =>
        v ∈ edge F.vertex s ∧ IsThick F.vertex F.prev s).card : ℤ))

/-- The degree of a foam for `N`: minus the weighted Euler characteristic, the triangles, edges
and vertices of the triangulation counting with signs `+`, `-`, `+` and with the weights of the
strata in which they lie.  For a closed foam this is the source's formula over facets, interval
bindings and singular points; for a foam between two webs the boundary is counted in, which gives
the product of a web with an interval the degree `0`.

See more: robert-wagner-closed-formula-evaluation p.21
See more: robert-wagner-closed-formula-evaluation p.39
Convention: the triangulation is used to count the Euler characteristics of the strata; the contribution of a boundary web is 0, as the source's remark says. -/
noncomputable def degree : ℤ :=
  (∑ e ∈ Finset.univ.image (edge F.vertex), F.edgeWeight N e) -
    (∑ t, F.topWeight N {t}) - ∑ v ∈ points F.vertex, F.vertexWeight N v

end Foam

namespace DecoratedFoam

variable (F : DecoratedFoam α) (N : ℕ)

/-- The decorations of the facets are homogeneous polynomials, of any degrees.

See more: robert-wagner-closed-formula-evaluation p.24 -/
def IsHomogeneous : Prop :=
  ∀ f, ∃ d, (F.decoration f).1.IsHomogeneous d

/-- The degree of a decorated foam for `N`: the degree of the foam plus twice the polynomial
degrees of its decorations, the variables having degree two.

See more: robert-wagner-closed-formula-evaluation p.24
Convention: a zero decoration counts with degree 0; the degree is meant for homogeneous decorations. -/
noncomputable def degree : ℤ :=
  F.toFoam.degree N + ∑ᶠ f : Facet F.vertex, 2 * ((F.decoration f).1.totalDegree : ℤ)

end DecoratedFoam

end GlFoam

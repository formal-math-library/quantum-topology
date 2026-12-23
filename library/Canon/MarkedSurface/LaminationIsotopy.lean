/-
Isotopy of weighted collections of curves on a marked surface.
-/
import Canon.MarkedSurface.CurveDiagram
import Mathlib.Data.Finsupp.Defs

/-!
# Isotopic laminations

A lamination of a marked surface `(S, M)` is recorded as a finitely supported function from
subsets of `S` to `ℕ`: the support is the set of its curves, the values are their weights.  Like
every diagram, a lamination is taken up to isotopy of the marked surface.  Two such weighted
collections are isotopic when one isotopy of the surface, fixing the marked points, moves all
the curves of the first onto the curves of the second at the same time and keeps the weights.
This is more than an isotopy for each curve separately: two disjoint curves cannot be moved in
this way onto two curves that cross.

## Main definitions

* `MarkedSurface.LaminationIsotopic M μ ν`: the weighted collections `μ` and `ν` are isotopic.
-/

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- The weighted collections `μ` and `ν` of subsets of the marked surface `(S, M)` are
*isotopic*: a single isotopy of the marked surface carries the curves of `μ` onto the curves of
`ν`, with the same weights.  That is, there are homeomorphisms `h t` of `S`, for `0 ≤ t ≤ 1`,
depending continuously on `t`, each fixing every marked point, with `h 0` the identity, such
that the weight in `ν` of the image `h 1 '' C` is the weight of `C` in `μ`, for every subset `C`
of `S`.  As `h 1` is a bijection, `ν` is then `μ` with every curve replaced by its image.

See more: thurston-positive-basis-skein p.5
See more: thurston-positive-basis-skein p.2
Convention: a lamination is taken up to ambient isotopy, as every diagram of the source is; the isotopy is that of `MarkedSurface.AmbientIsotopic`, one and the same for all the curves of the collection, and the weights are kept; the relation is defined for all weighted collections, laminations or not. -/
def LaminationIsotopic (M : Set S) (μ ν : Set S →₀ ℕ) : Prop :=
  ∃ h : unitInterval → S ≃ₜ S, Continuous (fun x : unitInterval × S => h x.1 x.2) ∧
    h 0 = Homeomorph.refl S ∧ (∀ t, ∀ x ∈ M, h t x = x) ∧ ∀ C : Set S, ν (h 1 '' C) = μ C

end MarkedSurface

/-
General position of two subsets of a marked surface: the vocabulary.
-/
import Canon.MarkedSurface.Skein

/-!
# General position of two curve diagrams

Two curve diagrams `K`, `L` on a marked surface `(S, M)` are in general position when they are
transverse and their union is a curve diagram.  This file fixes the vocabulary with which that
condition is checked point by point along `K`, and the diagrams without crossings.

## Main definitions

* `MarkedSurface.IsGeneralAt M K L x`: the sets `K` and `L` are in general position at the point
  `x` of `K`.
* `MarkedSurface.IsSimpleDiagram M K`: the curve diagram `K` has no crossing.
* `MarkedSurface.InGeneralPosition M K L`: `K` and `L` are transverse and `K ∪ L` is a curve
  diagram.
-/

open Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M K L : Set S} {x : S}

/-- The subsets `K` and `L` are *in general position at the point `x`* of `K`: either `L` does
not pass through `x`; or `x` is not marked and in one planar chart at `x` the set `K` is the real
axis and `L` the imaginary axis; or `x` is marked, it is isolated among the common points of `K`
and `L`, and the union `K ∪ L` is a star at `x` in a planar or in a half-planar chart. -/
def IsGeneralAt (M K L : Set S) (x : S) : Prop :=
  x ∉ L ∨
    (x ∉ M ∧ ∃ e : OpenPartialHomeomorph S ℂ, x ∈ e.source ∧ e x = 0 ∧
      e '' (K ∩ e.source) = {z | z.im = 0} ∩ e.target ∧
      e '' (L ∩ e.source) = {z | z.re = 0} ∩ e.target) ∨
    (x ∈ M ∧ (∃ U ∈ 𝓝 x, K ∩ L ∩ U = {x}) ∧
      ∃ dirs : Finset ℂ, dirs.Nonempty ∧ (∀ u ∈ dirs, ‖u‖ = 1) ∧
        (PlanarAt (K ∪ L) x (star dirs) ∨
          ((∀ u ∈ dirs, 0 < u.im) ∧ HalfPlanarAt (K ∪ L) x (star dirs))))

/-- The curve diagram `K` is *simple*: it has no crossing. -/
def IsSimpleDiagram (M K : Set S) : Prop :=
  IsCurveDiagram M K ∧ ∀ p, ¬ IsCrossing M K p

/-- The subsets `K` and `L` are *in general position*: they are transverse and their union is a
curve diagram. -/
def InGeneralPosition (M K L : Set S) : Prop :=
  Transverse M K L ∧ IsCurveDiagram M (K ∪ L)

/-- A set is in general position with `L` at every point off `L`. -/
theorem isGeneralAt_of_notMem (M K : Set S) (h : x ∉ L) : IsGeneralAt M K L x :=
  Or.inl h

end MarkedSurface

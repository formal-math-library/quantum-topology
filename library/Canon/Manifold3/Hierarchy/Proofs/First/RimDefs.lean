/-
Labels of the boundary arcs of a pattern.
-/
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Surface

/-!
# Potentials of rims

The boundary arcs of a pattern are labelled in a group, with given changes from a boundary
triangle to the next one at an edge.  Read in the deck group of the covers of the boundary, such
labels say that every rim lifts closed, so that it is null in the boundary.

## Main definitions

* `NormalSurfaces.Haken.Hierarchy.HasRimPotential`.

This file contains auxiliary definitions only.
-/

open Canon Canon.TetraComplex

namespace NormalSurfaces.Haken.Hierarchy

variable {V G : Type*} [LinearOrder V] [Group G] {K : TetraComplex V}

/-- Labels of the boundary incidences, equal along each arc and changed by `u` from a triangle to
the other one at each point. -/
def HasRimPotential (P : K.Pattern) (u : Finset V → Finset V → G) : Prop :=
  ∃ U : Finset V → Finset V × ℤ → G,
    (∀ F x, K.IsBoundaryTriangle F → P.IsIncidence F x → U F (P.partner F x) = U F x) ∧
    ∀ F F' x, K.IsBoundaryTriangle F → K.IsBoundaryTriangle F' → F ≠ F' →
      P.IsIncidence F x → P.IsIncidence F' x → U F' x = U F x * u F F'

end NormalSurfaces.Haken.Hierarchy

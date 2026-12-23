/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.PlanarPoint
import Mathlib.Analysis.Complex.Circle

/-!
# Gluing boundary circles of a surface

A compact surface, orientable or not, is obtained from a compact orientable surface `P` with
boundary by gluing some of the boundary circles of `P`: a circle is *folded* when each of its
points is glued to the antipodal point, two circles form a *tube* when they are glued to each
other, and the remaining circles stay *free*.  This file fixes the form in which such a gluing
is handed from the construction of `P` to the computation of the fundamental group of the glued
space.

This file contains the definitions only.

## Main definitions

* `Surface.gluingCircles γfold γtube γfree`: the three families of parametrised circles as one
  family.
* `Surface.IsCircleGluing γfold γtube γfree q`: the map `q` is continuous and identifies exactly
  the antipodal points of the folded circles and the points of the same parameter of the two
  circles of a tube; the circles are embedded, pairwise disjoint, and consist of points at which
  `P` is not planar.
-/

open Set Function

namespace Surface

variable {P X : Type*} {a b d : ℕ}

/-- The folded circles, the two circles of each tube and the free circles, as one family. -/
def gluingCircles (γfold : Fin a → Circle → P) (γtube : Fin b → Bool → Circle → P)
    (γfree : Fin d → Circle → P) : Fin a ⊕ (Fin b × Bool) ⊕ Fin d → Circle → P :=
  Sum.elim γfold (Sum.elim (fun p => γtube p.1 p.2) γfree)

/-- On the index of a folded circle the family is that folded circle. -/
@[simp]
theorem gluingCircles_inl (γfold : Fin a → Circle → P) (γtube : Fin b → Bool → Circle → P)
    (γfree : Fin d → Circle → P) (i : Fin a) :
    gluingCircles γfold γtube γfree (Sum.inl i) = γfold i :=
  rfl

/-- On the index of a circle of a tube the family is that circle of the tube. -/
@[simp]
theorem gluingCircles_inr_inl (γfold : Fin a → Circle → P) (γtube : Fin b → Bool → Circle → P)
    (γfree : Fin d → Circle → P) (p : Fin b × Bool) :
    gluingCircles γfold γtube γfree (Sum.inr (Sum.inl p)) = γtube p.1 p.2 :=
  rfl

/-- On the index of a free circle the family is that free circle. -/
@[simp]
theorem gluingCircles_inr_inr (γfold : Fin a → Circle → P) (γtube : Fin b → Bool → Circle → P)
    (γfree : Fin d → Circle → P) (i : Fin d) :
    gluingCircles γfold γtube γfree (Sum.inr (Sum.inr i)) = γfree i :=
  rfl

/-- The map `q` **glues boundary circles** of `P`: the circles `γfold i`, `γtube i s` and
`γfree i` are embedded, pairwise disjoint and consist of points at which `P` is not planar, and
two different points have the same image under the continuous map `q` exactly when they are
antipodal points of a folded circle `γfold i` or the points of the same parameter of the two
circles `γtube i false` and `γtube i true` of a tube.  Nothing is glued along the free
circles. -/
structure IsCircleGluing [TopologicalSpace P] [TopologicalSpace X] (γfold : Fin a → Circle → P)
    (γtube : Fin b → Bool → Circle → P) (γfree : Fin d → Circle → P) (q : P → X) : Prop where
  continuous_circle : ∀ k, Continuous (gluingCircles γfold γtube γfree k)
  injective_circle : ∀ k, Injective (gluingCircles γfold γtube γfree k)
  not_isPlanarAt : ∀ k z, ¬ IsPlanarAt (gluingCircles γfold γtube γfree k z)
  pairwise_disjoint : Pairwise fun k l => Disjoint (range (gluingCircles γfold γtube γfree k))
    (range (gluingCircles γfold γtube γfree l))
  continuous : Continuous q
  eq_iff : ∀ x y, q x = q y ↔ x = y ∨ (∃ i z, x = γfold i z ∧ y = γfold i (-z)) ∨
    ∃ i s z, x = γtube i s z ∧ y = γtube i (!s) z

end Surface

/-
The shape of the cusp part of a level of a tower.
-/
import Canon.Bridge.Proofs.Manifold3.TopSurface.Existence
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerLevel

/-!
# The shape of the cusp part of a level

Along a hierarchy the cusp part starts as the boundary tori, without sides.  A cut turns a torus
into annuli between new sides, and these into rectangles when it crosses them.  So a component of
the cusp part is an untouched torus, an annulus whose two frontier circles are sides, or a rectangle
whose sides are two opposite edges, and the cusp part stays injective on fundamental groups.  Outside
the first level some of the boundary is outside the cusp part; at the first level there is a map to
the circle that has no lift on the boundary and cannot be made fibred away from it.

## Main definitions

* `Manifold3.Hyperbolisation.IsTopShape A C L`: the first level.
* `Manifold3.Hyperbolisation.IsTowerShape A C L`: the shape of any level.

This file contains auxiliary definitions only.
-/

open Set TopManifold
open NormalSurfaces.Haken.Hierarchy (IsNonFibredMap)

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E]

/-- The whole boundary is cusp part, without sides, and a map to the circle without lift on it
agrees there with no fibred map. -/
def IsTopShape (A C L : Set E) : Prop :=
  C = setBoundary A ∧ L = ∅ ∧
    ∃ f₀ : C(A, Circle),
      (¬ ∃ θ : A → ℝ, ContinuousOn θ (boundary 3 A) ∧
        ∀ x ∈ boundary 3 A, Circle.exp (θ x) = f₀ x) ∧
      ∀ f : C(A, Circle), EqOn f f₀ (boundary 3 A) → IsNonFibredMap f

/-- The components of the cusp part are tori, annuli and rectangles placed as along a hierarchy, they
are injective on fundamental groups, and outside the first level they are not the whole
boundary. -/
structure IsTowerShape (A C L : Set E) : Prop where
  cusp_cases : ∀ x ∈ C,
    (Disjoint (connectedComponentIn C x) (L ∪ outerBoundary A C) ∧
      Nonempty (Circle × Circle ≃ₜ connectedComponentIn C x)) ∨
    (∃ e : Circle × Icc (-1 : ℝ) 1 ≃ₜ connectedComponentIn C x,
      ∀ z, ((e z : E) ∈ L ↔ |(z.2 : ℝ)| = 1) ∧ ((e z : E) ∈ outerBoundary A C ↔ |(z.2 : ℝ)| = 1)) ∨
    ∃ e : Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1 ≃ₜ connectedComponentIn C x,
      ∀ z, ((e z : E) ∈ L ↔ |(z.1 : ℝ)| = 1) ∧
        ((e z : E) ∈ outerBoundary A C ↔ |(z.1 : ℝ)| = 1 ∨ |(z.2 : ℝ)| = 1)
  injective : IsPi1Injective (Subtype.val ⁻¹' C : Set A)
  off_or_top : ¬ setBoundary A ⊆ C ∨ IsTopShape A C L

end Manifold3.Hyperbolisation

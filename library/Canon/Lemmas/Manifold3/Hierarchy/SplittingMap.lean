/-
Maps that cut a manifold along a surface.
-/
import Canon.TopManifold.Boundary

/-!
# Splitting maps

A splitting map glues two closed parts of the boundary of the cut manifold onto the surface: it is
the inverse picture of cutting along the surface without thickness.

## Main definitions

* `Manifold3.IsSplitting q S A B`: `q` glues the parts `A`, `B` of the boundary onto `S`.

This file contains auxiliary definitions only.
-/

open Set TopManifold

namespace Manifold3

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']

/-- The map `q` cuts along `S`: it is a surjection that glues the disjoint closed parts `A` and
`B` of the boundary homeomorphically onto `S` and is injective elsewhere. -/
structure IsSplitting (q : X' → X) (S : Set X) (A B : Set X') : Prop where
  continuous : Continuous q
  surjective : Function.Surjective q
  isClosed_left : IsClosed A
  isClosed_right : IsClosed B
  disjoint : Disjoint A B
  image_left : q '' A = S
  image_right : q '' B = S
  injOn_left : InjOn q A
  injOn_right : InjOn q B
  preimage_eq : q ⁻¹' S = A ∪ B
  injOn_compl : InjOn q (q ⁻¹' Sᶜ)
  boundary_eq : boundary 3 X' = q ⁻¹' boundary 3 X ∪ A ∪ B

end Manifold3

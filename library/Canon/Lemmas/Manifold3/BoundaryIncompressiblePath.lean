/-
Boundary-incompressibility in the form with paths, relative to the boundary of the ambient space.
-/
import Canon.Lemmas.Manifold3.BoundaryIncompressible
import Canon.Lemmas.Manifold3.Transport
import Canon.Lemmas.TopManifold.Boundary

/-!
# Boundary-incompressibility in the form with paths

`Manifold3.IsBoundaryIncompressibleRel (TopManifold.boundary 3 M) S` asks that every path of `S`
between two points of the boundary of `M` which is homotopic in `M`, with fixed end points, to a
path of the boundary of `M`, is homotopic in `S`, with fixed end points, to a path of the boundary
of `M`.  For a properly embedded surface the points of `S` on the boundary of `M` are the boundary
points of `S`, so this is a condition on the paths of `S` between boundary points of `S`.  It is
the form of boundary-incompressibility used for essential surfaces, and it implies the notion
`Manifold3.IsBoundaryIncompressible`, which tests simple arcs only.

## Main statements

* `Manifold3.isBoundaryIncompressibleRel_boundary_iff`: for a properly embedded surface, the
  condition read with the boundary of the surface.
* `Manifold3.isBoundaryIncompressibleRel_boundary_iff_of_eq`: the condition read with another
  description of the boundary of the ambient space.
* `Manifold3.isBoundaryIncompressibleRel_boundary_of_eq_empty`: the condition is empty if the
  ambient space has no boundary points.
* `Manifold3.IsBoundaryIncompressibleRel.image_boundary`,
  `Manifold3.isBoundaryIncompressibleRel_boundary_image_iff`: invariance under homeomorphisms of
  the ambient space.
-/

open Set

namespace Manifold3

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {B S : Set M}

/-- For a properly embedded surface `S`, incompressibility relative to the boundary of the
ambient space is the condition on the paths of `S` between boundary points of `S`: every such
path which is homotopic in the ambient space, with fixed end points, to a path of its boundary is
homotopic in `S`, with fixed end points, to a path of the boundary of `S`. -/
theorem isBoundaryIncompressibleRel_boundary_iff (hS : TopManifold.IsProperSubmanifold 3 2 S) :
    IsBoundaryIncompressibleRel (TopManifold.boundary 3 M) S ↔
      ∀ (x y : S) (α : Path x y), x ∈ TopManifold.boundary 2 S →
        y ∈ TopManifold.boundary 2 S →
        (∃ β : Path (x : M) (y : M), Set.range β ⊆ TopManifold.boundary 3 M ∧
          (α.map continuous_subtype_val).Homotopic β) →
        ∃ β' : Path x y, (∀ t, β' t ∈ TopManifold.boundary 2 S) ∧ α.Homotopic β' := by
  rw [hS.boundary_subtype]
  rfl

/-- Incompressibility relative to the boundary of the ambient space, read with another
description `B` of that boundary. -/
theorem isBoundaryIncompressibleRel_boundary_iff_of_eq (hB : TopManifold.boundary 3 M = B) :
    IsBoundaryIncompressibleRel (TopManifold.boundary 3 M) S ↔ IsBoundaryIncompressibleRel B S := by
  rw [hB]

/-- In a space without boundary points every subset is incompressible relative to the boundary:
there are no paths to test. -/
theorem isBoundaryIncompressibleRel_boundary_of_eq_empty (h : TopManifold.boundary 3 M = ∅)
    (S : Set M) : IsBoundaryIncompressibleRel (TopManifold.boundary 3 M) S :=
  isBoundaryIncompressibleRel_of_disjoint (h ▸ disjoint_empty S)

/-- A homeomorphism of the ambient spaces carries subsets that are incompressible relative to
the boundary to such subsets. -/
theorem IsBoundaryIncompressibleRel.image_boundary (e : M ≃ₜ N)
    (h : IsBoundaryIncompressibleRel (TopManifold.boundary 3 M) S) :
    IsBoundaryIncompressibleRel (TopManifold.boundary 3 N) (e '' S) :=
  TopManifold.image_boundary (n := 3) e ▸ Transport.isBoundaryIncompressibleRel_image e h

/-- Incompressibility relative to the boundary is invariant under homeomorphisms of the ambient
spaces. -/
theorem isBoundaryIncompressibleRel_boundary_image_iff (e : M ≃ₜ N) :
    IsBoundaryIncompressibleRel (TopManifold.boundary 3 N) (e '' S) ↔
      IsBoundaryIncompressibleRel (TopManifold.boundary 3 M) S := by
  rw [← TopManifold.image_boundary (n := 3) e, Transport.isBoundaryIncompressibleRel_image_iff]

end Manifold3

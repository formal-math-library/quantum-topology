/-
The disjoint union of the 3-torus and `S¹ × S²`: a reducible, sufficiently large 3-manifold.
-/
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Manifold.Orientation.Sum
import Canon.Manifold3.Models.StandardSurfaces

/-!
# The disjoint union of the 3-torus and `S¹ × S²`

The disjoint union `T³ ⊔ (S¹ × S²)` is a compact orientable 3-manifold without boundary which
contains an incompressible torus, the torus slice of its first piece, but which is reducible,
because the sphere slice of its second piece bounds no ball.  It separates irreducibility from
the other clauses in the definition of a Haken manifold.

The surfaces of the first piece are carried into the union along the embedding of the piece,
which is open with closed range (`Canon.Lemmas.Manifold3.ClopenPiece`).

* `Manifold3.TorusSphereSum`: the model, with its torus `Manifold3.TorusSphereSum.slice`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Topology

noncomputable section

namespace Manifold3

/-! ### The disjoint union of the 3-torus and `S¹ × S²` -/

/-- The disjoint union of the 3-torus and `S¹ × S²`, a 3-manifold over the half-space. -/
abbrev TorusSphereSum : Type :=
  ThreeTorus ⊕ CircleSphere

namespace TorusSphereSum

/-- The torus slice `S¹ × S¹ × {1}` of the 3-torus, as a subset of the disjoint union. -/
def slice : Set TorusSphereSum := Sum.inl '' ThreeTorus.slice

/-- The disjoint union of the 3-torus and `S¹ × S²` is a smooth manifold over the half-space. -/
theorem isManifold : IsManifold (𝓡∂ 3) ∞ TorusSphereSum := inferInstance

/-- The disjoint union of the 3-torus and `S¹ × S²` is compact. -/
theorem compactSpace : CompactSpace TorusSphereSum := inferInstance

/-- The disjoint union of the 3-torus and `S¹ × S²` is a topological 3-manifold. -/
theorem isTopologicalManifold : TopManifold.IsTopologicalManifold 3 TorusSphereSum :=
  TopManifold.IsTopologicalManifold.of_chartedSpace

/-- The disjoint union of the 3-torus and `S¹ × S²` is orientable: the orientations of the two
pieces give one of the union. -/
theorem isOrientable : IsOrientableB (𝓡∂ 3) TorusSphereSum :=
  ⟨ThreeTorus.orientation.sum CircleSphere.orientation⟩

/-- The disjoint union of the 3-torus and `S¹ × S²` has no boundary points. -/
theorem boundary_eq_empty : TopManifold.boundary 3 TorusSphereSum = ∅ :=
  TopManifold.boundary_sum_eq_empty
    (TopManifold.boundary_eq_modelBoundary.trans ThreeTorus.boundary_eq_empty)
    (TopManifold.boundary_eq_modelBoundary.trans CircleSphere.boundary_eq_empty)

/-- The disjoint union of the 3-torus and `S¹ × S²` is not connected. -/
theorem not_connectedSpace : ¬ ConnectedSpace TorusSphereSum := by
  intro h
  have hu : range (Sum.inl : ThreeTorus → TorusSphereSum) = univ :=
    IsClopen.eq_univ ⟨isClosed_range_inl, isOpen_range_inl⟩
      ⟨_, mem_range_self (ThreeTorus.mk 1 1 1)⟩
  obtain ⟨y, -⟩ := CircleSphere.slice_nonempty
  have hmem : (Sum.inr y : TorusSphereSum) ∈ range (Sum.inl : ThreeTorus → TorusSphereSum) :=
    hu ▸ mem_univ _
  obtain ⟨x, hx⟩ := hmem
  exact Sum.inl_ne_inr hx

/-- The torus of the disjoint union is compact. -/
theorem isCompact_slice : IsCompact slice :=
  ThreeTorus.isCompact_slice.image continuous_inl

/-- The torus of the disjoint union is connected. -/
theorem isConnected_slice : IsConnected slice :=
  ThreeTorus.isConnected_slice.image _ continuous_inl.continuousOn

/-- The torus of the disjoint union is a properly embedded surface. -/
theorem isProperSubmanifold_slice : TopManifold.IsProperSubmanifold 3 2 slice :=
  ThreeTorus.isProperSubmanifold_slice.image_of_isOpenEmbedding IsOpenEmbedding.inl
    isClosed_range_inl

/-- The torus of the disjoint union is two-sided. -/
theorem isTwoSided_slice : IsTwoSided slice :=
  ThreeTorus.isTwoSided_slice.image_of_isOpenEmbedding IsOpenEmbedding.inl

/-- The torus of the disjoint union is a torus: it is homeomorphic to `S¹ × S¹`. -/
theorem nonempty_homeomorph_slice : Nonempty (↥slice ≃ₜ Circle × Circle) := by
  obtain ⟨e⟩ := ThreeTorus.nonempty_homeomorph_slice
  exact ⟨(IsOpenEmbedding.inl.isEmbedding.homeomorphImage ThreeTorus.slice).symm.trans e⟩

/-- The torus of the disjoint union satisfies the loop condition of incompressibility: a disc
with boundary on it lies in the 3-torus. -/
theorem isLoopIncompressible_slice : IsLoopIncompressible slice :=
  ThreeTorus.isLoopIncompressible_slice.image_of_isOpenEmbedding IsOpenEmbedding.inl
    isClosed_range_inl

/-- The torus of the disjoint union is incompressible. -/
theorem isIncompressible_slice : IsIncompressible slice :=
  isLoopIncompressible_slice.isIncompressible_of_torus isTopologicalManifold
    nonempty_homeomorph_slice

/-- The torus of the disjoint union is boundary-incompressible: the union has no boundary. -/
theorem isBoundaryIncompressible_slice : IsBoundaryIncompressible slice :=
  isBoundaryIncompressible_of_boundary_eq_empty boundary_eq_empty _

/-- The disjoint union of the 3-torus and `S¹ × S²` is not irreducible: otherwise its open and
closed piece `S¹ × S²` would be irreducible. -/
theorem not_isIrreducible : ¬ IsIrreducible TorusSphereSum := fun h =>
  CircleSphere.not_isIrreducible
    (h.of_isOpenEmbedding_of_isClosed_range IsOpenEmbedding.inr isClosed_range_inr)

end TorusSphereSum

end Manifold3

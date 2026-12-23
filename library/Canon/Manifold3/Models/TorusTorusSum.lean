/-
The disjoint union of two 3-tori: a Haken manifold which is not connected.
-/
import Canon.Manifold3.Models.TorusSphereSum

/-!
# The disjoint union of two 3-tori

The disjoint union `T³ ⊔ T³` is a compact, orientable, irreducible 3-manifold without boundary
which contains an incompressible torus, the torus slice of its first piece, and which is not
connected.

* `Manifold3.IsIrreducible.sum`: a disjoint union of two irreducible spaces is irreducible.
* `Manifold3.TorusTorusSum`: the model, with its torus `Manifold3.TorusTorusSum.slice`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Topology

noncomputable section

namespace Manifold3

/-! ### Irreducibility of a disjoint union -/

section Sum

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- The product `S² × ℝ`, the source of a bicollar of a sphere, is connected. -/
theorem preconnectedSpace_sphere_prod_real :
    PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    refine isConnected_iff_connectedSpace.1 (isConnected_sphere ?_ 0 zero_le_one)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  infer_instance

/-- A bicollared sphere of `N` which meets an open and closed piece of `N`, the range of an open
embedding `f : M → N` of an irreducible space `M`, bounds a ball of `N`: the bicollar lies in the
piece, where the sphere bounds a ball. -/
theorem IsIrreducible.boundsBall_of_isOpenEmbedding {f : M → N} (hM : IsIrreducible M)
    (hf : IsOpenEmbedding f) (hc : IsClosed (range f))
    {c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → N} (hc' : IsOpenEmbedding c)
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ} (hv : c v ∈ range f) :
    BoundsBall (range fun x => c (x, 0)) := by
  have := preconnectedSpace_sphere_prod_real
  obtain ⟨c₁, -, hc₁f⟩ := exists_continuous_lift_of_isOpenEmbedding hf hc hc'.continuous hv
  have hfc : f ∘ c₁ = c := funext hc₁f
  obtain ⟨b, hb, hbo, hbs⟩ := hM c₁ (IsOpenEmbedding.of_comp c₁ hf (by rwa [hfc]))
  refine ⟨f ∘ b, hf.isEmbedding.comp hb, ?_, ?_⟩
  · rw [image_comp]
    exact hf.isOpenMap _ hbo
  · rw [image_comp, hbs, ← range_comp]
    exact congrArg range (funext fun x => hc₁f (x, 0))

/-- A disjoint union of two irreducible spaces is irreducible: a bicollared sphere is connected,
so it lies in one of the two pieces, and it bounds a ball there. -/
theorem IsIrreducible.sum (hM : IsIrreducible M) (hN : IsIrreducible N) :
    IsIrreducible (M ⊕ N) := by
  intro c hc
  obtain ⟨v⟩ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :=
    ⟨(⟨EuclideanSpace.single 0 1, by simp⟩, 0)⟩
  rcases h : c v with x | y
  · exact hM.boundsBall_of_isOpenEmbedding IsOpenEmbedding.inl isClosed_range_inl hc
      (v := v) ⟨x, h.symm⟩
  · exact hN.boundsBall_of_isOpenEmbedding IsOpenEmbedding.inr isClosed_range_inr hc
      (v := v) ⟨y, h.symm⟩

end Sum

/-! ### The disjoint union of two 3-tori -/

/-- The disjoint union of two 3-tori, a 3-manifold over the half-space. -/
abbrev TorusTorusSum : Type :=
  ThreeTorus ⊕ ThreeTorus

namespace TorusTorusSum

/-- The torus slice `S¹ × S¹ × {1}` of the first 3-torus, as a subset of the disjoint union. -/
def slice : Set TorusTorusSum := Sum.inl '' ThreeTorus.slice

/-- The disjoint union of two 3-tori is compact. -/
theorem compactSpace : CompactSpace TorusTorusSum := inferInstance

/-- The disjoint union of two 3-tori is a topological 3-manifold. -/
theorem isTopologicalManifold : TopManifold.IsTopologicalManifold 3 TorusTorusSum :=
  TopManifold.IsTopologicalManifold.of_chartedSpace

/-- The disjoint union of two 3-tori is orientable: the orientations of the two pieces give one
of the union. -/
theorem isOrientable : IsOrientableB (𝓡∂ 3) TorusTorusSum :=
  ⟨ThreeTorus.orientation.sum ThreeTorus.orientation⟩

/-- The disjoint union of two 3-tori is irreducible. -/
theorem isIrreducible : IsIrreducible TorusTorusSum :=
  ThreeTorus.isIrreducible.sum ThreeTorus.isIrreducible

/-- The disjoint union of two 3-tori has no boundary points. -/
theorem boundary_eq_empty : TopManifold.boundary 3 TorusTorusSum = ∅ :=
  TopManifold.boundary_sum_eq_empty
    (TopManifold.boundary_eq_modelBoundary.trans ThreeTorus.boundary_eq_empty)
    (TopManifold.boundary_eq_modelBoundary.trans ThreeTorus.boundary_eq_empty)

/-- The disjoint union of two 3-tori is not connected. -/
theorem not_connectedSpace : ¬ ConnectedSpace TorusTorusSum := by
  intro h
  have hu : range (Sum.inl : ThreeTorus → TorusTorusSum) = univ :=
    IsClopen.eq_univ ⟨isClosed_range_inl, isOpen_range_inl⟩
      ⟨_, mem_range_self (ThreeTorus.mk 1 1 1)⟩
  have hmem : (Sum.inr (ThreeTorus.mk 1 1 1) : TorusTorusSum) ∈
      range (Sum.inl : ThreeTorus → TorusTorusSum) := hu ▸ mem_univ _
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

/-- The torus of the disjoint union is incompressible: a disc with boundary on it lies in the
first 3-torus. -/
theorem isIncompressible_slice : IsIncompressible slice :=
  (ThreeTorus.isLoopIncompressible_slice.image_of_isOpenEmbedding IsOpenEmbedding.inl
    isClosed_range_inl).isIncompressible_of_torus isTopologicalManifold nonempty_homeomorph_slice

/-- The torus of the disjoint union is boundary-incompressible: the union has no boundary. -/
theorem isBoundaryIncompressible_slice : IsBoundaryIncompressible slice :=
  isBoundaryIncompressible_of_boundary_eq_empty boundary_eq_empty _

end TorusTorusSum

end Manifold3

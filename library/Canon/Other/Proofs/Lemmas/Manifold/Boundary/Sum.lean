import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# The boundary of a disjoint union
-/

open Set Topology

namespace Canon

variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An open embedding preserves and reflects boundary points. -/
theorem mem_manifoldBoundary_iff_of_isOpenEmbedding {f : X → Y} (hf : IsOpenEmbedding f) (x : X) :
    f x ∈ manifoldBoundary n Y ↔ x ∈ manifoldBoundary n X := by
  have : Nonempty X := ⟨x⟩
  exact (OpenPartialHomeomorph.mem_manifoldBoundary_iff
    (hf.toOpenPartialHomeomorph f) (mem_univ x)).symm

/-- The boundary component of a point of the first summand is its boundary component there. -/
theorem connectedComponentIn_manifoldBoundary_inl {x : X} (hx : x ∈ manifoldBoundary n X) :
    connectedComponentIn (manifoldBoundary n (X ⊕ Y)) (Sum.inl x) =
      Sum.inl '' connectedComponentIn (manifoldBoundary n X) x := by
  have hi : IsOpenEmbedding (Sum.inl : X → X ⊕ Y) := IsOpenEmbedding.inl
  have hx' := (mem_manifoldBoundary_iff_of_isOpenEmbedding hi x).2 hx
  set C := connectedComponentIn (manifoldBoundary n (X ⊕ Y)) (Sum.inl x) with hC
  refine subset_antisymm (fun p hp => ?_) ?_
  · have hsub : C ⊆ range Sum.inl := isPreconnected_connectedComponentIn.subset_isClopen
      isClopen_range_inl ⟨_, mem_connectedComponentIn hx', mem_range_self x⟩
    obtain ⟨q, rfl⟩ := hsub hp
    refine ⟨q, IsPreconnected.subset_connectedComponentIn
      (isPreconnected_connectedComponentIn.preimage_of_isOpenMap hi.injective hi.isOpenMap hsub)
      (mem_connectedComponentIn hx') (fun r hr => ?_) hp, rfl⟩
    exact (mem_manifoldBoundary_iff_of_isOpenEmbedding hi r).1 (connectedComponentIn_subset _ _ hr)
  · refine IsPreconnected.subset_connectedComponentIn
      (isPreconnected_connectedComponentIn.image _ hi.continuous.continuousOn)
      (mem_image_of_mem _ (mem_connectedComponentIn hx)) ?_
    rintro _ ⟨q, hq, rfl⟩
    exact (mem_manifoldBoundary_iff_of_isOpenEmbedding hi q).2 (connectedComponentIn_subset _ _ hq)

end Canon

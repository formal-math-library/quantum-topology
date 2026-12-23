import Canon.Other.Proofs.Lemmas.Manifold.ClosedBall
import Canon.Other.Proofs.Lemmas.Manifold.NormalSurface.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SimplyConnectedComponent
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SimplyConnectedClassification
import Canon.Other.Proofs.Manifold.ThreeManifold.Haken

/-!
# Simply connected manifolds that are not sufficiently large

A component of a π₁-injective surface in a simply connected manifold is a sphere or a disc, so if
all properly embedded two-sided discs are boundary parallel the manifold is not sufficiently large.
-/

noncomputable section

open Set Metric Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M]

/-- A clopen part of a two-sided surface is two-sided. -/
theorem IsTwoSided.of_isOpen_preimage {S C : Set M} (h : IsTwoSided S) (hCS : C ⊆ S)
    (hC : IsOpen (Subtype.val ⁻¹' C : Set S)) : IsTwoSided C := by
  obtain ⟨b, hb, hb₀⟩ := h
  have hi : IsOpenEmbedding (inclusion hCS) :=
    ⟨.inclusion _, by rwa [range_inclusion]⟩
  exact ⟨b ∘ Prod.map (inclusion hCS) id, hb.comp (hi.prodMap IsOpenEmbedding.id),
    fun x => hb₀ (inclusion hCS x)⟩

variable [SimplyConnectedSpace M]

/-- A simply connected manifold is not sufficiently large when its two-sided properly embedded
discs are boundary parallel. -/
theorem not_isSufficientlyLarge_of_simplyConnected
    (hdisc : ∀ D : Set M, IsProperlyEmbeddedSurface D → IsTwoSided D →
      Nonempty (D ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) → IsBoundaryParallel D) :
    ¬ IsSufficientlyLarge M := by
  rintro ⟨-, S, ⟨x, hx⟩, hc, ht, hi, -⟩
  obtain ⟨hC, _, _, -⟩ :=
    hi.isPi1Injective.component_simplyConnected hi.properlyEmbedded.isSurface hc hx
  obtain ⟨hl, -⟩ := exists_component_embedding hi.properlyEmbedded.isSurface ⟨x, hx⟩
  set C := connectedComponentIn S x with hCdef
  have hCS : C ⊆ S := connectedComponentIn_subset _ _
  have hpre : (Subtype.val ⁻¹' C : Set S) = connectedComponent ⟨x, hx⟩ := by
    rw [hCdef, connectedComponentIn_eq_image hx, preimage_image_eq _ Subtype.val_injective]
  have hopen : IsOpen (Subtype.val ⁻¹' C : Set S) := hpre ▸ isOpen_connectedComponent
  have := hC.t2Space
  rcases (manifoldBoundary 2 C).eq_empty_or_nonempty with hb | hb
  · exact (hi.not_sphere x hx).false
      (nonempty_homeomorph_sphere_of_simplyConnected (manifoldBoundary_eq_empty_iff.1 hb)).some
  · have hclC : IsClosed C := by
      have := hi.properlyEmbedded.isClosed.isClosedMap_subtype_val _
        (isClosed_connectedComponent (x := (⟨x, hx⟩ : S)))
      rwa [← connectedComponentIn_eq_image hx] at this
    have hclC' : IsClosed (S \ C) := by
      have := hi.properlyEmbedded.isClosed.isClosedMap_subtype_val _ hopen.isClosed_compl
      rwa [← preimage_compl, Subtype.image_preimage_coe, ← sdiff_eq] at this
    obtain ⟨ψ⟩ := nonempty_homeomorph_closedBall_of_simplyConnected hC hb
    have e : Nonempty (C ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      ⟨ψ.trans (Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by simp)⟩
    exact hi.not_boundaryParallel_disc x hx e
      (hdisc C (hi.properlyEmbedded.of_clopen hCS hclC hclC') (ht.of_isOpen_preimage hCS hopen) e)

/-- A simply connected manifold without boundary is not sufficiently large. -/
theorem not_isSufficientlyLarge_of_simplyConnected_of_boundaryless
    (hM : manifoldBoundary 3 M = ∅) : ¬ IsSufficientlyLarge M :=
  not_isSufficientlyLarge_of_simplyConnected fun D hD _ ⟨e⟩ => by
    have h : e.symm ⟨EuclideanSpace.single 0 1, by simp⟩ ∈ manifoldBoundary 2 D :=
      (OpenPartialHomeomorph.mem_manifoldBoundary_iff e.toOpenPartialHomeomorph (mem_univ _)).2
        (mem_manifoldBoundary_closedBall_iff.2 (by simp))
    have h' := hD.boundary_eq.subset ⟨_, h, rfl⟩
    rw [hM] at h'
    exact h'.2.elim

end Canon

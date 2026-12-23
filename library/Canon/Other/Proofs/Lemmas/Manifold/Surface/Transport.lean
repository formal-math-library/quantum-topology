import Canon.Other.Proofs.Lemmas.Manifold.Bicollar
import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Sum
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Manifold.ThreeManifold.EmbeddedSurface

/-!
# Surfaces under homeomorphisms of the ambient manifold
-/

noncomputable section

open Set Metric Topology
open scoped unitInterval

namespace Canon

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {S : Set M}

theorem IsTwoSided.image (h : IsTwoSided S) (e : M ≃ₜ N) : IsTwoSided (e '' S) := by
  obtain ⟨c, hc, hc₀⟩ := h
  refine ⟨e ∘ c ∘ ((e.image S).symm.prodCongr (Homeomorph.refl _)),
    e.isOpenEmbedding.comp (hc.comp (Homeomorph.isOpenEmbedding _)), fun x => ?_⟩
  change e (c ((e.image S).symm x, ⟨0, _⟩)) = x
  rw [hc₀]
  exact congrArg Subtype.val ((e.image S).apply_symm_apply x)

theorem BoundsBall.image (h : BoundsBall S) (e : M ≃ₜ N) : BoundsBall (e '' S) := by
  obtain ⟨f, hf, hS⟩ := h
  exact ⟨e ∘ f, e.isEmbedding.comp hf, by rw [image_comp, hS]⟩

theorem BoundsDiscIn.image {A γ : Set M} (h : BoundsDiscIn A γ) (e : M ≃ₜ N) :
    BoundsDiscIn (e '' A) (e '' γ) := by
  obtain ⟨f, hf, hA, hS⟩ := h
  exact ⟨e ∘ f, e.isEmbedding.comp hf, range_comp e f ▸ image_mono hA, by rw [image_comp, hS]⟩

theorem IsProperlyEmbeddedSurface.image (h : IsProperlyEmbeddedSurface S) (e : M ≃ₜ N) :
    IsProperlyEmbeddedSurface (e '' S) where
  isClosed := e.isClosed_image.2 h.isClosed
  isSurface := h.isSurface.of_homeomorph (e.image S)
  boundary_eq := by
    have hv : Subtype.val ∘ e.image S = e ∘ Subtype.val := rfl
    rw [← image_manifoldBoundary (e.image S), ← image_comp, hv, image_comp, h.boundary_eq,
      image_inter e.injective, image_manifoldBoundary]
  isLocallyBicollared := h.isLocallyBicollared.image e.isOpenEmbedding

/-- A surface stays properly embedded under an open embedding of the manifold in which its image
is closed. -/
theorem IsProperlyEmbeddedSurface.image_of_isClosed (h : IsProperlyEmbeddedSurface S)
    {f : M → N} (hf : IsOpenEmbedding f) (hc : IsClosed (f '' S)) :
    IsProperlyEmbeddedSurface (f '' S) where
  isClosed := hc
  isSurface := h.isSurface.of_homeomorph (hf.isEmbedding.homeomorphImage S)
  boundary_eq := by
    have hv : Subtype.val ∘ hf.isEmbedding.homeomorphImage S = f ∘ Subtype.val := rfl
    rw [← image_manifoldBoundary (hf.isEmbedding.homeomorphImage S), ← image_comp, hv, image_comp,
      h.boundary_eq]
    ext y
    constructor
    · rintro ⟨x, ⟨hxS, hxb⟩, rfl⟩
      exact ⟨mem_image_of_mem f hxS, (mem_manifoldBoundary_iff_of_isOpenEmbedding hf x).2 hxb⟩
    · rintro ⟨⟨x, hxS, rfl⟩, hb⟩
      exact ⟨x, ⟨hxS, (mem_manifoldBoundary_iff_of_isOpenEmbedding hf x).1 hb⟩, rfl⟩
  isLocallyBicollared := h.isLocallyBicollared.image hf

/-- A surface stays properly embedded under an open and closed embedding of the manifold. -/
theorem IsProperlyEmbeddedSurface.image_isOpenEmbedding (h : IsProperlyEmbeddedSurface S)
    {f : M → N} (hf : IsOpenEmbedding f) (hf' : IsClosedEmbedding f) :
    IsProperlyEmbeddedSurface (f '' S) :=
  h.image_of_isClosed hf (hf'.isClosedMap _ h.isClosed)

theorem IsBoundaryParallel.image (h : IsBoundaryParallel S) (e : M ≃ₜ N) :
    IsBoundaryParallel (e '' S) := by
  obtain ⟨p, hp, h₀, h₁, hb⟩ := h
  refine ⟨e ∘ p ∘ ((e.image S).symm.prodCongr (Homeomorph.refl _)),
    e.isClosedEmbedding.comp (hp.comp (Homeomorph.isClosedEmbedding _)), fun x => ?_, fun x => ?_,
    fun x hx t => ?_⟩
  · change e (p ((e.image S).symm x, 0)) = x
    rw [h₀]
    exact congrArg Subtype.val ((e.image S).apply_symm_apply x)
  · rw [← image_manifoldBoundary e]
    exact mem_image_of_mem e (h₁ _)
  · rw [← image_manifoldBoundary e]
    refine mem_image_of_mem e (hb _ ?_ t)
    rw [← image_manifoldBoundary (e.image S).symm]
    exact mem_image_of_mem _ hx

end Canon

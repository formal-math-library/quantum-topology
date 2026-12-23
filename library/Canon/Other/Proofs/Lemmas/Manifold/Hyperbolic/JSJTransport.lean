import Canon.Other.Proofs.Manifold.Hyperbolic.JSJVolume
import Canon.Other.Proofs.Lemmas.Manifold.IncompressibleTransport
import Canon.Other.Proofs.Lemmas.Manifold.HalfSpace.Interior
import Canon.Other.Proofs.Lemmas.Manifold.SeifertFibred
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Quotient

/-!
# Geometric decompositions under homeomorphisms

Incompressible tori, geometric decompositions, minimal ones and the volume read from them are
carried along by a homeomorphism of the ambient space.
-/

open Set

namespace Canon

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

theorem IsIncompressibleTorus.image {S : Set M} (h : IsIncompressibleTorus S) (e : M ≃ₜ N) :
    IsIncompressibleTorus (e '' S) where
  nonempty_homeomorph := h.nonempty_homeomorph.map (e.image S).symm.trans
  subset_interior := image_manifoldInterior (n := 3) e ▸ image_mono h.subset_interior
  isTwoSided := h.isTwoSided.image e
  isPi1Injective := h.isPi1Injective.image e

theorem decompositionPieces_image (T : Set (Set M)) (e : M ≃ₜ N) :
    decompositionPieces ((e '' ·) '' T) = (e '' ·) '' decompositionPieces T := by
  simp only [decompositionPieces]
  rw [← image_sUnion, ← e.image_compl, image_image, image_image]
  refine image_congr fun x hx => ?_
  exact (e.image_connectedComponentIn hx).symm

theorem IsGeometricDecomposition.image {T : Set (Set M)} (h : IsGeometricDecomposition T)
    (e : M ≃ₜ N) : IsGeometricDecomposition ((e '' ·) '' T) where
  finite := h.finite.image _
  pairwiseDisjoint := by
    rintro _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩ hne
    exact (disjoint_image_iff e.injective).2
      (h.pairwiseDisjoint hS hS' fun hh => hne (congrArg (e '' ·) hh))
  isIncompressibleTorus := by
    rintro _ ⟨S, hS, rfl⟩
    exact (h.isIncompressibleTorus S hS).image e
  isSeifertFibred_or_isHyperbolic := by
    rw [decompositionPieces_image]
    rintro _ ⟨P, hP, rfl⟩
    exact (h.isSeifertFibred_or_isHyperbolic P hP).imp (fun hs => hs.of_homeomorph (e.image P))
      fun hh => IsHyperbolicThreeManifold.congr hh (manifoldInteriorHomeomorph 3 (e.image P))

private theorem image_symm_image_image (T : Set (Set M)) (e : M ≃ₜ N) :
    (e.symm '' ·) '' ((e '' ·) '' T) = T := by
  simp [image_image, e.symm_apply_apply]

theorem IsMinimalGeometricDecomposition.image {T : Set (Set M)}
    (h : IsMinimalGeometricDecomposition T) (e : M ≃ₜ N) :
    IsMinimalGeometricDecomposition ((e '' ·) '' T) := by
  refine ⟨h.1.image e, fun U hU hle => ?_⟩
  have hle' : (e.symm '' ·) '' U ⊆ T :=
    (image_mono hle).trans (image_symm_image_image T e).subset
  have := image_mono (f := (e '' ·)) (h.2 (hU.image e.symm) hle')
  refine this.trans ?_
  simpa using (image_symm_image_image U e.symm).subset

theorem HasJSJVolume.congr {v : ℝ} (h : HasJSJVolume M v) (e : M ≃ₜ N) : HasJSJVolume N v := by
  classical
  obtain ⟨T, hT, pieces, vol, hp, h₀, h₁, rfl⟩ := h
  have hinj : Function.Injective fun P : Set M => e '' P := image_injective.2 e.injective
  refine ⟨_, hT.image e, pieces.image (e '' ·), fun Q => vol (e ⁻¹' Q), ?_, ?_, ?_, ?_⟩
  · rw [Finset.coe_image, hp, decompositionPieces_image]
  · simp only [Finset.forall_mem_image, e.preimage_image]
    exact fun P hP hs => h₀ P hP (hs.of_homeomorph (e.image P).symm)
  · simp only [Finset.forall_mem_image, e.preimage_image]
    exact fun P hP hs => (h₁ P hP fun h' => hs (h'.of_homeomorph (e.image P))).congr
      (manifoldInteriorHomeomorph 3 (e.image P))
  · simp [Finset.sum_image hinj.injOn, e.preimage_image]

end Canon

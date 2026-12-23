/-
Regular neighbourhoods and homeomorphisms of space.
-/
import Canon.Lemmas.RegularNeighbourhood.Proofs.Triangulation
import Canon.Lemmas.Surface.EndIsotopy

/-!
# Images of regular neighbourhoods

A homeomorphism of three-space that carries a set onto another one carries the smooth regular
neighbourhoods of the first onto those of the second, up to isotopy.  The homeomorphism need not be
smooth.

## Main result

* `Manifold3.IsSmoothRegularNeighbourhood.isotopic_image`
-/

open Set Surface ComparisonTheorems.RegularNeighbourhood Supplements.RegularNeighbourhood

namespace Manifold3

variable {X N N' : Set (EuclideanSpace ℝ (Fin 3))}

/-- **Images of regular neighbourhoods.**  If a homeomorphism `h` of space carries `X` onto `h '' X`
then it carries each smooth regular neighbourhood of `X` onto a set that is isotopic to every smooth
regular neighbourhood of `h '' X`. -/
theorem IsSmoothRegularNeighbourhood.isotopic_image
    (h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    (hN : IsSmoothRegularNeighbourhood X N) (hN' : IsSmoothRegularNeighbourhood (h '' X) N') :
    IsotopicWithCompactSupport (h '' N) N' := by
  obtain ⟨h', K, hK, hh'⟩ := hN'.1
  obtain ⟨T⟩ := nonempty_subcomplexTriangulation_of_tame h' ⟨K, hK, hh'.symm⟩
  obtain ⟨D, hD⟩ : ∃ D, T.IsDerivedNeighbourhood D :=
    ⟨_, _, _, isCentreMap_barycentre _, isCentreMap_barycentre _, rfl⟩
  obtain ⟨S, G, hS, hG, hGD⟩ := hD.exists_isCollarAround
  -- the collar around `h '' X` comes from a collar around `X`
  have hX : ∀ A, X ∪ (h.symm ∘ G) '' A = h.symm '' (h '' X ∪ G '' A) := fun A => by
    rw [image_union, image_comp]
    exact congrArg (· ∪ _) (h.toEquiv.symm_image_image X).symm
  have hG' : IsCollarAround X (h.symm ∘ G) :=
    ⟨h.symm.isOpenEmbedding.comp hG.isOpenEmbedding,
      fun z hz => hG.notMem z ⟨_, hz, h.apply_symm_apply _⟩,
      fun b => hX _ ▸ (hG.isCompact b).image h.symm.continuous,
      fun b => hX _ ▸ h.symm.isOpenMap _ (hG.isOpen b)⟩
  have h1 := (hG'.isotopic_of_isSmoothRegularNeighbourhood hS 0
    (isSmoothRegularNeighbourhood_three hN)).image_of_isOpenEmbedding h.isOpenEmbedding
  rw [hX, ← hGD, show h '' (h.symm '' D) = D from h.toEquiv.image_symm_image D] at h1
  exact h1.trans (hN'.isotopic_derived hD).symm

end Manifold3

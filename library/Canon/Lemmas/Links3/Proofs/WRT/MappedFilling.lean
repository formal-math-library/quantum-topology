/-
The mapping cylinder of a diffeomorphism glued to a 3-manifold.
-/
import Canon.Lemmas.Bordism.GluingUnique
import Canon.Lemmas.WRT.PointStateSpace.MappedFilling
import Canon.Published3.WRT.MappedFilling

/-!
# Mapping cylinders glued to 3-manifolds

Officially, gluing the mapping cylinder of a diffeomorphism to a 3-manifold with boundary a surface
with banded points is a relation between 3-manifolds. The proofs choose one result of the gluing. It
is one, and every other one differs from it by a diffeomorphism.

## Main results

* `Published3.Links.MappedFilling.isMappedFilling_mapped`: the chosen 3-manifold is a result.
* `Published3.Links.MappedFilling.exists_diffeomorph_mapped`: it is the only one, up to a
  diffeomorphism.
-/

open scoped Manifold ContDiff
open BordismB WRT

namespace Published3.Links.MappedFilling

variable {S : ExtendedSurface} {P : BandedPoints S}
  {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
  (hf : S.surface.orientation.Preserves S.surface.orientation f) (hfP : P.IsCarried P f)

/-- **Mapped 3-manifolds agree.** For a diffeomorphism that carries the banded points onto
themselves, the 3-manifold of the proofs arises officially by gluing on its mapping cylinder. -/
theorem isMappedFilling_mapped (F : PointFilling P) (n : ℤ) :
    Published3.WRT.IsMappedFilling F f hf n (F.mapped hf hfP n) := by
  obtain ⟨j₁, j₂, hg, hu⟩ := F.exists_isGluing_mapped hf hfP n
  exact ⟨hfP.isPreserved, _, (F.mapped hf hfP n).2.2, j₁, j₂, hg, hfP.slidStrands_eq.symm ▸ hu, rfl⟩

/-- Every 3-manifold `F'` officially obtained in this way has the weight of the 3-manifold of the
proofs, and a diffeomorphism that preserves orientation, tangle and boundary identifies the two. -/
theorem exists_diffeomorph_mapped {F F' : PointFilling P} {n : ℤ}
    (h : Published3.WRT.IsMappedFilling F f hf n F') :
    F'.2.1.weight = (F.mapped hf hfP n).2.1.weight ∧
      ∃ φ : (F.mapped hf hfP n).2.1.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
          F'.2.1.toBordismB.carrier,
        (F.mapped hf hfP n).2.1.toBordismB.orientation.Preserves F'.2.1.toBordismB.orientation φ ∧
          φ '' (F.mapped hf hfP n).2.2.1 = F'.2.2.1 ∧
          ∀ x, φ ((F.mapped hf hfP n).2.1.toBordismB.outEnd x) = F'.2.1.toBordismB.outEnd x := by
  obtain ⟨j₁, j₂, ⟨hg, β, hβ, hw⟩, hu⟩ := F.exists_isGluing_mapped hf hfP n
  obtain ⟨-, X, L, k₁, k₂, ⟨hg', β', hβ', hw'⟩, hu', rfl⟩ := h
  refine ⟨?_, ?_⟩
  · obtain rfl := hβ.eq (k := 1) hβ'
    exact hw'.trans hw.symm
  · obtain ⟨ψ, hψ₁, hψ₂⟩ := hg.exists_comparison hg'
    refine ⟨(hg.isLocalDiffeomorph_comparison hg' hψ₁ hψ₂).diffeomorphOfBijective
      (hg.bijective_comparison hg' hψ₁ hψ₂), hg.preserves_comparison hg' hψ₁ hψ₂, ?_, fun x => ?_⟩
    · rw [hu, hu', hfP.slidStrands_eq, Set.image_union, Set.image_image, Set.image_image]
      exact congrArg₂ _ (Set.image_congr fun w _ => hψ₁ w) (Set.image_congr fun w _ => hψ₂ w)
    · obtain ⟨ε, hε, hc⟩ := hg.exists_outCollar
      obtain ⟨ε', hε', hc'⟩ := hg'.exists_outCollar
      have h0 : Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 := by simp
      show ψ _ = X.toBordismB.outCollar (Manifold.halfLineMk 0, x)
      rw [← hc' _ (h0.trans_lt hε'), ← hψ₂]
      exact congrArg ψ (hc _ (h0.trans_lt hε)).symm

end Published3.Links.MappedFilling

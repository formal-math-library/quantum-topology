/-
Frames carried by homeomorphisms, with their parts.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Frame

/-!
# The parts of a carried frame

The image of a frame under a homeomorphism may be taken with the images of the two parts as its
parts.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.exists_image_parts`
-/

open Set Function
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelFrame

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {L A A' D D' : Set M}
  {α β : Fin 3 → ℤ}

/-- Frames are carried by homeomorphisms, with their charts and parts. -/
theorem exists_image_parts (F : LevelFrame L A A' D D' α β) (h : M ≃ₜ N) :
    ∃ G : LevelFrame (h '' L) (h '' A) (h '' A') (h '' D) (h '' D') α β,
      G.chart = h ∘ F.chart ∧ ∀ i, G.part i = h '' F.part i := by
  obtain ⟨G, hG⟩ := F.exists_image h
  refine ⟨{ G with
    part := fun i => h '' F.part i
    union_part := by rw [← image_union, F.union_part]
    inter_part := by rw [← image_inter h.injective, F.inter_part, image_inter h.injective]
    isClosed_part := fun i hi => h.isClosedMap _ (F.isClosed_part i hi)
    image_strip := fun k => by
      rw [hG, image_comp]
      exact image_mono (F.image_strip k)
    part_winding := fun i hi => ?_ }, hG, fun _ => rfl⟩
  obtain ⟨W, hW, h1, hs⟩ := F.part_winding i hi
  refine ⟨W ∘ h.symm, hW.comp h.symm.continuous.continuousOn ?_, ?_, fun k hk => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simpa using hx
  · rw [← image_inter h.injective]
    rintro _ ⟨x, hx, rfl⟩
    simpa using h1 x hx
  · obtain ⟨ℓ, hℓ, he, hends⟩ := hs k hk
    exact ⟨ℓ, hℓ, fun z hz => by simpa [hG] using he z hz, hends⟩

end Manifold3.SeifertIsotopy.LevelFrame

end

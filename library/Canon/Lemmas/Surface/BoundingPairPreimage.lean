import Canon.Lemmas.Topology.FinitePieces
import Canon.Surface.BoundingPair

/-!
# Bounding pairs under homeomorphisms

A homeomorphism carries bounding pairs back to bounding pairs.  In particular a bounding pair of a
surface is one of the surface without the points of the empty set.

## Main results

* `Surface.isBoundingPair_preimage`
* `Surface.isBoundingPair_preimage_val`
-/

open Set

namespace Surface

/-- A homeomorphism carries bounding pairs back to bounding pairs. -/
theorem isBoundingPair_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {a b : Set Y} (h : IsBoundingPair a b) : IsBoundingPair (e ⁻¹' a) (e ⁻¹' b) := by
  obtain ⟨⟨f, hf, rfl⟩, ⟨g, hg, rfl⟩, hab, hca, hcb, hsep, hiso⟩ := h
  have hpre : ∀ s : Set Y, e ⁻¹' s = e.symm '' s := fun s => (e.symm.image_eq_preimage_symm s).symm
  refine ⟨⟨e.symm ∘ f, e.symm.isEmbedding.comp hf, by rw [range_comp, hpre]⟩,
    ⟨e.symm ∘ g, e.symm.isEmbedding.comp hg, by rw [range_comp, hpre]⟩, hab.preimage e,
    ?_, ?_, ?_, ?_⟩
  · rw [← preimage_compl, hpre]
    exact hca.image _ e.symm.continuous.continuousOn
  · rw [← preimage_compl, hpre]
    exact hcb.image _ e.symm.continuous.continuousOn
  · rw [← preimage_union, ← preimage_compl, hpre]
    exact (FinitePieces.card_connectedComponents_congr (e.symm.image _).symm).trans hsep
  · rintro ⟨h, hh, h0, ⟨C, hC, hout⟩, h1⟩
    refine hiso ⟨fun t => (e.symm.trans (h t)).trans e, ?_, ?_,
      ⟨e '' C, hC.image e.continuous, fun t x hx => ?_⟩, ?_⟩
    · exact e.continuous.comp
        (hh.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
    · ext x
      simp [h0]
    · have hxC : e.symm x ∉ C := fun hm => hx ⟨e.symm x, hm, e.apply_symm_apply x⟩
      simp [hout t _ hxC]
    · rw [show ⇑((e.symm.trans (h 1)).trans e) = e ∘ h 1 ∘ e.symm from rfl, image_comp, image_comp,
        ← hpre, h1, image_preimage_eq _ e.surjective]

/-- Two curves form a bounding pair of a surface exactly if they do so when no point is taken out of
it. -/
theorem isBoundingPair_preimage_val {X : Type*} [TopologicalSpace X] {a b : Set X} :
    IsBoundingPair (Subtype.val ⁻¹' a : Set ↥(∅ : Set X)ᶜ) (Subtype.val ⁻¹' b) ↔
      IsBoundingPair a b :=
  let e : ↥(∅ : Set X)ᶜ ≃ₜ X := (Homeomorph.setCongr compl_empty).trans (Homeomorph.Set.univ X)
  ⟨fun h => by
    have h1 := isBoundingPair_preimage e.symm h
    rwa [← preimage_comp, ← preimage_comp, show Subtype.val ∘ ⇑e.symm = id from rfl] at h1,
    isBoundingPair_preimage e⟩

end Surface

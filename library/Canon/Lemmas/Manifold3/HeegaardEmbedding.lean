/-
Heegaard splittings given by two embeddings of the standard handlebody.
-/
import Canon.Manifold3.Heegaard
import Canon.Lemmas.Manifold3.HandlebodyInterior
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Heegaard splittings and embeddings of the standard handlebody

A Heegaard splitting of genus `g` is often given by gluing two copies of the standard handlebody
along their boundary surfaces, that is, by two embeddings of the standard handlebody whose images
cover the space and meet exactly along the images of the boundary surface.  This file passes
between that form and `Manifold3.IsHeegaardSplitting`, which asks for the two pieces only.

## Main statements

* `Manifold3.IsHeegaardSplitting.of_isEmbedding`: two embeddings of the standard handlebody
  whose images cover the space and meet exactly along the boundary surface give a Heegaard
  splitting.
* `Manifold3.IsHeegaardSplitting.interior_range_of_isEmbedding`: for two such embeddings the
  interior of the first image is the complement of the second image.
* `Manifold3.IsHeegaardSplitting.fstEmbedding`, `Manifold3.IsHeegaardSplitting.sndEmbedding`:
  embeddings of the standard handlebody onto the two pieces of a Heegaard splitting, with their
  properties.
-/

open Set Topology

namespace Manifold3

namespace IsHeegaardSplitting

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ}

/-- Two embeddings of the standard handlebody of genus `g` whose images cover the space, each
image meeting the other exactly in the image of the boundary surface, give a Heegaard splitting
of genus `g`. -/
theorem of_isEmbedding {φ₁ φ₂ : handlebody g → M} (h₁ : IsEmbedding φ₁) (h₂ : IsEmbedding φ₂)
    (hc : range φ₁ ∪ range φ₂ = univ)
    (hf₁ : ∀ x, φ₁ x ∈ range φ₂ ↔ (x : ℂ × ℝ) ∈ frontier (handlebody g))
    (hf₂ : ∀ x, φ₂ x ∈ range φ₁ ↔ (x : ℂ × ℝ) ∈ frontier (handlebody g)) :
    IsHeegaardSplitting g (range φ₁) (range φ₂) := by
  refine ⟨hc, ⟨h₁.toHomeomorph.symm, fun x => ?_⟩, ⟨h₂.toHomeomorph.symm, fun x => ?_⟩⟩
  · rw [← hf₁, ← h₁.toHomeomorph_apply_coe, Homeomorph.apply_symm_apply]
  · rw [← hf₂, ← h₂.toHomeomorph_apply_coe, Homeomorph.apply_symm_apply]

/-- For two embeddings of the standard handlebody whose images cover the space, the second
meeting the first exactly in the image of the boundary surface, the interior of the first image
is the complement of the second image. -/
theorem interior_range_of_isEmbedding {φ₁ φ₂ : handlebody g → M} (h₂ : IsEmbedding φ₂)
    (hc : range φ₁ ∪ range φ₂ = univ)
    (hf₂ : ∀ x, φ₂ x ∈ range φ₁ ↔ (x : ℂ × ℝ) ∈ frontier (handlebody g)) :
    interior (range φ₁) = (range φ₂)ᶜ := by
  have hK : CompactSpace (handlebody g) := isCompact_iff_compactSpace.1 (isCompact_handlebody g)
  have hcl : IsClosed (range φ₂) := (isCompact_range h₂.continuous).isClosed
  refine Subset.antisymm (fun x hx hx' => ?_) (interior_maximal (fun x hx => ?_) hcl.isOpen_compl)
  · obtain ⟨y, rfl⟩ := hx'
    have hU : IsOpen (φ₂ ⁻¹' interior (range φ₁)) := isOpen_interior.preimage h₂.continuous
    obtain ⟨V, hV, hUV⟩ := isOpen_induced_iff.1 hU
    have hy : (y : ℂ × ℝ) ∈ V := by
      have : y ∈ Subtype.val ⁻¹' V := hUV ▸ hx
      exact this
    have hyc : (y : ℂ × ℝ) ∈ closure (interior (handlebody g)) := by
      rw [closure_interior_handlebody]
      exact y.2
    obtain ⟨w, hwV, hwi⟩ := mem_closure_iff.1 hyc V hV hy
    have hw : (⟨w, interior_subset hwi⟩ : handlebody g) ∈ φ₂ ⁻¹' interior (range φ₁) := by
      rw [← hUV]
      exact hwV
    exact ((hf₂ ⟨w, interior_subset hwi⟩).1 (interior_subset hw)).2 hwi
  · have h := hc ▸ mem_univ x
    exact h.resolve_right hx

variable {H₁ H₂ : Set M} (h : IsHeegaardSplitting g H₁ H₂)

/-- An embedding of the standard handlebody onto the first piece of a Heegaard splitting: the
inverse of a homeomorphism of the piece onto the standard handlebody under which the points of
the second piece go to the boundary surface. -/
noncomputable def fstEmbedding (x : handlebody g) : M :=
  ((Classical.choose h.exists_homeomorph_fst).symm x : H₁)

/-- An embedding of the standard handlebody onto the second piece of a Heegaard splitting: the
inverse of a homeomorphism of the piece onto the standard handlebody under which the points of
the first piece go to the boundary surface. -/
noncomputable def sndEmbedding (x : handlebody g) : M :=
  ((Classical.choose h.exists_homeomorph_snd).symm x : H₂)

/-- The map `fstEmbedding` from the standard handlebody to the manifold of a Heegaard splitting is a
topological embedding. -/
theorem isEmbedding_fstEmbedding : IsEmbedding h.fstEmbedding :=
  IsEmbedding.subtypeVal.comp (Classical.choose h.exists_homeomorph_fst).symm.isEmbedding

/-- The map `sndEmbedding` from the standard handlebody to the manifold of a Heegaard splitting is a
topological embedding. -/
theorem isEmbedding_sndEmbedding : IsEmbedding h.sndEmbedding :=
  IsEmbedding.subtypeVal.comp (Classical.choose h.exists_homeomorph_snd).symm.isEmbedding

/-- The first embedding fills the first piece. -/
theorem range_fstEmbedding : range h.fstEmbedding = H₁ := by
  have e : h.fstEmbedding = Subtype.val ∘ (Classical.choose h.exists_homeomorph_fst).symm := rfl
  rw [e, range_comp, Homeomorph.range_coe, image_univ, Subtype.range_coe]

/-- The second embedding fills the second piece. -/
theorem range_sndEmbedding : range h.sndEmbedding = H₂ := by
  have e : h.sndEmbedding = Subtype.val ∘ (Classical.choose h.exists_homeomorph_snd).symm := rfl
  rw [e, range_comp, Homeomorph.range_coe, image_univ, Subtype.range_coe]

/-- The images of the two embeddings cover the space. -/
theorem range_union_range : range h.fstEmbedding ∪ range h.sndEmbedding = univ := by
  rw [h.range_fstEmbedding, h.range_sndEmbedding, h.union_eq_univ]

/-- The first embedding sends exactly the boundary surface into the second piece. -/
theorem fstEmbedding_mem_range_iff (x : handlebody g) :
    h.fstEmbedding x ∈ range h.sndEmbedding ↔ (x : ℂ × ℝ) ∈ frontier (handlebody g) := by
  have key := Classical.choose_spec h.exists_homeomorph_fst
    ((Classical.choose h.exists_homeomorph_fst).symm x)
  rw [Homeomorph.apply_symm_apply] at key
  rw [h.range_sndEmbedding]
  exact key

/-- The second embedding sends exactly the boundary surface into the first piece. -/
theorem sndEmbedding_mem_range_iff (x : handlebody g) :
    h.sndEmbedding x ∈ range h.fstEmbedding ↔ (x : ℂ × ℝ) ∈ frontier (handlebody g) := by
  have key := Classical.choose_spec h.exists_homeomorph_snd
    ((Classical.choose h.exists_homeomorph_snd).symm x)
  rw [Homeomorph.apply_symm_apply] at key
  rw [h.range_fstEmbedding]
  exact key

end IsHeegaardSplitting

end Manifold3

/-
The gluing map of two embedded handlebodies that meet in their boundary surfaces.
-/
import Canon.Manifold3.Heegaard
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The gluing homeomorphism of two embedded handlebodies

Two embeddings of spaces into a common space, whose images meet exactly in the images of two
given subsets, identify these subsets by a homeomorphism: the second embedding inverted on the
first. For two embeddings of the standard handlebody of genus `g` meeting exactly in the images
of its boundary surface this is the gluing map of the Heegaard splitting.

## Main results

* `Topology.IsEmbedding.exists_homeomorph_of_mem_range_iff`: the homeomorphism between the two
  subsets, for embeddings of any two spaces.
* `Manifold3.exists_gluing_homeomorph`: the gluing homeomorphism of the boundary surface of the
  standard handlebody.
-/

open Topology

/-- Two embeddings `φ₁ : X → M` and `φ₂ : Y → M` whose images meet exactly in `φ₁ '' A` and in
`φ₂ '' B` give a continuous map `f : A → B` with `φ₂ (f x) = φ₁ x`. -/
theorem Topology.IsEmbedding.exists_continuous_of_mem_range_iff {X Y M : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace M] {φ₁ : X → M} {φ₂ : Y → M}
    (h₁ : IsEmbedding φ₁) (h₂ : IsEmbedding φ₂) {A : Set X} {B : Set Y}
    (hA : ∀ x, φ₁ x ∈ Set.range φ₂ ↔ x ∈ A) (hB : ∀ y, φ₂ y ∈ Set.range φ₁ ↔ y ∈ B) :
    ∃ f : A → B, Continuous f ∧ ∀ x : A, φ₂ (f x) = φ₁ x := by
  let e := h₂.toHomeomorph
  have he : ∀ p : Set.range φ₂, φ₂ (e.symm p) = p := fun p =>
    congrArg Subtype.val (e.apply_symm_apply p)
  have hm : ∀ x : A, φ₁ x ∈ Set.range φ₂ := fun x => (hA x).2 x.2
  refine ⟨fun x => ⟨e.symm ⟨φ₁ x, hm x⟩, (hB _).1 ⟨x, (he ⟨φ₁ x, hm x⟩).symm⟩⟩, ?_,
    fun x => he _⟩
  exact (e.symm.continuous.comp
    ((h₁.continuous.comp continuous_subtype_val).subtype_mk hm)).subtype_mk _

/-- Two embeddings `φ₁ : X → M` and `φ₂ : Y → M` whose images meet exactly in `φ₁ '' A` and in
`φ₂ '' B` give a homeomorphism `S : A ≃ₜ B` with `φ₂ (S x) = φ₁ x`. -/
theorem Topology.IsEmbedding.exists_homeomorph_of_mem_range_iff {X Y M : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace M] {φ₁ : X → M} {φ₂ : Y → M}
    (h₁ : IsEmbedding φ₁) (h₂ : IsEmbedding φ₂) {A : Set X} {B : Set Y}
    (hA : ∀ x, φ₁ x ∈ Set.range φ₂ ↔ x ∈ A) (hB : ∀ y, φ₂ y ∈ Set.range φ₁ ↔ y ∈ B) :
    ∃ S : A ≃ₜ B, ∀ x : A, φ₂ (S x) = φ₁ x := by
  obtain ⟨f, hf, hf'⟩ := h₁.exists_continuous_of_mem_range_iff h₂ hA hB
  obtain ⟨f', hf₂, hf₂'⟩ := h₂.exists_continuous_of_mem_range_iff h₁ hB hA
  refine ⟨⟨⟨f, f', fun x => ?_, fun y => ?_⟩, hf, hf₂⟩, hf'⟩
  · exact Subtype.ext (h₁.injective ((hf₂' _).trans (hf' x)))
  · exact Subtype.ext (h₂.injective ((hf' _).trans (hf₂' y)))

namespace Manifold3

/-- Two embeddings `φ₁` and `φ₂` of the standard handlebody of genus `g` whose images meet
exactly in the images of its boundary surface differ there by a homeomorphism `S` of the
boundary surface: `φ₂ (S x) = φ₁ x`. This is the gluing map of the Heegaard splitting. -/
theorem exists_gluing_homeomorph {M : Type*} [TopologicalSpace M] {g : ℕ}
    {φ₁ φ₂ : handlebody g → M} (h₁ : IsEmbedding φ₁) (h₂ : IsEmbedding φ₂)
    (hf₁ : ∀ x, φ₁ x ∈ Set.range φ₂ ↔ (x : ℂ × ℝ) ∈ frontier (handlebody g))
    (hf₂ : ∀ x, φ₂ x ∈ Set.range φ₁ ↔ (x : ℂ × ℝ) ∈ frontier (handlebody g)) :
    ∃ S : {x : handlebody g // (x : ℂ × ℝ) ∈ frontier (handlebody g)} ≃ₜ
        {x : handlebody g // (x : ℂ × ℝ) ∈ frontier (handlebody g)},
      ∀ x, φ₂ (S x) = φ₁ x :=
  h₁.exists_homeomorph_of_mem_range_iff h₂ (A := {x | (x : ℂ × ℝ) ∈ frontier (handlebody g)})
    (B := {x | (x : ℂ × ℝ) ∈ frontier (handlebody g)}) hf₁ hf₂

end Manifold3

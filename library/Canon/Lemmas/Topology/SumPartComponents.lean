/-
The components of a part of a disjoint union.
-/
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.LocalAtTarget

/-!
# Components of a part of a disjoint union

The components of a subset of a disjoint union are those of its parts in the two summands.

* `ConnectedComponents.partsEquiv`
-/

open Set Function Topology Sum

noncomputable section

namespace ConnectedComponents

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {V : Set (A ⊕ B)} {V₁ : Set A}
  {V₂ : Set B}

/-- A part of a disjoint union is the disjoint union of its parts in the summands. -/
theorem isHomeomorph_parts (h₁ : ∀ a, inl a ∈ V ↔ a ∈ V₁) (h₂ : ∀ b, inr b ∈ V ↔ b ∈ V₂) :
    IsHomeomorph (Sum.elim (fun a : V₁ => (⟨inl a, (h₁ a).2 a.2⟩ : V))
      fun b : V₂ => ⟨inr b, (h₂ b).2 b.2⟩) := by
  obtain rfl : V₁ = inl ⁻¹' V := Set.ext fun a => (h₁ a).symm
  obtain rfl : V₂ = inr ⁻¹' V := Set.ext fun a => (h₂ a).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · fun_prop
  · exact (IsOpenEmbedding.inl.isOpenMap.restrictPreimage V).sumElim
      (IsOpenEmbedding.inr.isOpenMap.restrictPreimage V)
  · rintro (a | a) (b | b) h
    · exact congrArg inl (Subtype.ext (inl_injective (congrArg Subtype.val h)))
    · exact (inl_ne_inr (congrArg Subtype.val h)).elim
    · exact (inr_ne_inl (congrArg Subtype.val h)).elim
    · exact congrArg inr (Subtype.ext (inr_injective (congrArg Subtype.val h)))
  · rintro ⟨a | b, h⟩
    exacts [⟨inl ⟨a, h⟩, rfl⟩, ⟨inr ⟨b, h⟩, rfl⟩]

/-- **The components of a part of a disjoint union** are those of its parts in the summands. -/
def partsEquiv (h₁ : ∀ a, inl a ∈ V ↔ a ∈ V₁) (h₂ : ∀ b, inr b ∈ V ↔ b ∈ V₂) :
    ConnectedComponents V ≃ ConnectedComponents V₁ ⊕ ConnectedComponents V₂ where
  toFun := ((continuous_coe.sumMap continuous_coe).comp
    (isHomeomorph_parts h₁ h₂).homeomorph.symm.continuous).connectedComponentsLift
  invFun := Sum.elim
    (((isHomeomorph_parts h₁ h₂).continuous.comp continuous_inl).connectedComponentsMap)
    (((isHomeomorph_parts h₁ h₂).continuous.comp continuous_inr).connectedComponentsMap)
  left_inv c := by
    obtain ⟨x, rfl⟩ := surjective_coe c
    obtain ⟨x, rfl⟩ := (isHomeomorph_parts h₁ h₂).homeomorph.surjective x
    refine (congrArg (fun y => Sum.elim _ _ (Sum.map mk mk y))
      ((isHomeomorph_parts h₁ h₂).homeomorph.symm_apply_apply x)).trans ?_
    rcases x with a | b <;> rfl
  right_inv c := by
    rcases c with c | c <;> obtain ⟨a, rfl⟩ := surjective_coe c
    · exact congrArg (Sum.map mk mk)
        ((isHomeomorph_parts h₁ h₂).homeomorph.symm_apply_apply (inl a))
    · exact congrArg (Sum.map mk mk)
        ((isHomeomorph_parts h₁ h₂).homeomorph.symm_apply_apply (inr a))

theorem partsEquiv_inl (h₁ : ∀ a, inl a ∈ V ↔ a ∈ V₁) (h₂ : ∀ b, inr b ∈ V ↔ b ∈ V₂) {a : A}
    (h : inl a ∈ V) : partsEquiv h₁ h₂ (.mk ⟨inl a, h⟩) = inl (.mk ⟨a, (h₁ a).1 h⟩) :=
  (partsEquiv h₁ h₂).eq_symm_apply.1 rfl

theorem partsEquiv_inr (h₁ : ∀ a, inl a ∈ V ↔ a ∈ V₁) (h₂ : ∀ b, inr b ∈ V ↔ b ∈ V₂) {b : B}
    (h : inr b ∈ V) : partsEquiv h₁ h₂ (.mk ⟨inr b, h⟩) = inr (.mk ⟨b, (h₂ b).1 h⟩) :=
  (partsEquiv h₁ h₂).eq_symm_apply.1 rfl

end ConnectedComponents

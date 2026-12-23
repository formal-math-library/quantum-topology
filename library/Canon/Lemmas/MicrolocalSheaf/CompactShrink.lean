/-
Shrinking neighbourhoods of two compact sets around their intersection.
-/
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Sets.Opens

/-!
# Neighbourhoods of two compact sets

Neighbourhoods of two compact sets of a Hausdorff space shrink until their intersection lies in a
given neighbourhood of the intersection of the two sets.

## Main results

* `TopologicalSpace.Opens.exists_le_inf_le_of_isCompact`.
-/

open TopologicalSpace

namespace TopologicalSpace.Opens

/-- Given open sets around two compact sets and one around their intersection, there are smaller
open sets around the two that meet only inside the third. -/
theorem exists_le_inf_le_of_isCompact {X : Type*} [TopologicalSpace X] [T2Space X] {K₁ K₂ : Set X}
    (h₁ : IsCompact K₁) (h₂ : IsCompact K₂) {V₁ V₂ O : Opens X} (hV₁ : K₁ ⊆ V₁) (hV₂ : K₂ ⊆ V₂)
    (hO : K₁ ∩ K₂ ⊆ O) :
    ∃ W₁ W₂ : Opens X, W₁ ≤ V₁ ∧ W₂ ≤ V₂ ∧ K₁ ⊆ W₁ ∧ K₂ ⊆ W₂ ∧ W₁ ⊓ W₂ ≤ O := by
  obtain ⟨A₁, A₂, hA₁, hA₂, hKA₁, hKA₂, hA⟩ := SeparatedNhds.of_isCompact_isCompact
    (h₁.diff O.isOpen) (h₂.diff O.isOpen)
    (Set.disjoint_left.2 fun x hx hx' => hx.2 (hO ⟨hx.1, hx'.1⟩))
  refine ⟨V₁ ⊓ (⟨A₁, hA₁⟩ ⊔ O), V₂ ⊓ (⟨A₂, hA₂⟩ ⊔ O), inf_le_left, inf_le_left, fun x hx => ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · by_cases h : x ∈ O
    exacts [⟨hV₁ hx, Or.inr h⟩, ⟨hV₁ hx, Or.inl (hKA₁ ⟨hx, h⟩)⟩]
  · by_cases h : x ∈ O
    exacts [⟨hV₂ hx, Or.inr h⟩, ⟨hV₂ hx, Or.inl (hKA₂ ⟨hx, h⟩)⟩]
  · exact hx.1.2.elim
      (fun h => hx.2.2.elim (fun h' => (Set.disjoint_left.1 hA h h').elim) id) id

end TopologicalSpace.Opens

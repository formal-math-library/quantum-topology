/-
Extending an embedding of an open subspace by the identity.
-/
import Mathlib.Topology.Separation.Hausdorff

/-!
# Extending an embedding of an open subspace by the identity

## Main results

* `Published3.exists_isClosedEmbedding_extend`: an embedding of an open subspace of a Hausdorff
  space into itself that is the identity off a compact set extends to the whole space.
-/

open Function Set Topology

namespace Published3

/-- A map of an open part of a Hausdorff space into itself that is the identity off a compact set
extends to the space by the identity; the extension of an embedding is a closed embedding. -/
theorem exists_isClosedEmbedding_extend {C Q : Type*} [TopologicalSpace C] [TopologicalSpace Q]
    [T2Space Q] {j : C → Q} (hj : IsOpenEmbedding j) {φ : C → C} (hφ : Continuous φ)
    (hi : Injective φ) {L : Set C} (hL : IsCompact L) (hoff : ∀ z ∉ L, φ z = z) :
    ∃ Φ : Q → Q, IsClosedEmbedding Φ ∧ range Φ = (j '' (range φ)ᶜ)ᶜ := by
  classical
  have hex : ∀ y : Q, ∃ y' : Q, (∀ z, j z = y → j (φ z) = y') ∧ (y ∉ range j → y' = y) := by
    intro y
    by_cases hy : y ∈ range j
    · obtain ⟨z, rfl⟩ := hy
      exact ⟨j (φ z), fun w hw => by rw [hj.injective hw], fun h => absurd ⟨z, rfl⟩ h⟩
    · exact ⟨y, fun z hz => absurd ⟨z, hz⟩ hy, fun _ => rfl⟩
  choose Φ h1 h2 using hex
  have h1' : ∀ z, Φ (j z) = j (φ z) := fun z => (h1 _ z rfl).symm
  have hLc : IsClosed (j '' L) := (hL.image hj.continuous).isClosed
  have hid : ∀ y ∉ j '' L, Φ y = y := fun y hy => by
    by_cases hr : y ∈ range j
    · obtain ⟨z, rfl⟩ := hr
      rw [h1', hoff z fun hz => hy ⟨z, hz, rfl⟩]
    · exact h2 y hr
  have hc : Continuous Φ := continuous_iff_continuousAt.2 fun y => by
    by_cases hy : y ∈ j '' L
    · obtain ⟨z, -, rfl⟩ := hy
      refine hj.continuousAt_iff.1 ?_
      rw [show Φ ∘ j = j ∘ φ from funext h1']
      exact (hj.continuous.comp hφ).continuousAt
    · refine continuousAt_id.congr ?_
      filter_upwards [hLc.isOpen_compl.mem_nhds hy] with w hw using (hid w hw).symm
  have hinj : Injective Φ := fun y y' h => by
    by_cases hy : y ∈ range j <;> by_cases hy' : y' ∈ range j
    · obtain ⟨z, rfl⟩ := hy
      obtain ⟨z', rfl⟩ := hy'
      rw [h1', h1'] at h
      rw [hi (hj.injective h)]
    · obtain ⟨z, rfl⟩ := hy
      rw [h1', h2 _ hy'] at h
      exact absurd ⟨_, h⟩ hy'
    · obtain ⟨z', rfl⟩ := hy'
      rw [h1', h2 _ hy] at h
      exact absurd ⟨_, h.symm⟩ hy
    · rwa [h2 _ hy, h2 _ hy'] at h
  refine ⟨Φ, .of_continuous_injective_isClosedMap hc hinj fun S hS => ?_, ?_⟩
  · have hfix : ∀ y ∈ closure (S \ j '' L), Φ y = y := fun y hy =>
      closure_minimal (fun w hw => hid w hw.2) (isClosed_eq hc continuous_id) hy
    have h3 : Φ '' S = Φ '' (S ∩ j '' L) ∪ closure (S \ j '' L) := by
      refine subset_antisymm ?_ (union_subset (image_mono inter_subset_left) fun y hy =>
        ⟨y, closure_minimal sdiff_subset hS hy, hfix y hy⟩)
      rintro _ ⟨y, hy, rfl⟩
      by_cases hyL : y ∈ j '' L
      · exact .inl ⟨y, ⟨hy, hyL⟩, rfl⟩
      · exact .inr (subset_closure (by rw [hid y hyL]; exact ⟨hy, hyL⟩))
    rw [h3]
    exact (((hL.image hj.continuous).inter_left hS).image hc).isClosed.union isClosed_closure
  · ext y
    constructor
    · rintro ⟨y, rfl⟩ ⟨z, hz, he⟩
      by_cases hy : y ∈ range j
      · obtain ⟨w, rfl⟩ := hy
        rw [h1'] at he
        exact hz ⟨w, (hj.injective he).symm⟩
      · rw [h2 y hy] at he
        exact hy ⟨z, he⟩
    · intro hy
      by_cases hr : y ∈ range j
      · obtain ⟨z, rfl⟩ := hr
        obtain ⟨w, rfl⟩ := not_not.1 fun hz => hy ⟨z, hz, rfl⟩
        exact ⟨j w, h1' w⟩
      · exact ⟨y, h2 y hr⟩

end Published3

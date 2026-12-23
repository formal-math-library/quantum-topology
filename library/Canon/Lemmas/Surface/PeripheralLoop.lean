/-
Peripheral loops: they are simple closed curves, homeomorphisms preserve them, compact spaces
have none, and the round ones of a finitely punctured plane are known.
-/
import Canon.Surface.Peripheral
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.PuncturedPlane

/-!
# Lemmas on peripheral loops

General facts about `Surface.IsPeripheralLoop`, and the round circles of a subset of the plane
as peripheral loops, as simple closed curves and as curves bounding a disc.
-/

namespace Surface

open Topology Set Metric

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A peripheral loop is a simple closed curve. -/
theorem IsPeripheralLoop.isSimpleClosedCurve {C : Set X} (h : IsPeripheralLoop C) :
    IsSimpleClosedCurve C := by
  obtain ⟨f, hf, rfl⟩ := h
  have hmem : ∀ z : Circle, (z : ℂ) ∈ closedBall (0 : ℂ) 1 \ {0} := fun z =>
    ⟨by simp [Circle.norm_coe], by simp⟩
  refine ⟨fun z => f ⟨z, hmem z⟩, hf.isEmbedding.comp ?_, ?_⟩
  · exact IsEmbedding.of_comp (by fun_prop) continuous_subtype_val IsEmbedding.subtypeVal
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨⟨z, hmem z⟩, Circle.norm_coe z, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩

/-- A homeomorphism carries peripheral loops to peripheral loops. -/
theorem IsPeripheralLoop.image_homeomorph (e : X ≃ₜ Y) {C : Set X} (h : IsPeripheralLoop C) :
    IsPeripheralLoop (e '' C) := by
  obtain ⟨f, hf, rfl⟩ := h
  exact ⟨e ∘ f, e.isClosedEmbedding.comp hf, by rw [image_comp]⟩

/-- A compact space has no peripheral loops. -/
theorem not_isPeripheralLoop_of_compactSpace [CompactSpace X] (C : Set X) :
    ¬ IsPeripheralLoop C := by
  rintro ⟨f, hf, -⟩
  exact PuncturedDisc.not_compactSpace hf.compactSpace

/-- A round circle that lies in a subset `U` of the plane is a simple closed curve of `U`. -/
theorem isSimpleClosedCurve_round_circle {U : Set ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hS : sphere c r ⊆ U) : IsSimpleClosedCurve {x : ↥U | (x : ℂ) ∈ sphere c r} :=
  PuncturedPlane.exists_isEmbedding_circle hr hS

/-- A round circle in a subset `U` of the plane bounds a disc in `U` exactly when the round
closed disc lies in `U`. -/
theorem boundsDisk_round_circle_iff {U : Set ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hS : sphere c r ⊆ U) :
    BoundsDisk {x : ↥U | (x : ℂ) ∈ sphere c r} ↔ closedBall c r ⊆ U :=
  PuncturedPlane.exists_isEmbedding_closedBall_iff hr hS

/-- A round circle in the plane with finitely many points removed is a peripheral loop exactly
when one removed point lies inside it, or all of them do. -/
theorem isPeripheralLoop_round_circle_iff {U : Set ℂ} (hU : Uᶜ.Finite) {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hS : sphere c r ⊆ U) :
    IsPeripheralLoop {x : ↥U | (x : ℂ) ∈ sphere c r} ↔
      (∃ v, Uᶜ ∩ ball c r = {v}) ∨ Uᶜ ⊆ ball c r :=
  PuncturedPlane.exists_isClosedEmbedding_iff hU hr hS

/-- Every round circle of the plane is a peripheral loop: the plane is a sphere with one
puncture, and the circle goes around it. -/
theorem isPeripheralLoop_complex_sphere (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPeripheralLoop (sphere c r) := by
  have h : IsPeripheralLoop {x : ↥(univ : Set ℂ) | (x : ℂ) ∈ sphere c r} :=
    (isPeripheralLoop_round_circle_iff (by simp) hr (subset_univ _)).2 (Or.inr (by simp))
  have h' := h.image_homeomorph (Homeomorph.Set.univ ℂ)
  have heq : Homeomorph.Set.univ ℂ '' {x : ↥(univ : Set ℂ) | (x : ℂ) ∈ sphere c r} =
      sphere c r := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hz
      exact ⟨⟨z, mem_univ z⟩, hz, rfl⟩
  rwa [heq] at h'

/-- A subset of a subspace `W` bounds a disc in `W` exactly when it is the boundary circle of
an embedded closed disc of the ambient space that lies in `W`. -/
theorem boundsDisk_subtype_iff {W : Set X} {C : Set ↥W} :
    BoundsDisk C ↔ ∃ f : closedBall (0 : ℂ) 1 → X, IsEmbedding f ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = Subtype.val '' C ∧ range f ⊆ W := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨Subtype.val ∘ f, IsEmbedding.subtypeVal.comp hf, by rw [image_comp], ?_⟩
    rintro _ ⟨z, rfl⟩
    exact (f z).2
  · rintro ⟨f, hf, hC, hW⟩
    refine ⟨fun z => ⟨f z, hW (mem_range_self z)⟩, ?_, ?_⟩
    · exact IsEmbedding.of_comp (hf.continuous.subtype_mk _) continuous_subtype_val hf
    · apply Subtype.val_injective.image_injective
      rw [← hC, ← image_comp]
      rfl

/-- The punctured plane is the complement of the set `{0}`. -/
theorem compl_setOf_ne_zero : {z : ℂ | z ≠ 0}ᶜ = {0} := by
  ext z
  simp

/-- The plane without `0` and `1` is the complement of the set `{0, 1}`. -/
theorem compl_setOf_ne_zero_and_ne_one : {z : ℂ | z ≠ 0 ∧ z ≠ 1}ᶜ = {0, 1} := by
  ext z
  simp only [mem_compl_iff, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  tauto

/-- The plane without `0`, `1` and `3` is the complement of the set `{0, 1, 3}`. -/
theorem compl_setOf_ne_zero_and_ne_one_and_ne_three :
    {z : ℂ | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 3}ᶜ = {0, 1, 3} := by
  ext z
  simp only [mem_compl_iff, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  tauto

end Surface

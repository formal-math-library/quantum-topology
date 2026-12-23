/-
Orientations of a pocset through given partial orientations.
-/
import Canon.Lemmas.SurfaceSubgroups.Pocset.Basic

/-!
# Completing partial orientations

A set of halfspaces no two of which lie in complementary position, and which misses both sides of
only finitely many walls, extends to an orientation.

* `SurfaceSubgroups.Pocset.exists_isOrientation_superset`: the extension.
-/

universe u

open Set

namespace SurfaceSubgroups.Pocset

variable {P : Type u} [PartialOrder P] [Compl P] [IsPocset P]

/-- One more wall can be oriented compatibly. -/
theorem exists_compatible_insert {S : Set P} (hS : ∀ a ∈ S, ∀ b ∈ S, ¬a ≤ bᶜ) (c : P) :
    ∃ S', S ⊆ S' ∧ (∀ a ∈ S', ∀ b ∈ S', ¬a ≤ bᶜ) ∧ (c ∈ S' ∨ cᶜ ∈ S') := by
  have key : ∀ d, (∀ a ∈ S, ¬a ≤ dᶜ) →
      ∃ S', S ⊆ S' ∧ (∀ a ∈ S', ∀ b ∈ S', ¬a ≤ bᶜ) ∧ d ∈ S' := by
    intro d hd
    refine ⟨insert d S, subset_insert d S, ?_, mem_insert d S⟩
    rintro a (rfl | ha) b (rfl | hb)
    · exact IsPocset.not_le_compl _
    · exact fun h => hd b hb (le_compl_iff.1 h)
    · exact hd a ha
    · exact hS a ha b hb
  by_cases h : ∀ a ∈ S, ¬a ≤ cᶜ
  · obtain ⟨S', h₁, h₂, h₃⟩ := key c h
    exact ⟨S', h₁, h₂, Or.inl h₃⟩
  · push Not at h
    obtain ⟨a, ha, hac⟩ := h
    obtain ⟨S', h₁, h₂, h₃⟩ := key cᶜ fun b hb hbc => by
      rw [compl_compl'] at hbc
      exact hS b hb a ha (hbc.trans (le_compl_iff.1 hac))
    exact ⟨S', h₁, h₂, Or.inr h₃⟩

/-- A compatible set of halfspaces that decides all but finitely many walls extends to an
orientation. -/
theorem exists_isOrientation_superset {S : Set P} (hS : ∀ a ∈ S, ∀ b ∈ S, ¬a ≤ bᶜ)
    (hfin : {a | a ∉ S ∧ aᶜ ∉ S}.Finite) : ∃ ω, IsOrientation ω ∧ S ⊆ ω := by
  suffices h : ∀ F : Set P, F.Finite → ∃ S', S ⊆ S' ∧ (∀ a ∈ S', ∀ b ∈ S', ¬a ≤ bᶜ) ∧
      ∀ a ∈ F, a ∈ S' ∨ aᶜ ∈ S' by
    obtain ⟨ω, hsub, hcomp, htot⟩ := h _ hfin
    have htot' : ∀ a, a ∈ ω ∨ aᶜ ∈ ω := fun a => by
      by_cases ha : a ∈ S
      · exact Or.inl (hsub ha)
      by_cases ha' : aᶜ ∈ S
      · exact Or.inr (hsub ha')
      exact htot a ⟨ha, ha'⟩
    refine ⟨ω, ⟨fun a => ⟨fun ha ha' => hcomp a ha aᶜ ha' (compl_compl' a).ge, fun ha =>
      (htot' a).resolve_right ha⟩, fun a b ha hab => (htot' b).resolve_right fun hb => ?_⟩, hsub⟩
    exact hcomp a ha bᶜ hb (by rwa [compl_compl'])
  intro F hF
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨S, subset_rfl, hS, fun a ha => absurd ha (notMem_empty a)⟩
  | @insert c F _ _ ih =>
    obtain ⟨S', h₁, h₂, h₃⟩ := ih
    obtain ⟨S'', k₁, k₂, k₃⟩ := exists_compatible_insert h₂ c
    refine ⟨S'', h₁.trans k₁, k₂, fun a ha => ?_⟩
    rcases ha with rfl | ha
    · exact k₃
    · exact (h₃ a ha).imp (fun h => k₁ h) (fun h => k₁ h)

end SurfaceSubgroups.Pocset

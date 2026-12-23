/-
Two triangulations cut along one spine are joined by elementary steps.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DiscMoves.Renaming
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutDisc

/-!
# Steps between two triangulations with one spine

Two triangulated spheres are cut along full spines.  When a bijection of the rims follows the walk
along the spines and keeps, under injective names of the vertices, the vertices passed, the
triangles are joined by elementary steps that protect the vertices on the spine.

## Main results

* `IsCutRim.map_cutRimList_eq`: the rims have one word.
* `IsCutRim.reach_cut`: the steps.
-/

universe t t'

noncomputable section

namespace ShortProofs.TuraevViroExtended

open Equiv DiscMoves
open scoped Classical

variable {D V E F Rm : Type t} [Finite D] {M : CombinatorialMapB D V E F} {A : Set F} {Γ : Set E}
  {j : Rm → D} {ν : Perm Rm} [Finite Rm]
  {D' V' E' F' Rm' : Type t'} [Finite D'] {M' : CombinatorialMapB D' V' E' F'} {A' : Set F'}
  {Γ' : Set E'} {j' : Rm' → D'} {ν' : Perm Rm'} [Finite Rm']
  {W : Type*} {φ : V → W} {φ' : V' → W}

namespace IsCutRim

variable (h : IsCutRim M A Γ j ν) (h' : IsCutRim M' A' Γ' j' ν')

/-- Rims that follow each other have one word of vertices. -/
theorem map_cutRimList_eq (σ : Rm ≃ Rm') (hσ : ∀ b, σ (ν b) = ν' (σ b))
    (hv : ∀ b, φ' (M'.vert (M'.flip (j' (σ b)))) = φ (M.vert (M.flip (j b)))) (b₀ : Rm) :
    (h.cutRimList b₀).map (φ ∘ h.cutBelow) =
      (h'.cutRimList (σ b₀)).map (φ' ∘ h'.cutBelow) := by
  have hsemi : Function.Semiconj σ (⇑ν⁻¹) (⇑ν'⁻¹) := fun b => ν'.injective (by
    show ν' (σ (ν⁻¹ b)) = ν' (ν'⁻¹ (σ b))
    rw [← hσ, show ν (ν⁻¹ b) = b from ν.apply_symm_apply b,
      show ν' (ν'⁻¹ (σ b)) = σ b from ν'.apply_symm_apply _])
  have hiter : ∀ i, (⇑ν'⁻¹)^[i] (σ b₀) = σ ((⇑ν⁻¹)^[i] b₀) := fun i =>
    ((hsemi.iterate_right i) b₀).symm
  have hper : Function.minimalPeriod (⇑ν⁻¹) b₀ = Function.minimalPeriod (⇑ν'⁻¹) (σ b₀) :=
    Function.minimalPeriod_eq_minimalPeriod_iff.2 fun n => by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.IsPeriodicPt, Function.IsFixedPt,
        hiter, σ.injective.eq_iff]
  rw [← List.map_map, ← List.map_map, h.map_cutRimList, h'.map_cutRimList, List.map_map,
    List.map_map, ← hper]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, hiter]
  exact (hv _).symm

variable [DecidableEq V] [DecidableEq V'] [DecidableEq W] [Infinite W]

include h h'

/-- **Two triangulations cut along one spine are joined by elementary steps.** -/
theorem reach_cut (hf : IsFullSpine M A Γ) (hs : IsSphereSpine M A Γ)
    (hf' : IsFullSpine M' A' Γ') (hs' : IsSphereSpine M' A' Γ') (hφ : Function.Injective φ)
    (hφ' : Function.Injective φ') (σ : Rm ≃ Rm') (hσ : ∀ b, σ (ν b) = ν' (σ b))
    (hv : ∀ b, φ' (M'.vert (M'.flip (j' (σ b)))) = φ (M.vert (M.flip (j b))))
    {T T' : Finset (Finset W)}
    (hT : ∀ t, t ∈ T ↔ ∃ d, M.face d ∈ A ∧ t = (corners M d).image φ)
    (hT' : ∀ t, t ∈ T' ↔ ∃ d, M'.face d ∈ A' ∧ t = (corners M' d).image φ') :
    Reach (φ '' {v | OnSpine M Γ v}) T T' := by
  obtain ⟨b₀⟩ := h.nonempty_of_spine hs
  have hmain := reach_of_map_eq (π := φ ∘ h.cutBelow) (π' := φ' ∘ h'.cutBelow)
    (h.disc_cut hf hs b₀) ((h.isImmersed_cut hf hs b₀).comp hφ)
    (h'.disc_cut hf' hs' (σ b₀)) ((h'.isImmersed_cut hf' hs' (σ b₀)).comp hφ')
    (h.map_cutRimList_eq h' σ hσ hv b₀)
  have hrim : rimImage (φ ∘ h.cutBelow) (h.cutRimList b₀) = φ '' {v | OnSpine M Γ v} := by
    rw [← h.rimImage_cut hf hs b₀]
    ext x
    simp [rimImage]
  have hT₁ : T = h.cutTriangles.image (Finset.image (φ ∘ h.cutBelow)) := by
    ext t
    rw [hT]
    simp only [Finset.mem_image, h.mem_cutTriangles]
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact ⟨_, ⟨⟨d, hd⟩, rfl⟩, by rw [← Finset.image_image, h.image_cutTriangle, corners]; congr!⟩
    · rintro ⟨_, ⟨d, rfl⟩, rfl⟩
      exact ⟨d.1, d.2, by rw [← Finset.image_image, h.image_cutTriangle, corners]; congr!⟩
  have hT₂ : T' = h'.cutTriangles.image (Finset.image (φ' ∘ h'.cutBelow)) := by
    ext t
    rw [hT']
    simp only [Finset.mem_image, h'.mem_cutTriangles]
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact ⟨_, ⟨⟨d, hd⟩, rfl⟩, by rw [← Finset.image_image, h'.image_cutTriangle, corners]; congr!⟩
    · rintro ⟨_, ⟨d, rfl⟩, rfl⟩
      exact ⟨d.1, d.2, by rw [← Finset.image_image, h'.image_cutTriangle, corners]; congr!⟩
  rwa [hrim, ← hT₁, ← hT₂] at hmain

end IsCutRim

end ShortProofs.TuraevViroExtended

/-
Flags as coordinates of polytopes.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.FlagModel

/-!
# Flag coordinates

The flags form a compact space, so chains of faces are coordinates on the polytope.  A linear map
which carries the corners at one form of a polytope to those at a form of another, forms going to
forms, carries the point of a flag to the point of the renamed flag.

## Main definitions and results

* `NormalSurfaces.IsCornerModel.flagHomeomorph`: the space of flags is the polytope.
* `NormalSurfaces.mapFlag`, `NormalSurfaces.flagPoint_map`: naturality.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function

namespace NormalSurfaces

variable {I I' J J' V V' : Type*} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  [Fintype J] [Fintype J'] [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
  {T : J → Finset I} {T' : J' → Finset I'} {v : J → V} {v' : J' → V'}

omit [DecidableEq I] [Fintype J] in
/-- The flags form a compact set. -/
theorem isCompact_flags (T : J → Finset I) : IsCompact (flags T) := by
  have hbox : flags T ⊆ univ.pi fun _ => Icc (0 : ℝ) 1 := fun l hl S _ =>
    ⟨hl.1 S, hl.2.1 ▸ Finset.single_le_sum (fun S _ => hl.1 S) (Finset.mem_univ S)⟩
  refine (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset ?_ hbox
  have e : flags T = (⋂ S, {l : Finset I → ℝ | 0 ≤ l S}) ∩ {l | ∑ S, l S = 1} ∩
      (⋂ (S) (_ : ¬∃ j, S ⊆ T j), {l | l S = 0}) ∩
      ⋂ (S) (S') (_ : ¬(S ⊆ S' ∨ S' ⊆ S)), {l | l S * l S' = 0} := by
    ext l
    simp only [flags, mem_ofPred_eq, mem_inter_iff, mem_iInter, mul_eq_zero, ne_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨⟨h1, h2⟩, fun S hS => by_contra fun h => hS (h3 S h)⟩, fun S S' h =>
        or_iff_not_and_not.2 fun hh => h (h4 S S' hh.1 hh.2)⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨h1, h2, fun S hS => by_contra fun h => hS (h3 S h), fun S S' hS hS' =>
        by_contra fun h => (h4 S S' h).elim hS hS'⟩
  rw [e]
  refine (((isClosed_iInter fun S => isClosed_le continuous_const (continuous_apply S)).inter
    (isClosed_eq (continuous_finsetSum _ fun S _ => continuous_apply S) continuous_const)).inter
    (isClosed_iInter fun S => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply S) continuous_const)).inter
    (isClosed_iInter fun S => isClosed_iInter fun S' => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply S).mul (continuous_apply S')) continuous_const)

section Homeomorph

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] {H : I → V → ℝ}
  {W : Set V}

/-- The point depends continuously on the weights. -/
theorem continuous_flagPoint : Continuous (flagPoint T v) :=
  continuous_finsetSum _ fun S _ => (continuous_apply S).smul continuous_const

/-- **The polytope is the space of its flags.** -/
noncomputable def IsCornerModel.flagHomeomorph [T2Space V] (h : IsCornerModel T H W v) :
    flags T ≃ₜ {y | y ∈ W ∧ ∀ i, 0 ≤ H i y} :=
  haveI : CompactSpace (flags T) := isCompact_iff_compactSpace.1 (isCompact_flags T)
  ((continuous_flagPoint.comp continuous_subtype_val).subtype_mk
    fun l => h.bijOn_flagPoint.mapsTo l.2).homeoOfEquivCompactToT2
    (f := Set.BijOn.equiv (flagPoint T v) h.bijOn_flagPoint)

/-- The homeomorphism is the point of the flag. -/
theorem IsCornerModel.coe_flagHomeomorph [T2Space V] (h : IsCornerModel T H W v) (l : flags T) :
    (h.flagHomeomorph l : V) = flagPoint T v l := rfl

end Homeomorph

/-- A flag with the forms renamed. -/
def mapFlag (σ : I → I') (l : Finset I → ℝ) : Finset I' → ℝ :=
  fun S' => ∑ S with S.image σ = S', l S

omit [DecidableEq I] [Fintype I'] in
/-- A renamed face comes from a face. -/
theorem exists_of_mapFlag_ne_zero {σ : I → I'} {l : Finset I → ℝ} {S' : Finset I'}
    (h : mapFlag σ l S' ≠ 0) : ∃ S, l S ≠ 0 ∧ S.image σ = S' := by
  obtain ⟨S, hS, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨S, hne, (Finset.mem_filter.1 hS).2⟩

omit [DecidableEq I] [Fintype J] [Fintype J'] in
/-- Renaming keeps flags, if the faces at a form go to faces. -/
theorem mapFlag_mem_flags {σ : I → I'} {i₀ : I} {l : Finset I → ℝ} (hl : l ∈ flags T)
    (h₀ : ∀ S, l S ≠ 0 → i₀ ∈ S) (e : {j // i₀ ∈ T j} → J')
    (he : ∀ j, (T j.1).image σ ⊆ T' (e j)) : mapFlag σ l ∈ flags T' := by
  refine ⟨fun S' => Finset.sum_nonneg fun S _ => hl.1 S, ?_, fun S' hS' => ?_,
    fun S₁' S₂' h₁ h₂ => ?_⟩
  · exact (Finset.sum_fiberwise _ _ _).trans hl.2.1
  · obtain ⟨S, hS, rfl⟩ := exists_of_mapFlag_ne_zero hS'
    obtain ⟨j, hj⟩ := hl.2.2.1 S hS
    exact ⟨e ⟨j, hj (h₀ S hS)⟩, (Finset.image_subset_image hj).trans (he ⟨j, hj (h₀ S hS)⟩)⟩
  · obtain ⟨S₁, hS₁, rfl⟩ := exists_of_mapFlag_ne_zero h₁
    obtain ⟨S₂, hS₂, rfl⟩ := exists_of_mapFlag_ne_zero h₂
    exact (hl.2.2.2 S₁ S₂ hS₁ hS₂).imp Finset.image_subset_image Finset.image_subset_image

/-- **Naturality.**  If a linear map carries the corners at the form `i₀` one by one to those at
`σ i₀`, and the renaming `σ` carries their forms along, it carries points of flags at `i₀` to the
points of the renamed flags. -/
theorem flagPoint_map (φ : V →ₗ[ℝ] V') (σ : I → I') {i₀ : I}
    (e : {j // i₀ ∈ T j} ≃ {j' // σ i₀ ∈ T' j'})
    (he : ∀ j, T' (e j) = (T j.1).image σ) (hv : ∀ j, v' (e j) = φ (v j.1))
    (hσ : ∀ j j' : {j // i₀ ∈ T j}, ∀ i ∈ T j.1, ∀ i' ∈ T j'.1, σ i = σ i' → i = i')
    {l : Finset I → ℝ} (hl : l ∈ flags T) (h₀ : ∀ S, l S ≠ 0 → i₀ ∈ S) :
    flagPoint T' v' (mapFlag σ l) = φ (flagPoint T v l) := by
  classical
  have hsub : ∀ S, i₀ ∈ S → (∃ j, S ⊆ T j) → ∀ j : {j // i₀ ∈ T j},
      S.image σ ⊆ T' (e j) ↔ S ⊆ T j.1 := by
    intro S hS hjS j
    obtain ⟨j₁, hj₁⟩ := hjS
    rw [he]
    refine ⟨fun hsub i hi => ?_, fun hsub => Finset.image_subset_image hsub⟩
    obtain ⟨i', hi', heq⟩ := Finset.mem_image.1 (hsub (Finset.mem_image_of_mem σ hi))
    rwa [hσ ⟨j₁, hj₁ hS⟩ j i (hj₁ hi) i' hi' heq.symm]
  have hcentre : ∀ S, i₀ ∈ S → (∃ j, S ⊆ T j) →
      faceCentre T' v' (S.image σ) = φ (faceCentre T v S) := by
    intro S hS hjS
    have hmem : ∀ j : J, j ∈ faceCorners T S → i₀ ∈ T j := fun j hj => by
      simp only [faceCorners, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hj hS
    have hmem' : ∀ j' : J', j' ∈ faceCorners T' (S.image σ) → σ i₀ ∈ T' j' := fun j' hj' => by
      simp only [faceCorners, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
      exact hj' (Finset.mem_image_of_mem σ hS)
    have hcard : (faceCorners T' (S.image σ)).card = (faceCorners T S).card := by
      symm
      refine Finset.card_bij (fun j hj => (e ⟨j, hmem j hj⟩ : J')) (fun j hj => ?_)
        (fun j hj j₂ hj₂ h => congrArg Subtype.val (e.injective (Subtype.ext h)))
        fun j' hj' => ⟨(e.symm ⟨j', hmem' j' hj'⟩).1, ?_, ?_⟩
      · have := (hsub S hS hjS ⟨j, hmem j hj⟩).2 (by simpa [faceCorners] using hj)
        simpa [faceCorners] using this
      · have := (hsub S hS hjS (e.symm ⟨j', hmem' j' hj'⟩)).1 (by
          simpa [faceCorners] using hj')
        simpa [faceCorners] using this
      · simp
    rw [faceCentre, faceCentre, _root_.map_sum, hcard]
    symm
    refine Finset.sum_bij (fun j hj => (e ⟨j, hmem j hj⟩ : J')) (fun j hj => ?_)
      (fun j hj j₂ hj₂ h => congrArg Subtype.val (e.injective (Subtype.ext h)))
      (fun j' hj' => ⟨(e.symm ⟨j', hmem' j' hj'⟩).1, ?_, by simp⟩) fun j hj => ?_
    · have := (hsub S hS hjS ⟨j, hmem j hj⟩).2 (by simpa [faceCorners] using hj)
      simpa [faceCorners] using this
    · have := (hsub S hS hjS (e.symm ⟨j', hmem' j' hj'⟩)).1 (by
        simpa [faceCorners] using hj')
      simpa [faceCorners] using this
    · rw [map_smul, hv]
  rw [flagPoint, flagPoint, _root_.map_sum]
  simp only [mapFlag, Finset.sum_smul, map_smul]
  rw [← Finset.sum_fiberwise Finset.univ (fun S : Finset I => S.image σ)
    fun S => l S • φ (faceCentre T v S)]
  refine Finset.sum_congr rfl fun S' _ => Finset.sum_congr rfl fun S hS => ?_
  by_cases hz : l S = 0
  · simp [hz]
  · rw [← (Finset.mem_filter.1 hS).2, hcentre S (h₀ S hz) (hl.2.2.1 S hz)]

end NormalSurfaces

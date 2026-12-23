/-
The level in a slab does not depend on the order of the corners.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.SlabLevel

/-!
# The level in a slab under a change of corners

A point of a face of a slab has its level made from the corners of that face alone.  So two slabs
whose heights agree on the corners of a face, in some order, give its points the same level.

## Main results

* `LowDimensionalTopology.Tower.LevelSlab.slabMap_perm`: the level and height of a moved point.
-/

open Set Function NormalSurfaces NormalSurfaces.Retriangulate

noncomputable section

namespace LowDimensionalTopology.Tower.LevelSlab

/-- The sides moved with the corners. -/
def sidePerm (f : Equiv.Perm (Fin 4)) : Fin 4 ⊕ Bool ≃ Fin 4 ⊕ Bool :=
  f.sumCongr (Equiv.refl Bool)

/-- The sides of a moved face. -/
theorem mem_map_sidePerm (f : Equiv.Perm (Fin 4)) (S : Finset (Fin 4 ⊕ Bool)) :
    (∀ a, .inl (f a) ∈ S.map (sidePerm f).toEmbedding ↔ .inl a ∈ S) ∧
      ∀ b, .inr b ∈ S.map (sidePerm f).toEmbedding ↔ .inr b ∈ S := by
  refine ⟨fun a => ?_, fun b => ?_⟩ <;> simp [Finset.mem_map_equiv, sidePerm]

variable {h h' : Fin 4 → ℝ} (hh : ∀ a, 1 / 4 < |h a|) (hh' : ∀ a, 1 / 4 < |h' a|)
  {f : Equiv.Perm (Fin 4)} {M : Set (Fin 4)} (hf : ∀ a ∉ M, h' (f a) = h a)

include hh hf in
/-- A corner off the missing vertices is moved to a corner. -/
theorem exists_movedCorner {j : CutCorner (cuts h)}
    (hj : ∀ a ∈ M, .inl a ∈ cutSides (cuts h) j) :
    ∃ j' : CutCorner (cuts h'),
      cutSides (cuts h') j' = (cutSides (cuts h) j).map (sidePerm f).toEmbedding ∧
        cutPoint (cuts h') j' = cutPoint (cuts h) j ∘ f.symm := by
  obtain ⟨q, rfl, hab⟩ := corner_cases hh j
  obtain ⟨⟨i, a, b⟩, ha, hb, hk⟩ := q
  have hout : a ∉ M ∧ b ∉ M :=
    ⟨fun h => by simpa [cutSides] using hj a h, fun h => by simpa [cutSides] using hj b h⟩
  have ea : cuts h' i (f a) = cuts h i a := by simp [cuts, hf a hout.1]
  have eb : cuts h' i (f b) = cuts h i b := by simp [cuts, hf b hout.2]
  refine ⟨.inr ⟨(i, f a, f b), ea ▸ ha, eb ▸ hb, edge_corner (ea ▸ ha) (eb ▸ hb)⟩, ?_, ?_⟩
  · ext (c | c)
    · obtain ⟨c, rfl⟩ := f.surjective c
      rw [(mem_map_sidePerm f _).1 c]
      simp [cutSides]
    · rw [(mem_map_sidePerm f _).2 c]
      simp [cutSides]
  · funext c
    simp [cutPoint, edgeZero, Pi.single_apply, ea, eb, Equiv.symm_apply_eq]

/-- Corners with the same sides are equal. -/
theorem corner_injective {h : Fin 4 → ℝ} (hh : ∀ a, 1 / 4 < |h a|) :
    Injective (cutSides (cuts h)) := by
  intro j k he
  obtain ⟨⟨⟨i, a, b⟩, ha, hb, hx⟩, rfl, -⟩ := corner_cases hh j
  obtain ⟨⟨⟨i', a', b'⟩, ha', hb', hx'⟩, rfl, -⟩ := corner_cases hh k
  have hi := Finset.ext_iff.1 he (.inr i)
  simp [cutSides] at hi
  subst hi
  have h1 := Finset.ext_iff.1 he (.inl a)
  have h2 := Finset.ext_iff.1 he (.inl b)
  simp [cutSides] at h1 h2
  have ea : a = a' := by
    by_cases e : a = b'
    · subst e; linarith
    · exact h1 e
  have eb : b = b' := by
    by_cases e : b = a'
    · subst e; linarith
    · by_contra hne; exact e (h2 hne)
  subst ea eb
  rfl

include hh hh' hf in
/-- The moved faces have the moved centres. -/
theorem faceCentre_perm {S : Finset (Fin 4 ⊕ Bool)} (hS : ∀ a ∈ M, .inl a ∈ S) :
    faceCentre (cutSides (cuts h')) (cutPoint (cuts h')) (S.map (sidePerm f).toEmbedding) =
      faceCentre (cutSides (cuts h)) (cutPoint (cuts h)) S ∘ f.symm := by
  choose φ hφ hφp using fun (j : CutCorner (cuts h))
    (hj : j ∈ faceCorners (cutSides (cuts h)) S) => exists_movedCorner hh hf
      (j := j) fun a ha => (by simpa [faceCorners] using hj : S ⊆ _) (hS a ha)
  have hmem : ∀ j hj, φ j hj ∈ faceCorners (cutSides (cuts h'))
      (S.map (sidePerm f).toEmbedding) := fun j hj => by
    simpa [faceCorners, hφ j hj] using hj
  have hinj : ∀ j hj k hk, φ j hj = φ k hk → j = k := fun j hj k hk e =>
    corner_injective hh (Finset.map_injective _ ((hφ j hj).symm.trans ((congrArg _ e).trans
      (hφ k hk))))
  have hsurj : ∀ k ∈ faceCorners (cutSides (cuts h')) (S.map (sidePerm f).toEmbedding),
      ∃ j hj, φ j hj = k := by
    intro k hk
    have hk' : S.map (sidePerm f).toEmbedding ⊆ cutSides (cuts h') k := by
      simpa [faceCorners] using hk
    obtain ⟨⟨⟨i, a, b⟩, ha, hb, hx⟩, rfl, hab⟩ := corner_cases hh' k
    have hout : f.symm a ∉ M ∧ f.symm b ∉ M := by
      constructor <;> intro h0 <;>
        simpa [cutSides] using hk' (((mem_map_sidePerm f S).1 _).2 (hS _ h0))
    have ea : cuts h i (f.symm a) = cuts h' i a := by
      simp [cuts, ← hf _ hout.1]
    have eb : cuts h i (f.symm b) = cuts h' i b := by
      simp [cuts, ← hf _ hout.2]
    refine ⟨.inr ⟨(i, f.symm a, f.symm b), ea ▸ ha, eb ▸ hb,
      edge_corner (ea ▸ ha) (eb ▸ hb)⟩, ?_, corner_injective hh' ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rintro (c | c) hc
      · simpa [cutSides, Equiv.eq_symm_apply] using hk' (((mem_map_sidePerm f S).1 c).2 hc)
      · simpa [cutSides] using hk' (((mem_map_sidePerm f S).2 c).2 hc)
    · refine (hφ _ _).trans ?_
      ext (c | c)
      · obtain ⟨c, rfl⟩ := f.surjective c
        rw [(mem_map_sidePerm f _).1 c]
        simp [cutSides, Equiv.eq_symm_apply]
      · rw [(mem_map_sidePerm f _).2 c]
        simp [cutSides]
  funext c
  simp only [faceCentre, comp_apply, Finset.sum_apply]
  rw [← Finset.card_bij φ hmem hinj hsurj]
  exact (Finset.sum_bij φ hmem hinj hsurj fun j hj => by simp [hφp j hj]).symm

include hh hh' hf in
/-- **The level and height of a moved point.** -/
theorem slabMap_perm {y : Fin 4 → ℝ} (hy : y ∈ slab h) (hM : ∀ a ∈ M, y a = 0) :
    y ∘ f.symm ∈ slab h' ∧
      slabMap h' (y ∘ f.symm) = ((slabMap h y).1 ∘ f.symm, (slabMap h y).2) := by
  obtain ⟨l, hl, hly, e⟩ := exists_flag_slab hh hy
  have hcm := isCornerModel hh
  have hzero : ∀ S, l S ≠ 0 → ∀ a ∈ M, .inl a ∈ S := fun S hS a ha =>
    (hcm.form_flagPoint_eq_zero hl (i := .inl a)).1
      (show flagPoint (cutSides (cuts h)) (cutPoint (cuts h)) l a = 0 by rw [hly]; exact hM a ha)
      S hS
  let l' : Finset (Fin 4 ⊕ Bool) → ℝ := fun U => l (U.map (sidePerm f).symm.toEmbedding)
  let σ : Finset (Fin 4 ⊕ Bool) ≃ Finset (Fin 4 ⊕ Bool) := (sidePerm f).finsetCongr
  have hσ : ∀ S, l' (σ S) = l S := fun S => by
    simp [l', σ, Finset.map_map]
  have hl' : l' ∈ flags (cutSides (cuts h')) := by
    refine ⟨fun U => hl.1 _, ?_, fun U hU => ?_, fun U V hU hV => ?_⟩
    · rw [← σ.sum_comp]
      simpa only [hσ] using hl.2.1
    · obtain ⟨S, rfl⟩ := σ.surjective U
      rw [hσ] at hU
      obtain ⟨j, hj⟩ := hl.2.2.1 S hU
      obtain ⟨j', hj', -⟩ := exists_movedCorner hh hf fun a ha => hj (hzero S hU a ha)
      exact ⟨j', hj' ▸ Finset.map_subset_map.2 hj⟩
    · obtain ⟨S, rfl⟩ := σ.surjective U
      obtain ⟨T, rfl⟩ := σ.surjective V
      rw [hσ] at hU hV
      exact (hl.2.2.2 S T hU hV).imp Finset.map_subset_map.2 Finset.map_subset_map.2
  have hpt : flagPoint (cutSides (cuts h')) (cutPoint (cuts h')) l' = y ∘ f.symm := by
    rw [← hly, flagPoint, ← σ.sum_comp, flagPoint]
    funext c
    simp only [comp_apply, Finset.sum_apply, hσ]
    refine Finset.sum_congr rfl fun S _ => ?_
    rcases eq_or_ne (l S) 0 with h0 | h0
    · simp [h0]
    · simp [σ, faceCentre_perm hh hh' hf (hzero S h0)]
  have hmem : y ∘ f.symm ∈ slab h' := by
    rw [← hpt, ← setOf_forms]
    exact (isCornerModel hh').bijOn_flagPoint.mapsTo hl'
  refine ⟨hmem, ?_⟩
  obtain ⟨l₂, hl₂, hl₂y, e₂⟩ := exists_flag_slab hh' hmem
  rw [e₂, (isCornerModel hh').injOn_flagPoint hl₂ hl' (hl₂y.trans hpt.symm), e]
  simp only [weightMap, Fintype.linearCombination_apply]
  rw [← σ.sum_comp, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.fst_sum, Prod.snd_sum]
  refine ⟨funext fun c => ?_, Finset.sum_congr rfl fun S _ => ?_⟩
  · simp only [comp_apply, Finset.sum_apply, hσ]
    refine Finset.sum_congr rfl fun S _ => ?_
    rcases eq_or_ne (l S) 0 with h0 | h0
    · simp [h0]
    · have hp : plainPart (σ S) = (plainPart S).map (sidePerm f).toEmbedding := by
        ext (c | c)
        · obtain ⟨c, rfl⟩ := f.surjective c
          simp [σ, mem_plainPart, sidePerm]
        · simp [σ, mem_plainPart, sidePerm]
      simp [hp, faceCentre_perm hh hh' hf (S := plainPart S) fun a ha =>
        mem_plainPart.2 ⟨hzero S h0 a ha, by simp⟩]
  · rw [Prod.smul_snd, Prod.smul_snd, hσ]
    simp [σ, sidePerm, sideHeight]

end LowDimensionalTopology.Tower.LevelSlab

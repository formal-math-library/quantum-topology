import Canon.Lemmas.InfinityCat.LeftStraighten.Lifting
import Canon.Lemmas.SatakeTheory.Existence.Middle.ConstantAlong

/-!
# Lifts of homotopies from their ends

A left fibration that is constant along a homotopy lifts it from its end, relative to a part where
the homotopy is constant.

## Main results

* `SatakeTheory.IsConstantAlong.exists_lift`
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace SatakeTheory

variable {A K M W : SSet.{u}}

/-- **A left fibration that is constant along a homotopy lifts it from its end**, relative to a part
where the homotopy is constant. -/
theorem IsConstantAlong.exists_lift {g : M ⟶ W} (hg : leftFibrations g) {L : K ⊗ Δ[1] ⟶ W}
    (h : IsConstantAlong g L) {w : K ⟶ M} (hw : w ≫ g = ι₁ ≫ L) (i : A ⟶ K) [Mono i]
    (hi : i ▷ Δ[1] ≫ L = fst _ _ ≫ i ≫ w ≫ g) :
    ∃ l : K ⊗ Δ[1] ⟶ M, l ≫ g = L ∧ ι₁ ≫ l = w ∧ i ▷ Δ[1] ≫ l = fst _ _ ≫ i ≫ w := by
  obtain ⟨P, d, J, hJ⟩ := h
  have e₁ : IsPullback (ι₁ ≫ J) d g (ι₁ ≫ L) := (isPullback_lift_const_right d _).paste_horiz hJ
  have hd : leftFibrations d := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) e₁ hg
  let v : K ⟶ P := e₁.lift w (𝟙 K) (by rw [hw, Category.id_comp])
  have hv : v ≫ ι₁ ≫ J = w := e₁.lift_fst _ _ _
  have hvd : v ≫ d = 𝟙 K := e₁.lift_snd _ _ _
  let u : A ⊗ Δ[1] ⟶ P ⊗ Δ[1] := hJ.lift (fst _ _ ≫ i ≫ w) (i ▷ Δ[1]) (by
    simp only [Category.assoc, hi])
  have hu : u ≫ J = fst _ _ ≫ i ≫ w := hJ.lift_fst _ _ _
  have hud : u ≫ d ▷ Δ[1] = i ▷ Δ[1] := hJ.lift_snd _ _ _
  have hu₂ : u ≫ snd _ _ = snd _ _ := by simpa using hud =≫ snd _ _
  have hui : (u ≫ fst _ _) ≫ d = fst _ _ ≫ i := by simpa using hud =≫ fst _ _
  obtain ⟨h, hhd, hhi, hh₁⟩ := hd.exists_homotopy_lift_one_of_const i (𝟙 K) (u ≫ fst _ _) v
    (by rw [hui, Category.comp_id]) hvd (by
      have hι : (ι₁ ≫ u ≫ fst _ _) ≫ ι₁ = ι₁ ≫ u := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, ι₁_fst, Category.comp_id, Category.assoc]
        · rw [Category.assoc _ ι₁, ι₁_snd, SSet.comp_const, Category.assoc, hu₂, ι₁_snd]
      refine e₁.hom_ext ?_ ?_
      · rw [Category.assoc, hv, ← Category.assoc _ ι₁ J, hι, Category.assoc, hu, ι₁_fst_assoc]
      · rw [Category.assoc, hvd, Category.comp_id, Category.assoc, hui, ι₁_fst_assoc])
  refine ⟨lift h (snd _ _) ≫ J, ?_, ?_, ?_⟩
  · have e : lift h (snd _ _) ≫ d ▷ Δ[1] = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [hhd]
    rw [Category.assoc, hJ.w, reassoc_of% e]
  · have e : ι₁ ≫ lift h (snd _ _) = v ≫ ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, hh₁, Category.assoc, ι₁_fst, Category.comp_id]
      · rw [Category.assoc, lift_snd, ι₁_snd, Category.assoc, ι₁_snd, SSet.comp_const]
    rw [reassoc_of% e, hv]
  · have e : i ▷ Δ[1] ≫ lift h (snd _ _) = u := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, hhi]
      · rw [Category.assoc, lift_snd, whiskerRight_snd, hu₂]
    rw [reassoc_of% e, hu]

end SatakeTheory

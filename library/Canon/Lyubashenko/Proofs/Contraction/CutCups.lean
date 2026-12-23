import Canon.Lemmas.Lyubashenko.PowLegs
import Canon.Lyubashenko.Proofs.Contraction.CoendConversion
import Canon.Lyubashenko.Proofs.Contraction.CutMate
import Canon.Lyubashenko.Proofs.Contraction.SlabValue
import Canon.Lyubashenko.Proofs.Contraction.Slide

/-!
# The cuts of a link closed up by little arcs

The little arcs under the cuts are minima that close arcs on themselves.  A word whose value at
the coloured cuts factors through the legs of the tensor power of the coend by a morphism `Φ`
therefore contracts, behind these minima, to `Φ` on the power of the element put in.

## Main results

* `Lyubashenko.Contraction.zv_cutCups`: the contraction of a word behind the little arcs.
-/

open CategoryTheory MonoidalCategory
open TangleB.RibbonCat Autonomous
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe v u

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [BraidedCategory C] [Canon.RibbonCategory C]
  {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {α : 𝟙_ C ⟶ F}

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [Canon.RibbonCategory C] in
/-- Morphisms on the coend beside an object agree when they agree on the legs. -/
theorem dualCoend_whiskerRight_hom_ext (hF : IsDualCoend (𝟭 C) F i) (V : C) {Z : C}
    {a b : F ⊗ V ⟶ Z} (h : ∀ L : C, i L ▷ V ≫ a = i L ▷ V ≫ b) : a = b := by
  refine (hF.existsUnique_whiskerRight_comp V (Vᘁ : C) (fun L => i L ▷ V ≫ b)
    fun A B f => ?_).unique h fun L => rfl
  have hi : (f ▷ (ᘁB : C)) ≫ i B = (A ◁ (ᘁf)) ≫ i A := hF.1 f
  exact (comp_whiskerRight_assoc _ _ _ _).symm.trans
    ((congrArg (fun p => p ▷ V ≫ b) hi).trans (comp_whiskerRight_assoc _ _ _ _))

omit [MonoidalPreadditive C] in
/-- One little arc: the morphism on the legs of one power fewer. -/
theorem zv_cup_cut (hF : IsDualCoend (𝟭 C) F i) {m : ℕ} {w : List Ev}
    (hV : Valid w (cutWord (m + 1))) (hm : mate w 0 = 1)
    {Φ : F ⊗ BraidRep.tensorPow F m ⟶ 𝟙_ C}
    (h : ∀ X : Fin (m + 1) → C, ((cutObjIso (m + 1) X).hom ≫
        (lineIso (cutColours (m + 1) X)).hom) ≫
          zv (toRightCoendLeg i) α w (cutColours (m + 1) X) = legs i (m + 1) X ≫ Φ)
    (X : Fin m → C) :
    ((cutObjIso m X).hom ≫ (lineIso (cutColours m X)).hom) ≫
        zv (toRightCoendLeg i) α (.cup 0 false :: w) (cutColours m X) =
      legs i m X ≫ (λ_ _).inv ≫ α ▷ BraidRep.tensorPow F m ≫ Φ := by
  have hj := isRightDualCoend_toRightCoendLeg hF
  obtain ⟨H, hH⟩ := exists_isLift_zv (α := α) hj (l := []) (r := cutColours m X) (d := false)
    (by simpa [cutWord, cutColours_map_snd] using hV) hm
  rw [show zv (toRightCoendLeg i) α (.cup 0 false :: w) (cutColours m X) = _ from
    zv_cup_close hj w false [] (cutColours m X) hm hH,
    show pullW [pointS [] (cutColours m X) α] H ([] ++ cutColours m X) = _ from
      pullW_singleton_src (pointS [] (cutColours m X) α) H, eval_pointS]
  let r : cutObj m X ≅ lineObj (cutColours m X) := cutObjIso m X ≪≫ lineIso (cutColours m X)
  let H' : F ⊗ lineObj (cutColours m X) ⟶ 𝟙_ C := H ((F, true) :: cutColours m X)
  change r.hom ≫ ((λ_ _).inv ≫ α ▷ _) ≫ H' = _
  rw [Category.assoc, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  congr 2
  refine dualCoend_whiskerRight_hom_ext hF _ fun L => ?_
  let e := rightDualIso (X := (ᘁL : C)) (Y₁ := L) inferInstance
    (RightRigidCategory.rightDual (ᘁL : C)).exact
  have key : ∀ {P R : C} (u : P ⟶ R) (t : ((ᘁL : C)ᘁ : C) ⊗ ((ᘁL : C) ⊗ R) ⟶ 𝟙_ C)
      (k : F ⊗ R ⟶ 𝟙_ C),
      (α_ _ _ _).inv ≫ toRightCoendLeg i (ᘁL : C) ▷ R ≫ k = t →
      i L ▷ P ≫ F ◁ u ≫ k = (e.hom ▷ (ᘁL : C) ⊗ₘ u) ≫ (α_ _ _ _).hom ≫ t := by
    intro P R u t k ht
    rw [← ht, Iso.hom_inv_id_assoc, ← whisker_exchange_assoc, tensorHom_def', Category.assoc,
      ← comp_whiskerRight_assoc, cutLeg_eq hF.1 L]
  have hL := hH (ᘁL : C)
  rw [show pullW [legS (toRightCoendLeg i) [] (cutColours m X) false (ᘁL : C)] H
      ([] ++ (pairLine false (ᘁL : C) (ᘁL : C) ++ cutColours m X)) = _ from
      pullW_singleton_src (legS (toRightCoendLeg i) [] (cutColours m X) false (ᘁL : C)) H,
    eval_legS_false] at hL
  refine (key r.hom _ H' ((Category.assoc _ _ _).symm.trans hL)).trans ?_
  have hX := h (Fin.cons L X)
  have e₁ : (cutObjIso (m + 1) (Fin.cons L X : Fin (m + 1) → C)).hom ≫
      (lineIso (cutColours (m + 1) (Fin.cons L X : Fin (m + 1) → C))).hom =
      (e.hom ▷ (ᘁL : C) ⊗ₘ r.hom) ≫ (α_ _ _ _).hom := by
    change ((e.hom ▷ (ᘁL : C) ⊗ₘ (cutObjIso m X).hom) ≫ (α_ _ _ _).hom) ≫
      (𝟙 ((ᘁL : C)ᘁ : C) ⊗ₘ (𝟙 (ᘁL : C) ⊗ₘ (lineIso (cutColours m X)).hom)) = _
    rw [Category.assoc, ← associator_naturality, id_tensorHom_id,
      tensorHom_comp_tensorHom_assoc, Category.comp_id]
    rfl
  rw [e₁] at hX
  refine ((Category.assoc _ _ _).symm.trans hX).trans ?_
  change (Functor.OplaxMonoidal.δ (𝟭 C) _ _ ≫ (i L ⊗ₘ legs i m X)) ≫ Φ = _
  rw [show Functor.OplaxMonoidal.δ (𝟭 C) (L ⊗ (ᘁL : C)) (cutObj m X) = 𝟙 _ from rfl]
  exact (congrArg (· ≫ Φ) ((Category.id_comp _).trans (tensorHom_def _ _))).trans
    (Category.assoc _ _ _)

omit [MonoidalPreadditive C] in
/-- **The little arcs put the element in once for every cut.** -/
theorem zv_cutCups (hF : IsDualCoend (𝟭 C) F i) : ∀ (m : ℕ) {w : List Ev},
    Valid w (cutWord m) → (∀ a < m, mate w (2 * a) = 2 * a + 1) →
    ∀ {Φ : BraidRep.tensorPow F m ⟶ 𝟙_ C}, (∀ X : Fin m → C, ((cutObjIso m X).hom ≫
        (lineIso (cutColours m X)).hom) ≫ zv (toRightCoendLeg i) α w (cutColours m X) =
      legs i m X ≫ Φ) →
    zv (toRightCoendLeg i) α (List.replicate m (.cup 0 false) ++ w) [] = powPoint α m ≫ Φ
  | 0, w, _, _, Φ, h => by
    have h₀ := h Fin.elim0
    change (𝟙 _ ≫ 𝟙 _) ≫ zv _ α w [] = 𝟙 _ ≫ Φ at h₀
    exact ((Category.id_comp _).symm.trans
      ((congrArg (· ≫ _) (Category.id_comp (𝟙 (𝟙_ C))).symm).trans h₀))
  | m + 1, w, hV, hm, Φ, h => by
    have hV' : Valid (.cup 0 false :: w) (cutWord m) := ⟨Nat.zero_le _, by
      simpa [insert2, cutWord] using hV⟩
    rw [List.replicate_succ', List.append_assoc, List.singleton_append,
      zv_cutCups hF m hV' (mate_cup_cut hm) (zv_cup_cut hF hV (hm 0 (by omega)) h)]
    have e : ∀ {P : C} (p : 𝟙_ C ⟶ P) (k : F ⊗ P ⟶ 𝟙_ C),
        p ≫ (λ_ _).inv ≫ α ▷ _ ≫ k = ((λ_ _).inv ≫ (α ⊗ₘ p)) ≫ k := fun p k => by
      rw [tensorHom_def', leftUnitor_inv_naturality_assoc]; simp
    exact e _ Φ

end Lyubashenko.Contraction

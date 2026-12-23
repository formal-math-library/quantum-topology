import Canon.Lyubashenko.Proofs.Contraction.CoendConversion
import Canon.Lyubashenko.Proofs.Contraction.KinkCircle
import Canon.Lyubashenko.Proofs.Contraction.SiteSlide
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CircleEvaluation

/-!
# The contraction of the circles with one kink

The arc of a circle with one kink closes on itself, so its contraction is the element put in
followed by the form on the coend that restricts on every leg to the evaluation after the twist
or its inverse.

## Main results

* `Lyubashenko.Contraction.kinkVal_eq`: the value through the form on the coend.
* `Lyubashenko.Contraction.toRightCoendLeg_comp_twistForm`: the forms of the kinks on the coend.
* `Lyubashenko.Contraction.kinkVal_toRightCoendLeg`: for the twist automorphisms of the coend and
  its counit.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C]

/-- The twist for a positive kink, its inverse for a negative one. -/
abbrev kinkMap (o : Bool) (X : C) : X ⟶ X := bif o then (twist X).hom else (twist X).inv

theorem evalPath_kinkWord (o : Bool) (X : C) :
    evalPath id boxMap (curlWord (Coupon := Box C) (X, true) o) (isPath_curlWord (X, true) o) =
      kinkMap o X ▷ 𝟙_ C := by
  cases o
  · exact eval_kinkDiagram_false (id : C → C) X
  · exact eval_kinkDiagram_true (id : C → C) X

/-- A pair with a kink on its upward strand and a maximum above it. -/
theorem evalPath_kink_cap (o : Bool) (X : C)
    (h : IsPath [(X, true), (X, false)]
      ((curlWord (Coupon := Box C) (X, true) o).map (Slice.whisker · [] [(X, false)]))
      [(X, true), (X, false)])
    (hc : IsPath [(X, true), (X, false)] [(⟨[], .cap (X, true), []⟩ : Sl C)] []) :
    evalPath id boxMap _ h ≫ evalPath id boxMap _ hc =
      X ◁ (ρ_ (Xᘁ : C)).hom ≫ kinkMap o X ▷ (Xᘁ : C) ≫ leftEvaluation X := by
  rw [show evalPath id boxMap _ h = padEnds id [] [(X, false)]
      (s := [(X, true)]) (t := [(X, true)]) (kinkMap o X ▷ 𝟙_ C) from
    (evalPath_whisker id boxMap [] [(X, false)] (isPath_curlWord (X, true) o) h).trans
      (congrArg (padEnds id [] [(X, false)]) (evalPath_kinkWord o X)),
    show evalPath id boxMap _ hc = X ◁ (ρ_ (Xᘁ : C)).hom ≫ leftEvaluation X from
      eval_capDiagram (id : C → C) X]
  have p : padEnds id [] [(X, false)] (s := [(X, true)]) (t := [(X, true)])
      (kinkMap o X ▷ 𝟙_ C) = kinkMap o X ▷ ((Xᘁ : C) ⊗ 𝟙_ C) := by
    simp only [padEnds, List.nil_append, List.cons_append, tensorList_cons, tensorList_nil,
      tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom, Iso.trans_inv,
      Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    dsimp [endObject]
    monoidal
  refine (congrArg (· ≫ _) p).trans ?_
  exact (whisker_exchange_assoc _ _ _).symm

variable [Preadditive C] {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

/-- **The value of a circle with one kink.** -/
theorem kinkVal_eq (hj : IsRightDualCoend F j) (o : Bool) {g : F ⟶ 𝟙_ C}
    (hg : ∀ X : C, j X ≫ g = (Xᘁ : C) ◁ kinkMap o X ≫ ε_ X (Xᘁ : C)) :
    kinkVal j α o = α ≫ g := by
  have hA : Valid [Ev.cap 0] [true, false] := by simp [Valid, erase2]
  have hm : mate (curlEvs o ++ [Ev.cap 0]) 0 = 1 :=
    (mate_eq_of_valid_pair (valid_curlEvs o hA)).1
  change zv j α (Ev.cup ([] : List (TangleEnd C)).length true :: (curlEvs o ++ [Ev.cap 0]))
    ([] ++ []) = _
  rw [zv_cup_close hj _ true [] [] hm (H := single [(F, true)] ((ρ_ F).hom ≫ g)) ?_]
  · refine (pullW_singleton_src (pointS [] [] α) _).trans ?_
    simp [pointS, Slice.tgt, Slice.src, Slice.eval, Generator.eval, Generator.src, Generator.tgt,
      boxMap, padEnds]
    erw [single_self]
    dsimp [endObject, signedObject]
    simp
    monoidal
  intro X
  refine (pullW_singleton_src (legS j [] [] true X) _).trans ?_
  rw [show zv j α (curlEvs o ++ [Ev.cap 0]) ([] ++ (pairLine true X X ++ [])) = _ from
    zv_curlEvs hA o X, pullW_of_isPath (isPath_kink X o),
    zv_cap_read (j := j) (α := α) [] (k := 0) (l := []) (r := []) (a := (X, true))
      (b := (X, false)) (L := [(X, true), (X, false)]) rfl rfl,
    pullW_of_isPath (show IsPath [(X, true), (X, false)]
      [(⟨[], .cap (X, true), []⟩ : Sl C)] [] from ⟨rfl, rfl⟩),
    ← Category.assoc, evalPath_kink_cap]
  have e : (twist X).hom ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ j X ≫ g =
      kinkMap o X ▷ (Xᘁ : C) ≫ leftEvaluation X := by
    rw [hg, ← BraidedCategory.braiding_naturality_left_assoc, ← comp_whiskerRight_assoc,
      leftEvaluation, ← comp_whiskerRight_assoc]
    congr 2
    cases o <;> simp [kinkMap]
  simp [legS, legBox, pairIso, zv, Slice.tgt, Slice.src, Slice.eval, Generator.eval, Generator.src,
    Generator.tgt, boxMap, padEnds]
  erw [single_self, single_self]
  dsimp [endObject, signedObject]
  simp at e ⊢
  rw [e]
  monoidal

end Lyubashenko.Contraction

namespace Lyubashenko.Contraction

universe v' u'

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  [Preadditive C] {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F}

omit [Preadditive C] in
/-- The twist automorphisms of the coend followed by the counit are the forms of the kinks. -/
theorem toRightCoendLeg_comp_twistForm (hθ : IsRibbon θ) {ε : F ⟶ 𝟙_ C}
    (he : ∀ X : C, i X ≫ ε = ε_ (ᘁX : C) X) {θF θF' : F ⟶ F}
    (hF : ∀ X : C, i X ≫ θF = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X)
    (hF' : ∀ X : C, i X ≫ θF' = ((θ.inv.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X) (o : Bool) (X : C) :
    letI := toOtherRibbonCategory θ hθ
    toRightCoendLeg i X ≫ (bif o then θF else θF') ≫ ε =
      (Xᘁ : C) ◁ kinkMap o X ≫ ε_ X (Xᘁ : C) := by
  let _ := toOtherRibbonCategory θ hθ
  have key : ∀ (X : C) (f : (Xᘁ : C) ⟶ (Xᘁ : C)) (f' : X ⟶ X), (f'ᘁ) = f →
      toRightCoendLeg i X ≫ ε = ε_ X (Xᘁ : C) →
      ∀ G : F ⟶ F, i (Xᘁ : C) ≫ G = f ▷ _ ≫ i (Xᘁ : C) →
      toRightCoendLeg i X ≫ G ≫ ε = (Xᘁ : C) ◁ f' ≫ ε_ X (Xᘁ : C) := by
    intro X f f' hf hj G hG
    rw [toRightCoendLeg, Category.assoc, reassoc_of% hG, whisker_exchange_assoc]
    rw [toRightCoendLeg, Category.assoc] at hj
    rw [hj, ← hf, rightAdjointMate_comp_evaluation]
  have hj : ∀ X : C, toRightCoendLeg i X ≫ ε = ε_ X (Xᘁ : C) := fun X => by
    rw [toRightCoendLeg, Category.assoc, he,
      ← whiskerLeft_leftDualOfRightDualIso_hom_comp_evaluation,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  cases o
  · refine key X _ (θ.inv.app X) ?_ (hj X) θF' (hF' _)
    rw [← cancel_epi (θ.hom.app (Xᘁ : C))]
    refine Eq.trans (congrArg (· ≫ _) (hθ.2 X).symm) ?_
    simp [← comp_rightAdjointMate]
  · exact key X _ (θ.hom.app X) (hθ.2 X) (hj X) θF (hF _)

/-- The kinked circles give the element put in followed by the twist automorphisms of the coend
and the counit. -/
theorem kinkVal_toRightCoendLeg (hθ : IsRibbon θ) (hi : IsDualCoend (𝟭 C) F i) {ε : F ⟶ 𝟙_ C}
    (he : ∀ X : C, i X ≫ ε = ε_ (ᘁX : C) X) {θF θF' : F ⟶ F}
    (hF : ∀ X : C, i X ≫ θF = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X)
    (hF' : ∀ X : C, i X ≫ θF' = ((θ.inv.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X)
    (Λ : 𝟙_ C ⟶ F) (o : Bool) :
    letI := toOtherRibbonCategory θ hθ
    kinkVal (toRightCoendLeg i) Λ o = Λ ≫ (bif o then θF else θF') ≫ ε :=
  let _ := toOtherRibbonCategory θ hθ
  kinkVal_eq (isRightDualCoend_toRightCoendLeg hi) o
    (toRightCoendLeg_comp_twistForm hθ he hF hF' o)

end Lyubashenko.Contraction

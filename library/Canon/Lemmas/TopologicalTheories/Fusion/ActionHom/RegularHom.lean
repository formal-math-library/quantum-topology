/-
The tensor product with a 1-morphism as a module transformation of the regular module.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension.FreeMap
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.CancelTransformation
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.RegularBasic

/-!
# Tensoring with a 1-morphism as a module transformation

For `f : x ⟶ x'` the transformation with components `f ⊗ 𝟙 m` is a module transformation
between tensoring with `x` and with `x'` on the left: along the braidings it is the map of free
module 2-functors at `f`, so its equations descend.

* `FarTopology.Fusion.braidMapIso`: the modification with the map of free module 2-functors.
* `FarTopology.Fusion.regularActHom`: the module transformation.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion HigherFusion.ModuleTwoFunctor
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B}
  {β : Braiding MB.toTensorAssociator} (H : Hexagonators β) {x x' : B} (f : x ⟶ x')

/-- The transformation with components `f ⊗ 𝟙 m`, between the underlying pseudofunctors. -/
abbrev regularActTrans :
    (regularAct x H).toPseudofunctor ⟶ (regularAct x' H).toPseudofunctor :=
  actTrans (ModuleTwoCategory.regular MB) f

/-- The map of free module 2-functors followed by a braiding. -/
abbrev freeBraid :
    (ModuleTwoCategory.regular MB).freeFunctor x ⟶ regularAct x' H :=
  (ModuleTwoCategory.regular MB).freeMap f ≫ braidModuleTrans x' H

/-- Along the braidings the tensor product with `f` is the map of free module 2-functors. -/
def braidMapIso : (freeBraid H f).trans ≅
    (braidModuleTrans x H).trans ≫ regularActTrans H f :=
  Pseudofunctor.StrongTrans.isoMk (fun n => β.bNat (𝟙 n) f) fun {n n'} y => by
    have h : SquareComm
        (pasteNat (MB.tensorNat (idNat y) (idNat f).symm) (β.bNat y (𝟙 x')))
        (pasteNat (β.bNat y (𝟙 x)) (MB.tensorNat (idNat f).symm (idNat y)))
        (β.bNat (𝟙 n) f).hom (β.bNat (𝟙 n') f).hom := by
      have h₀ := β.hom.naturality_squareComm
        (Iso.prod (idNat y) (idNat f).symm :
          (y ×ₘ 𝟙 x : (n, x) ⟶ (n', x)) ≫ (𝟙 n' ×ₘ f : (n', x) ⟶ (n', x')) ≅
            (𝟙 n ×ₘ f : (n, x) ⟶ (n, x')) ≫ (y ×ₘ 𝟙 x' : (n, x') ⟶ (n', x')))
      rw [show ((Bicategory.Prod.swap B B).toPseudofunctor.comp MB.tensor).mapSquare
          (Iso.prod (idNat y) (idNat f).symm :
            (y ×ₘ 𝟙 x : (n, x) ⟶ (n', x)) ≫ (𝟙 n' ×ₘ f : (n', x) ⟶ (n', x')) ≅
              (𝟙 n ×ₘ f : (n, x) ⟶ (n, x')) ≫ (y ×ₘ 𝟙 x' : (n, x') ⟶ (n', x'))) =
          MB.tensorNat (idNat f).symm (idNat y) from
        (Pseudofunctor.mapSquare_comp _ _ _).trans (congrArg MB.tensor.mapSquare
          (Iso.ext (Prod.ext ((Category.id_comp _).trans (Category.comp_id _))
            ((Category.id_comp _).trans (Category.comp_id _)))))] at h₀
      exact h₀
    have e₁ : (freeBraid H f).trans.naturality y =
        pasteNat (MB.tensorNat (idNat y) (idNat f).symm) (β.bNat y (𝟙 x')) :=
      naturality_comp_eq_pasteNat ((ModuleTwoCategory.regular MB).freeMap f).trans
        (braidModuleTrans x' H).trans y
    have e₂ : ((braidModuleTrans x H).trans ≫ regularActTrans H f).naturality y =
        pasteNat (β.bNat y (𝟙 x)) (MB.tensorNat (idNat f).symm (idNat y)) :=
      (naturality_comp_eq_pasteNat (braidModuleTrans x H).trans (regularActTrans H f) y).trans
        (congrArg (pasteNat _) (actTrans_naturality (ModuleTwoCategory.regular MB) f y))
    rw [e₁, e₂]
    exact h

/-- The comparisons are compatible. -/
theorem braidMapIso_comparison (c m : B) :
    (transportComparison (freeBraid H f) (braidMapIso H f) c m).hom =
      (pasteNat ((braidModuleTrans x H).comparison c m)
          (Twist.comparisonCell (ModuleTwoCategory.regular MB) β f c m)).hom ≫
        ((ModuleTwoCategory.regular MB).mergeRight c ((braidModuleTrans x H).trans.app m)
          ((regularActTrans H f).app m)).hom ▷
          (regularAct x' H).χApp c m := by
  let R := ModuleTwoCategory.regular MB
  have hK := hexComparison_naturality₃ H (𝟙 c) (𝟙 m) f
  have ha : LegsComm (β.bNat (𝟙 (MB.tensorObj c m)) f)
      (β.bNat (MB.tensorHom (𝟙 c) (𝟙 m)) f)
      (MB.tensor.map₂ (f := 𝟙 (MB.tensorObj c m) ×ₘ f) (g := MB.tensorHom (𝟙 c) (𝟙 m) ×ₘ f)
        ((MB.tensorIdIso c m).inv ×ₘ 𝟙 f))
      (MB.tensor.map₂ (f := f ×ₘ 𝟙 (MB.tensorObj c m)) (g := f ×ₘ MB.tensorHom (𝟙 c) (𝟙 m))
        (𝟙 f ×ₘ (MB.tensorIdIso c m).inv)) :=
    β.hom.naturality_naturality (f := (𝟙 (MB.tensorObj c m) ×ₘ f :
        (MB.tensorObj c m, x) ⟶ (MB.tensorObj c m, x'))) (g := MB.tensorHom (𝟙 c) (𝟙 m) ×ₘ f)
      ((MB.tensorIdIso c m).inv ×ₘ 𝟙 f)
  have hb : (MB.tensorNat (idNat (𝟙 c)) (β.bNat (𝟙 m) f)).hom ≫
        (R.mergeRight c (β.bApp m x) (MB.tensorHom f (𝟙 m))).hom =
      (R.mergeRight c (MB.tensorHom (𝟙 m) f) (β.bApp m x')).hom ≫
        (R.actHomIso (Iso.refl (𝟙 c)) (β.bNat (𝟙 m) f)).hom := by
    rw [idNat_id_eq_refl]
    change (R.actNat (Iso.refl (𝟙 c ≫ 𝟙 c)) (β.bNat (𝟙 m) f)).hom ≫ _ = _
    simp only [ActionData.actNat, ActionData.mergeRight, ActionData.actComp, ActionData.actHomIso,
      Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, Category.assoc,
      Iso.hom_inv_id_assoc, ← PrelaxFunctor.map₂_comp]
    congr 2
    exact Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  have h := core_braidComparison (MB.assocInvNat (𝟙 c) (𝟙 m) f)
    (β.bNat (MB.tensorHom (𝟙 c) (𝟙 m)) f) (β.bNat (𝟙 (MB.tensorObj c m)) f)
    (MB.tensorNat (idNat (𝟙 c)) (β.bNat (𝟙 m) f))
    (Twist.twistNat R β (𝟙 c) f (𝟙 m)) (hexComparison x H c m) (hexComparison x' H c m)
    (R.freeMapLeg f c m) (R.actHomIso (Iso.refl f) (R.actIdIso c m).symm)
    (R.mergeRight c (β.bApp m x) (MB.tensorHom f (𝟙 m)))
    (R.mergeRight c (MB.tensorHom (𝟙 m) f) (β.bApp m x'))
    (R.actHomIso (Iso.refl (𝟙 c)) (β.bNat (𝟙 m) f)) hK ha hb
  simp only [transportComparison, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
    whiskerRightIso_hom]
  rw [show ((freeBraid H f).comparison c m).hom = _ from
    Transformation.compComparison_hom (R.freeMap f) (braidModuleTrans x' H) c m]
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans h

/-- **Tensoring with `f` on the left as a module transformation.** -/
def regularActHom : regularAct x H ⟶ regularAct x' H :=
  cancelTransformation (braidModuleTrans x H) (fun m => isEquivalence_bApp β m x)
    (regularActTrans H f)
    (fun c m => Twist.comparisonCell (ModuleTwoCategory.regular MB) β f c m)
    (fun g y => Twist.comparisonCell_naturality (ModuleTwoCategory.regular MB) β f g y)
    (freeBraid H f) (braidMapIso H f) (braidMapIso_comparison H f)

end FarTopology.Fusion

end

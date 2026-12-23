/-
The Breen equation between the comparisons of alpha induction.
-/
import Canon.Lemmas.Bicategory.OverUnder
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.PassBase

/-!
# The cancelled commutation is compatible with the comparisons

Both pastings at `(c, b, x)` of the cancelled commutation of `b` and `x` with the comparisons of
alpha induction lie over the two sides of the Breen polytope, so they agree.

* `FarTopology.Fusion.breenBase_eq`: the Breen equation in the form in which the cells use it.
* `FarTopology.Fusion.braidCancel_moduleLaw`: the law.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)
  {β : Braiding MC.toTensorAssociator} (H : Hexagonators β)

/-- The Breen equation between the two pastings. -/
theorem breenBase_eq (hB : H.BreenPolytope) (c b x : C) :
    (((MC.assocInvApp c b x ≫ MC.tensorHom (β.bApp c b) (𝟙 x)) ≫ MC.assocApp b c x) ≫
          MC.tensorHom (𝟙 b) (β.bApp c x)) ◁
        ((α_ (MC.assocInvApp b x c ≫ MC.tensorHom (β.bApp b x) (𝟙 c)) (MC.assocApp x b c)
            (MC.assocInvApp x b c)).hom ≫
          (MC.assocInvApp b x c ≫ MC.tensorHom (β.bApp b x) (𝟙 c)) ◁
            (MC.assocUnitIso x b c).inv ≫ (ρ_ _).hom) ≫
      (α_ _ _ _).inv ≫ pairBase H c b x ▷ MC.tensorHom (β.bApp b x) (𝟙 c) ≫
      (α_ _ _ _).hom ≫ 𝟙 (MC.tensorObj c (MC.tensorObj b x)) ◁ (β.bNat (𝟙 c) (β.bApp b x)).inv =
    (α_ _ _ _).inv ≫ passBase H c b x ▷ MC.assocInvApp x b c ≫ (α_ _ _ _).hom ≫
      MC.tensorHom (𝟙 c) (β.bApp b x) ◁ pairBase H c x b ≫ (α_ _ _ _).inv ≫
      ((ρ_ (MC.tensorHom (𝟙 c) (β.bApp b x))).hom ≫
          (λ_ (MC.tensorHom (𝟙 c) (β.bApp b x))).inv) ▷ β.bApp c (MC.tensorObj x b) ≫
      (α_ _ _ _).hom := by
  let W := MC.assocInvApp c b x ≫ MC.tensorHom (β.bApp c b) (𝟙 x) ≫ MC.assocApp b c x ≫
    MC.tensorHom (𝟙 b) (β.bApp c x) ≫ MC.assocInvApp b x c ≫ MC.tensorHom (β.bApp b x) (𝟙 c)
  let g := MC.tensorHom (𝟙 c) (β.bApp b x)
  have tri : (MC.assocCounitIso x b c).hom ▷ MC.assocInvApp x b c =
      𝟙 _ ⊗≫ MC.assocInvApp x b c ◁ (MC.assocUnitIso x b c).inv ⊗≫ 𝟙 _ := by
    have h : (MC.assocCounitIso x b c).inv ▷ MC.assocInvApp x b c ⊗≫
        MC.assocInvApp x b c ◁ (MC.assocUnitIso x b c).inv =
          𝟙 (𝟙 _ ≫ MC.assocInvApp x b c) ⊗≫ 𝟙 (MC.assocInvApp x b c ≫ 𝟙 _) := by
      refine Eq.trans ?_ ((MC.assocInvAdjunction x b c).left_triangle.trans ?_)
      · rfl
      · bicategory
    calc
      _ = 𝟙 _ ⊗≫ (MC.assocCounitIso x b c).hom ▷ MC.assocInvApp x b c ⊗≫
            ((MC.assocCounitIso x b c).inv ▷ MC.assocInvApp x b c ⊗≫
              MC.assocInvApp x b c ◁ (MC.assocUnitIso x b c).inv) ⊗≫ 𝟙 _ := by
        rw [h]; bicategory
      _ = 𝟙 _ ⊗≫ ((MC.assocCounitIso x b c).hom ≫ (MC.assocCounitIso x b c).inv) ▷
            MC.assocInvApp x b c ⊗≫
            MC.assocInvApp x b c ◁ (MC.assocUnitIso x b c).inv ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  have hpass : passBase H c b x ▷ MC.assocInvApp x b c =
      𝟙 _ ⊗≫ W ◁ (MC.assocUnitIso x b c).inv ⊗≫ H.breenB c b x ⊗≫ 𝟙 _ := by
    let V : W ⟶ MC.assocInvApp c b x ≫ β.bApp (MC.tensorObj c b) x ≫
        MC.tensorHom (𝟙 x) (β.bApp c b) ≫ MC.assocInvApp x b c :=
      𝟙 _ ⊗≫ (MC.assocInvApp c b x ≫ MC.tensorHom (β.bApp c b) (𝟙 x) ≫ MC.assocApp b c x) ◁
          (H.hexS b c x).inv ⊗≫
        (MC.assocInvApp c b x ≫ MC.tensorHom (β.bApp c b) (𝟙 x)) ◁
          (MC.assocUnitIso b c x).inv ▷
            (β.bApp (MC.tensorObj b c) x ≫ MC.assocInvApp x b c) ⊗≫
        MC.assocInvApp c b x ◁ (β.bNat (β.bApp c b) (𝟙 x)).hom ▷
          MC.assocInvApp x b c ⊗≫ 𝟙 _
    calc
      _ = 𝟙 _ ⊗≫ V ▷ (MC.assocApp x b c ≫ MC.assocInvApp x b c) ⊗≫
            (MC.assocInvApp c b x ≫ β.bApp (MC.tensorObj c b) x ≫
              MC.tensorHom (𝟙 x) (β.bApp c b)) ◁
              ((MC.assocCounitIso x b c).hom ▷ MC.assocInvApp x b c) ⊗≫
            (MC.assocInvApp c b x ≫ β.bApp (MC.tensorObj c b) x) ◁
              (MC.assocCounitIso x c b).inv ▷
              (MC.tensorHom (𝟙 x) (β.bApp c b) ≫ MC.assocInvApp x b c) ⊗≫
            (H.hexS c b x).hom ▷
              (MC.assocApp x c b ≫ MC.tensorHom (𝟙 x) (β.bApp c b) ≫
                MC.assocInvApp x b c) ⊗≫ 𝟙 _ := by
        simp only [passBase, V]; bicategory
      _ = 𝟙 _ ⊗≫ (V ▷ (MC.assocApp x b c ≫ MC.assocInvApp x b c) ≫
            (MC.assocInvApp c b x ≫ β.bApp (MC.tensorObj c b) x ≫
              MC.tensorHom (𝟙 x) (β.bApp c b) ≫ MC.assocInvApp x b c) ◁
              (MC.assocUnitIso x b c).inv) ⊗≫
            (MC.assocInvApp c b x ≫ β.bApp (MC.tensorObj c b) x) ◁
              (MC.assocCounitIso x c b).inv ▷
              (MC.tensorHom (𝟙 x) (β.bApp c b) ≫ MC.assocInvApp x b c) ⊗≫
            (H.hexS c b x).hom ▷
              (MC.assocApp x c b ≫ MC.tensorHom (𝟙 x) (β.bApp c b) ≫
                MC.assocInvApp x b c) ⊗≫ 𝟙 _ := by
        rw [tri]; bicategory
      _ = _ := by
        rw [← whisker_exchange]
        simp only [Hexagonators.breenB, V, W]
        bicategory
  symm
  calc
    _ = 𝟙 _ ⊗≫ passBase H c b x ▷ MC.assocInvApp x b c ⊗≫
          g ◁ (H.hexR₁ c x b).inv ⊗≫ 𝟙 _ := by
      simp only [pairBase, g]; bicategory
    _ = 𝟙 _ ⊗≫ W ◁ (MC.assocUnitIso x b c).inv ⊗≫ H.breenA c b x ⊗≫
          g ◁ (H.hexR₁ c x b).inv ⊗≫ 𝟙 _ := by
      rw [hpass, ← hB c b x]; bicategory
    _ = 𝟙 _ ⊗≫ W ◁ (MC.assocUnitIso x b c).inv ⊗≫
          (H.hexR₁ c b x).inv ▷ MC.tensorHom (β.bApp b x) (𝟙 c) ⊗≫
          (β.bNat (𝟙 c) (β.bApp b x)).inv ⊗≫
          g ◁ ((H.hexR₁ c x b).hom ≫ (H.hexR₁ c x b).inv) ⊗≫ 𝟙 _ := by
      simp only [Hexagonators.breenA, g]; bicategory
    _ = _ := by
      rw [Iso.hom_inv_id]
      simp only [pairBase, W, g]
      bicategory

/-- **Commuting and then cancelling is compatible with the comparisons.** -/
theorem braidCancel_moduleLaw (hB : H.BreenPolytope) (c b x : C) (m : M)
    (w : moduleActApp A β x (MC.tensorObj b c) m ≫ A.actHom (𝟙 x) (A.assocApp b c m) ≅
      A.assocApp b c (A.actObj x m) ≫
        A.actHom (𝟙 b) (moduleActApp A β x c m) ≫ moduleActApp A β x b (A.actObj c m))
    (hw : whiskerRightIso w
        (actInvApp A x b (A.actObj c m) ≫ actInvApp A (MC.tensorObj x b) c m) =
      omegaPost A H x b c m)
    (w' : moduleActApp A β x (MC.tensorObj c b) m ≫ A.actHom (𝟙 x) (A.assocApp c b m) ≅
      A.assocApp c b (A.actObj x m) ≫
        A.actHom (𝟙 c) (moduleActApp A β x b m) ≫ moduleActApp A β x c (A.actObj b m))
    (hw' : whiskerRightIso w'
        (actInvApp A x c (A.actObj b m) ≫ actInvApp A (MC.tensorObj x c) b m) =
      omegaPost A H x c b m) :
    (moduleActApp A β b c (A.actObj x m) ≫ A.actHom (𝟙 b) (moduleActApp A β x c m)) ◁
        (commuteJoin A β b x (A.actObj c m)).hom ≫
      (α_ _ _ _).inv ≫
      (pairComparison A H c b x m).hom ▷ A.actHom (β.bApp b x) (𝟙 (A.actObj c m)) ≫
      (α_ _ _ _).hom ≫
      A.actHom (𝟙 c) (actInvApp A b x m) ◁ (Twist.comparisonCell A β (β.bApp b x) c m).hom =
    (α_ _ _ _).inv ≫
      ((α_ _ _ _).hom ≫ (alphaPassSquare A β x b c m w w').hom ≫ (α_ _ _ _).hom) ▷
        actInvApp A x b (A.actObj c m) ≫
      (α_ _ _ _).hom ≫
      A.actHom (𝟙 c) (moduleActApp A β x b m) ◁ (pairComparison A H c x b m).hom ≫
      (α_ _ _ _).inv ≫
      (actCommuteJoin A β c b x m).hom ▷ moduleActApp A β (MC.tensorObj x b) c m ≫
      (α_ _ _ _).hom := by
  let P := A.freePseudofunctor m
  let T := overTwistFirst A β c b x m
  let Bb := overActBy (A := A) b (overTwist A β c x m)
  let T₂ := overTwistFirst A β b x c m
  let J := overJoin A x b c m
  let J₂ := overJoin A b x c m
  let OA := overActHom A (β.bApp b x) c m
  let N := overNested A c b x m
  let OM := actInvMidNat A c (β.bApp b x) m
  let Tw := overTwist A β c (MC.tensorObj b x) m
  let Tw' := overTwist A β c (MC.tensorObj x b) m
  let Bc := overActBy (A := A) c (overTwist A β b x m)
  let T₃ := overTwistFirst A β c x b m
  let Bx := overActBy (A := A) x (overTwist A β c b m)
  let N₃ := overNested A c x b m
  have hA := ((overCell_commuteJoin_first (β := β) A b x c m).whiskerLeft
      (F := P) (P.compOver T Bb)).comp <|
    (Pseudofunctor.OverCell.associator_inv (F := P) (P.compOver T Bb) J₂ OA).comp <|
    ((overCell_pairComparison_base A H m c b x).whiskerRight (F := P) OA).comp <|
    (Pseudofunctor.OverCell.associator_hom (F := P) N Tw OA).comp
      ((overCell_comparisonCell_base A β (β.bApp b x) c m).whiskerLeft (F := P) N)
  have hC := (Pseudofunctor.OverCell.associator_inv (F := P) (P.compOver T Bb) T₂ J).comp <|
    ((overCell_alphaPass_base A H x b c m w hw w' hw').whiskerRight (F := P) J).comp <|
    (Pseudofunctor.OverCell.associator_hom (F := P) Bc (P.compOver T₃ Bx) J).comp <|
    ((overCell_pairComparison_base A H m c x b).whiskerLeft (F := P) Bc).comp <|
    (Pseudofunctor.OverCell.associator_inv (F := P) Bc N₃ Tw').comp <|
    ((overCell_actCommuteJoin_base (β := β) A b c x m).whiskerRight (F := P) Tw').comp
      (Pseudofunctor.OverCell.associator_hom (F := P) N OM Tw')
  exact Pseudofunctor.OverCell.unique_under (F := P)
    ⟨A.assocApp (MC.tensorObj x b) c m, ⟨(actCounit A (MC.tensorObj x b) c m).symm⟩,
      ⟨(A.assocUnit (MC.tensorObj x b) c m).symm⟩⟩ hA hC (breenBase_eq H hB c b x)

end FarTopology.Fusion

end

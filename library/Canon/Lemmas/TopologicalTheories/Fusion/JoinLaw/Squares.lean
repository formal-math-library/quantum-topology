/-
The comparisons of joining three over the acting bicategory.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.NatOver
import Canon.Lemmas.TopologicalTheories.Fusion.JoinLaw.ActJoin
import Canon.Lemmas.TopologicalTheories.Fusion.JoinLaw.FreeSquares

/-!
# The comparisons of joining three

The two composites of comparisons at the ends of an associativity cell of alpha induction, each
read over the acting bicategory along a free module 2-functor.

* `FarTopology.Fusion.joinSourceSquare`, `FarTopology.Fusion.joinTargetSquare`: the composites.
* `FarTopology.Fusion.baseSource`, `FarTopology.Fusion.baseTarget`: the 2-cells below.
* `FarTopology.Fusion.overCell_joinSource`, `FarTopology.Fusion.overCell_joinTarget`: the laws.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open ModuleTwoCategory (regular)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)
  {β : Braiding MC.toTensorAssociator} (H : Hexagonators β) (c x y z : C) (m : M)

/-- The comparisons on the side that joins the first two, then the third. -/
abbrev joinSourceSquare :=
  sqVPaste
    (pasteNat (pairComparison A H c x y (A.actObj z m)).symm
      (assocInvIdNat A x y (moduleActApp A β z c m)).symm)
    (sqVPaste (pairComparison A H c (MC.tensorObj x y) z m).symm
      (Twist.comparisonCell A β (MC.assocApp x y z) c m).symm)

/-- The comparisons on the side that joins the last two, then the first. -/
abbrev joinTargetSquare :=
  Bicategory.conjSquare
    (sqVPaste
      (pasteNat (moduleActNat A β x (𝟙 c) (actInvApp A y z m))
        ((A.actBy x).mapSquare (pairComparison A H c y z m).symm))
      (pairComparison A H c x (MC.tensorObj y z) m).symm)
    (whiskerLeftIso (moduleActApp A β x c (A.actObj y (A.actObj z m)))
        ((A.actBy x).mapComp (moduleActApp A β y c (A.actObj z m))
          (A.actHom (𝟙 y) (moduleActApp A β z c m))) ≪≫ (α_ _ _ _).symm)
    (Iso.refl _)

/-- The hexagonator solved for the braiding at `(c, x ⊗ y)`, as an isomorphism. -/
def pairBaseIso (c x y : C) :
    ((((MC.assocInvApp c x y ≫ MC.tensorHom (β.bApp c x) (𝟙 y)) ≫ MC.assocApp x c y) ≫
        MC.tensorHom (𝟙 x) (β.bApp c y)) ≫ MC.assocInvApp x y c) ≅
      𝟙 _ ≫ β.bApp c (MC.tensorObj x y) :=
  Iso.refl _ ≪⊗≫ (H.hexR₁ c x y).symm ≪⊗≫ Iso.refl _

/-- It is the hexagonator solved. -/
theorem pairBaseIso_hom (c x y : C) : (pairBaseIso H c x y).hom = pairBase H c x y := by
  simp only [pairBaseIso, pairBase, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, bicategoricalComp]

/-- Passing an object through the free module 2-functor, with its factors regrouped. -/
abbrev passTidy (c x y : C) :
    (MC.assocInvApp c x y ≫ MC.tensorHom (β.bApp c x) (𝟙 y)) ≫ MC.assocApp x c y ≅
      moduleActApp (regular MC) β x c y :=
  α_ _ _ _

/-- The solved hexagonator between passing twice and passing once. -/
def pairPassIso (c x y : C) :
    𝟙 _ ≫ β.bApp c (MC.tensorObj x y) ≅
      (moduleActApp (regular MC) β x c y ≫ MC.tensorHom (𝟙 x) (β.bApp c y)) ≫
        MC.assocInvApp x y c :=
  (pairBaseIso H c x y).symm ≪≫ whiskerRightIso (whiskerRightIso (passTidy c x y) _) _

/-- **The comparison of two successive actions between passings.** -/
theorem overCell_pairPass (c x y : C) :
    (A.freePseudofunctor m).OverCell (overPairTarget A β c x y m)
      ((A.freePseudofunctor m).compOver
        ((A.freePseudofunctor m).compOver (passSquare (A.freeFunctor m) β x c y)
          (actSquare (A.freeFunctor m) (𝟙 x) (overTwist A β c y m)))
        (overJoin A x y c m))
      (pairComparison A H c x y m).inv (pairPassIso H c x y).hom := by
  let P := A.freePseudofunctor m
  have h₁ := Pseudofunctor.OverCell.inv (F := P) (t := pairComparison A H c x y m)
    (s := pairBaseIso H c x y)
    (LegsComm.of_eq (overCell_pairComparison_base A H m c x y) rfl
      (congrArg P.map₂ (pairBaseIso_hom H c x y).symm))
  have h₂ := ((overCell_twistFirst_free A β c x y m).whiskerRight (F := P)
    (overActBy x (overTwist A β c y m))).whiskerRight (F := P) (overJoin A x y c m)
  refine LegsComm.of_eq (overCell_of_eq_squares P (h₁.comp h₂) rfl
    (congrArg (fun k => P.compOver (P.compOver _ k) _) (overActBy_eq_actSquare x _)))
    ?_ (congrArg P.map₂ ?_)
  · erw [id_whiskerRight, id_whiskerRight, Category.comp_id]
  · simp only [pairPassIso, passTidy]
    refine congrArg (fun k => _ ≫ k ▷ _ ▷ _) ?_
    bicategory

/-- The 2-cell below the source. -/
def baseSource :=
  sqVPaste
    (pasteNat (pairComparison (regular MC) H c x y z).symm
      (assocInvIdNat (regular MC) x y (β.bApp c z)).symm)
    (sqVPaste (pairPassIso H c (MC.tensorObj x y) z)
      (β.bNat (𝟙 c) (MC.assocApp x y z)))

/-- **The source lies over its 2-cell.** -/
theorem overCell_joinSource :
    (A.freePseudofunctor m).OverCell
      ((A.freePseudofunctor m).compOver
        ((A.freePseudofunctor m).compOver
          (actSquare (A.freeFunctor m) (𝟙 c) (overJoin A x y z m))
          ((A.freePseudofunctor m).compOver (overNested A c (MC.tensorObj x y) z m)
            (actInvMidNat A c (MC.assocApp x y z) m)))
        (overTwist A β c (MC.tensorObj x (MC.tensorObj y z)) m))
      ((A.freePseudofunctor m).compOver
        ((A.freePseudofunctor m).compOver
          ((A.freePseudofunctor m).compOver
            (passAt (A.freeFunctor m) β x c ((A.freeFunctor m).χApp y z))
            (actSquare (A.freeFunctor m) (𝟙 x) (passSquare (A.freeFunctor m) β y c z)))
          (actSquare (A.freeFunctor m) (𝟙 x)
            (actSquare (A.freeFunctor m) (𝟙 y) (overTwist A β c z m))))
        ((A.freePseudofunctor m).compOver
          (liftAt (A.freeFunctor m) x y ((A.freeFunctor m).χApp z c))
          ((A.freePseudofunctor m).compOver (overJoin A (MC.tensorObj x y) z c m)
            (overActHom A (MC.assocApp x y z) c m))))
      (joinSourceSquare A H c x y z m).hom (baseSource H c x y z).hom := by
  let G := A.freeFunctor m
  let P := A.freePseudofunctor m
  have h₁ := Pseudofunctor.OverCell.pasteNat (F := P)
    (n := (pairComparison A H c x y (A.actObj z m)).symm)
    (N := (pairComparison (regular MC) H c x y z).symm)
    (m := (assocInvIdNat A x y (moduleActApp A β z c m)).symm)
    (M := (assocInvIdNat (regular MC) x y (β.bApp c z)).symm)
    (Pseudofunctor.OverCell.inv (F := P) (overCell_pairComparison G z H c x y))
    (Pseudofunctor.OverCell.inv (F := P)
      (overCell_assocInvIdNat_at G (overTwist A β c z m) x y))
  have h₂ := Pseudofunctor.OverCell.sqVPaste (F := P)
    (n := (pairComparison A H c (MC.tensorObj x y) z m).symm)
    (N := pairPassIso H c (MC.tensorObj x y) z)
    (m := (Twist.comparisonCell A β (MC.assocApp x y z) c m).symm)
    (M := β.bNat (𝟙 c) (MC.assocApp x y z))
    (overCell_pairPass A H m c (MC.tensorObj x y) z)
    (Pseudofunctor.OverCell.inv (F := P) (t := Twist.comparisonCell A β (MC.assocApp x y z) c m)
      (s := (β.bNat (𝟙 c) (MC.assocApp x y z)).symm)
      (overCell_comparisonCell_base A β (MC.assocApp x y z) c m))
  exact overCell_of_eq_squares P (Pseudofunctor.OverCell.sqVPaste (F := P) h₁ h₂)
    (congrArg (fun k => P.compOver (P.compOver (actSquare G (𝟙 c) k) _) _)
      (liftCell_free A x y z m)) rfl

/-- The 2-cell below the target. -/
def baseTarget :=
  sqVPaste
    (pasteNat
      ((ρ_ (moduleActApp (regular MC) β x c (MC.tensorObj y z)) ≪≫ (λ_ _).symm).symm ≪≫
        whiskerLeftIso _ ((regular MC).actIdIso x (MC.tensorObj c (MC.tensorObj y z))).symm)
      (((regular MC).actBy x).mapSquare (pairPassIso H c y z)))
    (pairPassIso H c x (MC.tensorObj y z)) ≪≫
    whiskerRightIso (whiskerLeftIso (moduleActApp (regular MC) β x c (MC.tensorObj y z))
        (((regular MC).actBy x).mapComp (moduleActApp (regular MC) β y c z)
          ((regular MC).actHom (𝟙 y) (β.bApp c z))) ≪≫ (α_ _ _ _).symm) _

/-- **The target lies over its 2-cell.** -/
theorem overCell_joinTarget :
    (A.freePseudofunctor m).OverCell
      ((A.freePseudofunctor m).compOver
        ((A.freePseudofunctor m).compOver (overInner A c x y z m)
          (overNested A c x (MC.tensorObj y z) m))
        (overTwist A β c (MC.tensorObj x (MC.tensorObj y z)) m))
      ((A.freePseudofunctor m).compOver
        ((A.freePseudofunctor m).compOver
          ((A.freePseudofunctor m).compOver
            (passAt (A.freeFunctor m) β x c ((A.freeFunctor m).χApp y z))
            (actSquare (A.freeFunctor m) (𝟙 x) (passSquare (A.freeFunctor m) β y c z)))
          (actSquare (A.freeFunctor m) (𝟙 x)
            (actSquare (A.freeFunctor m) (𝟙 y) (overTwist A β c z m))))
        ((A.freePseudofunctor m).compOver
          (actSquare (A.freeFunctor m) (𝟙 x) (overJoin A y z c m))
          (overJoin A x (MC.tensorObj y z) c m)))
      (joinTargetSquare A H c x y z m).hom (baseTarget H c x y z).hom := by
  let G := A.freeFunctor m
  let P := A.freePseudofunctor m
  let R := regular MC
  let e := G.χApp y z
  let u₁ := moduleActApp A β y c (A.actObj z m)
  let u₂ := A.actHom (𝟙 y) (moduleActApp A β z c m)
  have hn := (Pseudofunctor.OverCell.inv (F := P) (t := (moduleActNat A β x (𝟙 c) e).symm)
      (s := ρ_ (moduleActApp R β x c (MC.tensorObj y z)) ≪≫ (λ_ _).symm)
      (overCell_passNatural_at G β x c e)).comp
    ((Pseudofunctor.OverCell.inv (F := P) (t := Iso.refl _) (s := R.actIdIso x _)
      (overCell_actSquare_nested A x c y z m)).whiskerLeft (F := P) (passAt G β x c e))
  have hn' : P.OverCell
      (P.compOver (overInner A c x y z m) (passSquare G β x c (MC.tensorObj y z)))
      (P.compOver (passAt G β x c e) (actSquare G (𝟙 x) (overNested A c y z m)))
      (moduleActNat A β x (𝟙 c) e).hom
      ((ρ_ (moduleActApp R β x c (MC.tensorObj y z)) ≪≫ (λ_ _).symm).symm ≪≫
        whiskerLeftIso _ (R.actIdIso x (MC.tensorObj c (MC.tensorObj y z))).symm).hom :=
    LegsComm.of_eq hn
      ((congrArg (_ ≫ ·) (Bicategory.whiskerLeft_id _ _)).trans (Category.comp_id _)) rfl
  have hm := overCell_actByMapSquare G x
    (σ := (pairComparison A H c y z m).symm) (N₀ := pairPassIso H c y z)
    (overCell_pairPass A H m c y z)
  have h₁ := Pseudofunctor.OverCell.pasteNat (F := P) hn' hm
  have h₂ := Pseudofunctor.OverCell.sqVPaste (F := P)
    (n := pasteNat (moduleActNat A β x (𝟙 c) e)
      ((A.actBy x).mapSquare (pairComparison A H c y z m).symm))
    (m := (pairComparison A H c x (MC.tensorObj y z) m).symm)
    h₁ (overCell_pairPass A H m c x (MC.tensorObj y z))
  have hs := ((Pseudofunctor.OverCell.comp
      ((overCell_actByComp G x (passSquare G β y c z)
          (actSquare G (𝟙 y) (overTwist A β c z m))).whiskerLeft (F := P) (passAt G β x c e))
      (Pseudofunctor.OverCell.associator_inv (F := P) (passAt G β x c e) _ _))).whiskerRight
    (F := P) (P.compOver (actSquare G (𝟙 x) (overJoin A y z c m))
      (overJoin A x (MC.tensorObj y z) c m))
  refine LegsComm.of_eq (h₂.comp hs) ?_ (congrArg P.map₂ ?_)
  · exact ((congrArg (· ≫ _) (Bicategory.whiskerLeft_id _ _)).trans (Category.id_comp _)).symm
  · simp only [baseTarget]
    rfl

end FarTopology.Fusion

end

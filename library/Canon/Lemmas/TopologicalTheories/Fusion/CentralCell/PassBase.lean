/-
Passing through alpha induction over the second hexagonators.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairTrans
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.NatOver
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.OmegaBase

/-!
# Passing through alpha induction over the acting bicategory

The comparison of passing `b` past `c` through alpha induction at `x` is pasted from the lift cell
at `(c, b)`, the passing of the braiding and the associativity cell at `(b, c)`; each lies over a
cell of the acting bicategory.

* `FarTopology.Fusion.alphaPassSquare`: the cell.
* `FarTopology.Fusion.passBase`: the 2-cell of the acting bicategory.
* `FarTopology.Fusion.overCell_alphaPass_base`: the cell lies over it.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

section Plain

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- Three factors recovered from a cancelled pair. -/
theorem core_actBySplit {o₀ o₁ o₂ o₃ : D} {i : o₀ ⟶ o₁} {g : o₁ ⟶ o₂} {h : o₂ ⟶ o₃}
    {r : o₃ ⟶ o₂} {f : o₀ ⟶ o₃} (S : f ≅ i ≫ g ≫ h) (U : h ≫ r ≅ 𝟙 o₂) (n : f ≫ r ≅ i ≫ g)
    (hn : n = whiskerRightIso S r ≪⊗≫ whiskerLeftIso (i ≫ g) U ≪⊗≫ Iso.refl (i ≫ g)) :
    n.hom ≫ i ◁ (ρ_ g).inv ≫ i ◁ g ◁ U.inv ≫ i ◁ (α_ g h r).inv ≫ (α_ i (g ≫ h) r).inv =
      S.hom ▷ r := by
  subst hn
  simp only [bicategoricalIsoComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.refl_hom]
  calc
    _ = 𝟙 _ ⊗≫ S.hom ▷ r ⊗≫ (i ≫ g) ◁ (U.hom ≫ U.inv) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- The composite of the three pieces of passing. -/
theorem core_alphaPass {F : B ⥤ᵖ D} {o₀ o₁ o₂ o₃ o₄ q : D} {X Y Z W : B} {i : o₀ ⟶ o₁}
    {b : o₁ ⟶ o₂} {a : o₂ ⟶ o₃} {s : o₃ ⟶ o₄} {t : o₄ ⟶ F.obj W} {j : o₁ ⟶ F.obj Y}
    {k : o₂ ⟶ F.obj Z} {e₁ : o₀ ⟶ q} {e₂ : q ⟶ F.obj X} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ W}
    (L : i ≫ j ≅ (e₁ ≫ e₂) ≫ F.map f) (p p' : b ≫ k ≅ j ≫ F.map g)
    (w : a ≫ s ≫ t ≅ k ≫ F.map h) (hp : p' = p) :
    (𝟙 (i ≫ b ≫ a)) ▷ s ▷ t ≫
      ((α_ (i ≫ b ≫ a) s t).hom ≫ (α_ i (b ≫ a) (s ≫ t)).hom ≫ i ◁ (α_ b a (s ≫ t)).hom) ≫
      i ◁ b ◁ w.hom ≫
      i ◁ ((α_ b k (F.map h)).inv ≫ p.hom ▷ F.map h ≫ (α_ j (F.map g) (F.map h)).hom) ≫
      (α_ i j (F.map g ≫ F.map h)).inv ≫ L.hom ▷ (F.map g ≫ F.map h) ≫
      (α_ (e₁ ≫ e₂) (F.map f) (F.map g ≫ F.map h)).hom ≫
      (e₁ ≫ e₂) ◁ (F.mapComp₃ f g h).inv ≫ (α_ e₁ e₂ (F.map (f ≫ g ≫ h))).hom =
    (α_ (i ≫ b ≫ a) s t).hom ≫ (F.compOver L (F.compOver p' w)).hom ≫
      (α_ e₁ e₂ (F.map (f ≫ g ≫ h))).hom := by
  subst hp
  simp only [Pseudofunctor.compOver, sqVPaste, Pseudofunctor.mapComp₃, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ i ◁ b ◁ w.hom ⊗≫ i ◁ p'.hom ▷ F.map h ⊗≫
          L.hom ▷ (F.map g ≫ F.map h) ⊗≫ ((e₁ ≫ e₂) ≫ F.map f) ◁ (F.mapComp g h).inv ⊗≫
          (e₁ ≫ e₂) ◁ (F.mapComp f (g ≫ h)).inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ i ◁ b ◁ w.hom ⊗≫ i ◁ p'.hom ▷ F.map h ⊗≫
          (L.hom ▷ (F.map g ≫ F.map h) ≫ ((e₁ ≫ e₂) ≫ F.map f) ◁ (F.mapComp g h).inv) ⊗≫
          (e₁ ≫ e₂) ◁ (F.mapComp f (g ≫ h)).inv ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)
  {β : Braiding MC.toTensorAssociator} (H : Hexagonators β)

variable (β) in
/-- A commutation at a joined point lies over its three factors. -/
theorem overCell_openTwist (p q r : C) (m : M) :
    (A.freePseudofunctor m).OverCell (overTwistFirst A β p q r m)
      ((A.freePseudofunctor m).compOver (overJoin A p q r m)
        ((A.freePseudofunctor m).compOver (overActHom A (β.bApp p q) r m) (overUnjoin A q p r m)))
      (openApp A β q p (A.actObj r m)).hom
      (𝟙 ((MC.assocInvApp p q r ≫ MC.tensorHom (β.bApp p q) (𝟙 r)) ≫ MC.assocApp q p r) ⊗≫
        𝟙 (MC.assocInvApp p q r ≫ MC.tensorHom (β.bApp p q) (𝟙 r) ≫
          (𝟙 _ ≫ 𝟙 _) ≫ MC.assocApp q p r)) := by
  let P := A.freePseudofunctor m
  let T := overTwistFirst A β p q r m
  let J := overJoin A p q r m
  let J' := overJoin A q p r m
  let OA := overActHom A (β.bApp p q) r m
  let AL := overUnjoin A q p r m
  have hX : Bicategory.IsEquivalence (MC.assocInvApp q p r) :=
    ⟨MC.assocApp q p r, ⟨(MC.assocCounitIso q p r).symm⟩, ⟨(MC.assocUnitIso q p r).symm⟩⟩
  have h := (overCell_commuteJoin_first (β := β) A p q r m).comp <|
    ((Pseudofunctor.OverCell.rightUnitor_inv (F := P) OA).whiskerLeft (F := P) J).comp <|
    (((Pseudofunctor.OverCell.inv (t := actCancel A q p (A.actObj r m))
      (s := (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 _ ≫ 𝟙 _) (MC.assocUnitIso q p r).symm ≪≫ ρ_ _) ≪≫ ρ_ _)
      (overCell_assocUnit_base A q p r m)).whiskerLeft (F := P) OA).whiskerLeft (F := P) J).comp <|
    ((Pseudofunctor.OverCell.associator_inv (F := P) OA AL J').whiskerLeft (F := P) J).comp
      (Pseudofunctor.OverCell.associator_inv (F := P) J (P.compOver OA AL) J')
  refine Pseudofunctor.OverCell.of_whiskerRight (F := P) (nx' := J') hX ?_
  refine LegsComm.of_eq h ?_ (congrArg P.map₂ ?_)
  · exact core_actBySplit (openApp A β q p (A.actObj r m)) (actCancel A q p (A.actObj r m))
      (commuteJoin A β p q (A.actObj r m)) (commuteJoin_eq_openApp A β p q (A.actObj r m))
  · simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv]
    calc
      _ = 𝟙 _ ⊗≫ (MC.assocInvApp p q r ≫ MC.tensorHom (β.bApp p q) (𝟙 r)) ◁
            ((MC.assocUnitIso q p r).inv ≫ (MC.assocUnitIso q p r).hom) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory

variable (β) in
/-- A commutation under the action of an object lies over its three factors. -/
theorem overCell_actBySplit_base (a c x : C) (m : M) :
    (A.freePseudofunctor m).OverCell (overActBy a (overTwist A β c x m))
      ((A.freePseudofunctor m).compOver (overNested A a c x m)
        ((A.freePseudofunctor m).compOver (actInvMidNat A a (β.bApp c x) m)
          (overUnjoinUnder A a x c m)))
      (actBySplit A β a x c m).hom
      (𝟙 (MC.tensorHom (𝟙 a) (β.bApp c x)) ⊗≫
        𝟙 (𝟙 _ ≫ MC.tensorHom (𝟙 a) (β.bApp c x) ≫ 𝟙 _)) := by
  let P := A.freePseudofunctor m
  let N := overNested A a c x m
  let OM := actInvMidNat A a (β.bApp c x) m
  let XA := overUnjoinUnder A a x c m
  let N' := overNested A a x c m
  have hX : Bicategory.IsEquivalence (𝟙 (MC.tensorObj a (MC.tensorObj x c))) :=
    ⟨𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩
  have h := (overCell_actCommuteJoin_base (β := β) A c a x m).comp <|
    ((Pseudofunctor.OverCell.rightUnitor_inv (F := P) OM).whiskerLeft (F := P) N).comp <|
    (((Pseudofunctor.OverCell.inv (t := actByUnit A a x c m) (s := λ_ (𝟙 _))
      (overCell_cancelSquare (F := P) (actInvApp A a (MC.tensorObj x c) m)
        (actByUnit A a x c m))).whiskerLeft (F := P) OM).whiskerLeft (F := P) N).comp <|
    ((Pseudofunctor.OverCell.associator_inv (F := P) OM XA N').whiskerLeft (F := P) N).comp
      (Pseudofunctor.OverCell.associator_inv (F := P) N (P.compOver OM XA) N')
  refine Pseudofunctor.OverCell.of_whiskerRight (F := P) (nx' := N') hX ?_
  refine LegsComm.of_eq h ?_ (congrArg P.map₂ ?_)
  · exact core_actBySplit (actBySplit A β a x c m) (actByUnit A a x c m)
      (actCommuteJoin A β a c x m) (actCommuteJoin_eq_actBySplit A β a c x m)
  · bicategory

variable (β) in
/-- Passing `b` past `c` through the action of `x`, for associativity cells `w` at `(b, c)` and
`w'` at `(c, b)`. -/
def alphaPassSquare (x b c : C) (m : M)
    (w : moduleActApp A β x (MC.tensorObj b c) m ≫ A.actHom (𝟙 x) (A.assocApp b c m) ≅
      A.assocApp b c (A.actObj x m) ≫
        A.actHom (𝟙 b) (moduleActApp A β x c m) ≫ moduleActApp A β x b (A.actObj c m))
    (w' : moduleActApp A β x (MC.tensorObj c b) m ≫ A.actHom (𝟙 x) (A.assocApp c b m) ≅
      A.assocApp c b (A.actObj x m) ≫
        A.actHom (𝟙 c) (moduleActApp A β x b m) ≫ moduleActApp A β x c (A.actObj b m)) :
    moduleActApp A β b c (A.actObj x m) ≫
        A.actHom (𝟙 b) (moduleActApp A β x c m) ≫ moduleActApp A β x b (A.actObj c m) ≅
      (A.actHom (𝟙 c) (moduleActApp A β x b m) ≫ moduleActApp A β x c (A.actObj b m)) ≫
        A.actHom (𝟙 x) (moduleActApp A β b c m) :=
  (A.actBy x).compOver
    (mateSquare ((A.actBy x).mapUnitIso (A.assocUnit c b m)) (actCounit A c b (A.actObj x m))
      w'.symm)
    ((A.actBy x).compOver
      (whiskerRightIso (A.actHomIso (Iso.refl (β.bApp c b)) ((A.actBy x).mapId m)).symm _ ≪≫
        moduleActNat A β x (β.bApp c b) (𝟙 m))
      w.symm)

/-- The 2-cell of the acting bicategory under passing `b` past `c` through alpha induction at
`x`. -/
def passBase (c b x : C) :
    (((MC.assocInvApp c b x ≫ MC.tensorHom (β.bApp c b) (𝟙 x)) ≫ MC.assocApp b c x) ≫
        MC.tensorHom (𝟙 b) (β.bApp c x)) ≫
        ((MC.assocInvApp b x c ≫ MC.tensorHom (β.bApp b x) (𝟙 c)) ≫ MC.assocApp x b c) ⟶
      MC.tensorHom (𝟙 c) (β.bApp b x) ≫
        ((MC.assocInvApp c x b ≫ MC.tensorHom (β.bApp c x) (𝟙 b)) ≫ MC.assocApp x c b) ≫
          MC.tensorHom (𝟙 x) (β.bApp c b) :=
  𝟙 _ ⊗≫ (MC.assocInvApp c b x ≫ MC.tensorHom (β.bApp c b) (𝟙 x) ≫ MC.assocApp b c x) ◁
      ((H.hexS b c x).inv ▷ MC.assocApp x b c) ⊗≫
    (MC.assocInvApp c b x ≫ MC.tensorHom (β.bApp c b) (𝟙 x)) ◁
      (MC.assocUnitIso b c x).inv ▷
        (β.bApp (MC.tensorObj b c) x ≫ MC.assocInvApp x b c ≫ MC.assocApp x b c) ⊗≫
    MC.assocInvApp c b x ◁ (β.bNat (β.bApp c b) (𝟙 x)).hom ▷
      (MC.assocInvApp x b c ≫ MC.assocApp x b c) ⊗≫
    (MC.assocInvApp c b x ≫ β.bApp (MC.tensorObj c b) x ≫ MC.tensorHom (𝟙 x) (β.bApp c b)) ◁
      (MC.assocCounitIso x b c).hom ⊗≫
    (MC.assocInvApp c b x ≫ β.bApp (MC.tensorObj c b) x) ◁ (MC.assocCounitIso x c b).inv ▷
      MC.tensorHom (𝟙 x) (β.bApp c b) ⊗≫
    (H.hexS c b x).hom ▷ (MC.assocApp x c b ≫ MC.tensorHom (𝟙 x) (β.bApp c b)) ⊗≫ 𝟙 _

/-- **Passing through alpha induction lies over the acting bicategory.** -/
theorem overCell_alphaPass_base (x b c : C) (m : M)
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
    (A.freePseudofunctor m).OverCell
      ((A.freePseudofunctor m).compOver
        ((A.freePseudofunctor m).compOver (overTwistFirst A β c b x m)
          (overActBy b (overTwist A β c x m)))
        (overTwistFirst A β b x c m))
      ((A.freePseudofunctor m).compOver (overActBy c (overTwist A β b x m))
        ((A.freePseudofunctor m).compOver (overTwistFirst A β c x b m)
          (overActBy x (overTwist A β c b m))))
      ((α_ _ _ _).hom ≫ (alphaPassSquare A β x b c m w w').hom ≫ (α_ _ _ _).hom)
      (passBase H c b x) := by
  let P := A.freePseudofunctor m
  let J := overJoin A c b x m
  let OA := overActHom A (β.bApp c b) x m
  let AL := overUnjoin A b c x m
  let Tbc := overTwist A β (MC.tensorObj b c) x m
  let Tcb := overTwist A β (MC.tensorObj c b) x m
  let OM := actInvMidNat A x (β.bApp c b) m
  let XA := overUnjoinUnder A x b c m
  let Bb := overActBy (A := A) b (overTwist A β c x m)
  let T := overTwistFirst A β b x c m
  let Bc := overActBy (A := A) c (overTwist A β b x m)
  let T' := overTwistFirst A β c x b m
  let N := overNested A x c b m
  have k₁ := ((overCell_openTwist A β c b x m).whiskerRight (F := P) Bb).whiskerRight (F := P) T
  have k₂ := (Pseudofunctor.OverCell.associator_hom (F := P)
      (P.compOver J (P.compOver OA AL)) Bb T).comp <|
    (Pseudofunctor.OverCell.associator_hom (F := P) J (P.compOver OA AL) (P.compOver Bb T)).comp
      ((Pseudofunctor.OverCell.associator_hom (F := P) OA AL (P.compOver Bb T)).whiskerLeft
        (F := P) J)
  have k₃ := ((Pseudofunctor.OverCell.inv (t := w)
      (s := Iso.refl (β.bApp (MC.tensorObj b c) x ≫ 𝟙 _) ≪⊗≫
        whiskerRightIso (MC.assocUnitIso b c x) (β.bApp (MC.tensorObj b c) x) ≪⊗≫
        whiskerLeftIso (MC.assocApp b c x) (Iso.refl (MC.assocInvApp b c x ≫
            β.bApp (MC.tensorObj b c) x) ≪⊗≫
          whiskerLeftIso (MC.assocInvApp b c x ≫ β.bApp (MC.tensorObj b c) x)
            (MC.assocCounitIso x b c).symm ≪⊗≫
          whiskerRightIso (H.hexS b c x) (MC.assocApp x b c) ≪⊗≫ Iso.refl _) ≪⊗≫ Iso.refl _)
      (overCell_omega_base A H b c x m w hw)).whiskerLeft (F := P) OA).whiskerLeft (F := P) J
  have k₄ := ((Pseudofunctor.OverCell.associator_inv (F := P) OA Tbc XA).comp <|
    ((overCell_passTwist_base A β (β.bApp c b) x m).whiskerRight (F := P) XA).comp
      (Pseudofunctor.OverCell.associator_hom (F := P) Tcb OM XA)).whiskerLeft (F := P) J
  have k₅ := (Pseudofunctor.OverCell.associator_inv (F := P) J Tcb (P.compOver OM XA)).comp <|
    ((overCell_liftCell_base A H c b x m w' hw').whiskerRight (F := P) (P.compOver OM XA)).comp <|
    (Pseudofunctor.OverCell.associator_hom (F := P) (P.compOver Bc T') N (P.compOver OM XA)).comp <|
    ((Pseudofunctor.OverCell.inv (t := actBySplit A β x b c m)
      (s := Iso.refl (MC.tensorHom (𝟙 x) (β.bApp c b)) ≪⊗≫
        Iso.refl (𝟙 _ ≫ MC.tensorHom (𝟙 x) (β.bApp c b) ≫ 𝟙 _))
      (overCell_actBySplit_base A β x c b m)).whiskerLeft (F := P) (P.compOver Bc T')).comp
    (Pseudofunctor.OverCell.associator_hom (F := P) Bc T' (overActBy x (overTwist A β c b m)))
  refine LegsComm.of_eq (k₁.comp (k₂.comp (k₃.comp (k₄.comp k₅)))) ?_ (congrArg P.map₂ ?_)
  · exact core_alphaPass (F := A.actBy x)
      (mateSquare ((A.actBy x).mapUnitIso (A.assocUnit c b m)) (actCounit A c b (A.actObj x m))
        w'.symm)
      (whiskerRightIso (A.actHomIso (Iso.refl (β.bApp c b)) (A.actIdIso x m).symm) _ ≪≫
        moduleActNat A β x (β.bApp c b) (𝟙 m))
      (whiskerRightIso
          (A.actHomIso (Iso.refl (β.bApp c b)) ((A.actBy x).mapId m)).symm _ ≪≫
        moduleActNat A β x (β.bApp c b) (𝟙 m))
      w.symm
      (congrArg (fun e => whiskerRightIso (A.actHomIso (Iso.refl (β.bApp c b)) e) _ ≪≫
          moduleActNat A β x (β.bApp c b) (𝟙 m))
        (congrArg Iso.symm (Iso.ext (actBy_mapId A x m) : (A.actBy x).mapId m = A.actIdIso x m)))
  · simp only [passBase, liftBase, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv,
      Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
    let f₁ := MC.assocInvApp c b x
    let g₁ := MC.tensorHom (β.bApp c b) (𝟙 x)
    calc
      _ = 𝟙 _ ⊗≫ (f₁ ≫ g₁ ≫ MC.assocApp b c x) ◁ ((H.hexS b c x).inv ▷ MC.assocApp x b c) ⊗≫
            (f₁ ≫ g₁) ◁ ((MC.assocApp b c x ≫ MC.assocInvApp b c x) ◁
                (𝟙 (β.bApp (MC.tensorObj b c) x ≫ MC.assocInvApp x b c ≫
                    MC.assocApp x b c) ⊗≫ β.bApp (MC.tensorObj b c) x ◁
                    (MC.assocCounitIso x b c).hom ⊗≫
                  𝟙 (β.bApp (MC.tensorObj b c) x)) ≫
              (MC.assocUnitIso b c x).inv ▷ β.bApp (MC.tensorObj b c) x) ⊗≫
            f₁ ◁ (β.bNat (β.bApp c b) (𝟙 x)).hom ⊗≫
            (f₁ ≫ β.bApp (MC.tensorObj c b) x) ◁ (MC.assocCounitIso x c b).inv ▷
              MC.tensorHom (𝟙 x) (β.bApp c b) ⊗≫
            (H.hexS c b x).hom ▷
              (MC.assocApp x c b ≫ MC.tensorHom (𝟙 x) (β.bApp c b)) ⊗≫ 𝟙 _ := by
        dsimp only [f₁, g₁]; bicategory
      _ = 𝟙 _ ⊗≫ (f₁ ≫ g₁ ≫ MC.assocApp b c x) ◁ ((H.hexS b c x).inv ▷ MC.assocApp x b c) ⊗≫
            (f₁ ≫ g₁) ◁ (MC.assocUnitIso b c x).inv ▷
              (β.bApp (MC.tensorObj b c) x ≫ MC.assocInvApp x b c ≫ MC.assocApp x b c) ⊗≫
            f₁ ◁ ((g₁ ≫ β.bApp (MC.tensorObj b c) x) ◁ (MC.assocCounitIso x b c).hom ≫
              (β.bNat (β.bApp c b) (𝟙 x)).hom ▷ 𝟙 _) ⊗≫
            (f₁ ≫ β.bApp (MC.tensorObj c b) x) ◁ (MC.assocCounitIso x c b).inv ▷
              MC.tensorHom (𝟙 x) (β.bApp c b) ⊗≫
            (H.hexS c b x).hom ▷
              (MC.assocApp x c b ≫ MC.tensorHom (𝟙 x) (β.bApp c b)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; dsimp only [f₁, g₁]; bicategory
      _ = _ := by
        rw [whisker_exchange]; dsimp only [f₁, g₁]; bicategory

end FarTopology.Fusion

end

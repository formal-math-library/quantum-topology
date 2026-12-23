/-
Composites of actions over 1-cells of the acting bicategory.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.FreeFunctor
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.Cancel
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.TransferSquare
import Canon.Lemmas.TopologicalTheories.Fusion.HalfBraid.Comparison

/-!
# Composites of actions over the acting bicategory

Iterated actions on `y` are read in `(- ▷ y)` along inverse associativities, bracketed to the
right or to the left. The commutations of two actions, the joins and the actions of 1-morphisms
lie over the braiding, the associators and the tensor products of 1-morphisms.

* `FarTopology.Fusion.frameRight`, `FarTopology.Fusion.frameLeft`: the two readings.
* `FarTopology.Fusion.overTwist`, `FarTopology.Fusion.overTwistJoin`,
  `FarTopology.Fusion.overTwistFirst`: commutations.
* `FarTopology.Fusion.overActBy`: acting by an object on a square.
* `FarTopology.Fusion.passNat_free`: passing a 1-morphism through a free module 2-functor.
* `FarTopology.Fusion.overCell_square`: a square lies over the unit square of its base.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

section Square

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F : A ⥤ᵖ D}

/-- A square lies over the unit square of its base, its ends being read over identities. -/
theorem overCell_square {z w : D} {X Y : A} {e : z ⟶ F.obj X} {e' : w ⟶ F.obj Y} {u : z ⟶ w}
    {f : X ⟶ Y} (n : u ≫ e' ≅ e ≫ F.map f) :
    F.OverCell (F.compOver n (whiskerLeftIso e' (F.mapId Y).symm))
      (F.compOver (whiskerLeftIso e (F.mapId X).symm) (Bicategory.idNat (F.map f))) n.hom
      ((ρ_ f).hom ≫ (λ_ f).inv) := by
  simp only [Pseudofunctor.OverCell, LegsComm, Pseudofunctor.compOver, Bicategory.sqVPaste,
    Bicategory.idNat, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, F.map₂_comp,
    F.map₂_right_unitor]
  have h : F.map₂ (λ_ f).inv = (λ_ (F.map f)).inv ≫ (F.mapId X).inv ▷ F.map f ≫
      (F.mapComp (𝟙 X) f).inv := by
    rw [← cancel_mono (F.map₂ (λ_ f).hom), ← F.map₂_comp, Iso.inv_hom_id, F.map₂_id,
      F.map₂_left_unitor]
    simp
  rw [h]
  calc
    _ = 𝟙 _ ⊗≫ n.hom ⊗≫ e ◁ ((F.mapId X).inv ▷ F.map f ≫ (F.mapComp (𝟙 X) f).inv) := by
      bicategory
    _ = _ := by
      symm
      calc
        _ = 𝟙 _ ⊗≫ (u ◁ (e' ◁ (F.mapId Y).inv) ⊗≫ n.hom ▷ F.map (𝟙 Y)) ⊗≫
              e ◁ (((F.mapComp f (𝟙 Y)).inv ≫ (F.mapComp f (𝟙 Y)).hom) ≫
                F.map f ◁ (F.mapId Y).hom) ⊗≫
              e ◁ ((F.mapId X).inv ▷ F.map f ≫ (F.mapComp (𝟙 X) f).inv) := by bicategory
        _ = 𝟙 _ ⊗≫ n.hom ▷ 𝟙 (F.obj Y) ⊗≫
              e ◁ (F.map f ◁ ((F.mapId Y).inv ≫ (F.mapId Y).hom)) ⊗≫
              e ◁ ((F.mapId X).inv ▷ F.map f ≫ (F.mapComp (𝟙 X) f).inv) := by
          rw [Iso.inv_hom_id, Category.id_comp]
          calc
            _ = 𝟙 _ ⊗≫ ((u ≫ e') ◁ (F.mapId Y).inv ≫ n.hom ▷ F.map (𝟙 Y)) ⊗≫
                  e ◁ F.map f ◁ (F.mapId Y).hom ⊗≫
                  e ◁ ((F.mapId X).inv ▷ F.map f ≫ (F.mapComp (𝟙 X) f).inv) := by bicategory
            _ = _ := by rw [whisker_exchange]; bicategory
        _ = _ := by rw [Iso.inv_hom_id]; bicategory

end Square

open HigherFusion HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)
  (β : Braiding MC.toTensorAssociator)

/-- Three nested actions read bracketed to the right. -/
abbrev frameRight (p q r : C) (y : M) :
    A.actObj p (A.actObj q (A.actObj r y)) ⟶
      (A.freePseudofunctor y).obj (MC.tensorObj p (MC.tensorObj q r)) :=
  A.actHom (𝟙 p) (actInvApp A q r y) ≫ actInvApp A p (MC.tensorObj q r) y

/-- Three nested actions read bracketed to the left. -/
abbrev frameLeft (p q r : C) (y : M) :
    A.actObj p (A.actObj q (A.actObj r y)) ⟶
      (A.freePseudofunctor y).obj (MC.tensorObj (MC.tensorObj p q) r) :=
  actInvApp A p q (A.actObj r y) ≫ actInvApp A (MC.tensorObj p q) r y

/-- Joining the outer two of three lies over the inverse associator. -/
def overJoin (p q r : C) (y : M) :
    actInvApp A p q (A.actObj r y) ≫ actInvApp A (MC.tensorObj p q) r y ≅
      frameRight A p q r y ≫ (A.freePseudofunctor y).map (MC.assocInvApp p q r) :=
  (actConj A p q r y).symm

/-- The right reading is the left one followed by the associator. -/
def frameRightIso (p q r : C) (y : M) :
    frameRight A p q r y ≅
      frameLeft A p q r y ≫ (A.freePseudofunctor y).map (MC.assocApp p q r) :=
  (ρ_ _).symm ≪≫ whiskerLeftIso _
      ((A.freePseudofunctor y).mapUnitIso (MC.assocCounitIso p q r).symm) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (actConj A p q r y) _

/-- A commutation lies over the braiding. -/
def overTwist (p q : C) (y : M) :
    moduleActApp A β q p y ≫ actInvApp A q p y ≅
      actInvApp A p q y ≫ (A.freePseudofunctor y).map (β.bApp p q) :=
  braidCancel A β p q y

/-- An action of a 1-morphism lies over its tensor with an identity. -/
def overActHom {a a' : C} (g : a ⟶ a') (c : C) (y : M) :
    A.actHom g (𝟙 (A.actObj c y)) ≫ actInvApp A a' c y ≅
      actInvApp A a c y ≫ (A.freePseudofunctor y).map (MC.tensorHom g (𝟙 c)) :=
  actInvIdNat A g c y

/-- A commutation of the outer two of three, read bracketed to the left afterwards. -/
def overTwistJoin (p q r : C) (y : M) :
    moduleActApp A β q p (A.actObj r y) ≫ frameLeft A q p r y ≅
      frameRight A p q r y ≫ (A.freePseudofunctor y).map
        (MC.assocInvApp p q r ≫ MC.tensorHom (β.bApp p q) (𝟙 r)) :=
  pasteNat (overTwist A β p q (A.actObj r y)) (overActHom A (β.bApp p q) r y) ≪≫
    whiskerRightIso (overJoin A p q r y) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((A.freePseudofunctor y).mapComp _ _).symm

/-- A commutation of the outer two of three, read bracketed to the right. -/
def overTwistFirst (p q r : C) (y : M) :
    moduleActApp A β q p (A.actObj r y) ≫ frameRight A q p r y ≅
      frameRight A p q r y ≫ (A.freePseudofunctor y).map
        ((MC.assocInvApp p q r ≫ MC.tensorHom (β.bApp p q) (𝟙 r)) ≫ MC.assocApp q p r) :=
  whiskerLeftIso _ (frameRightIso A q p r y) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (overTwistJoin A β p q r y) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((A.freePseudofunctor y).mapComp _ _).symm

variable {A} in
/-- Acting by `c` carries a square over `f` to one over `𝟙 c ⊗ f`. -/
def overActBy (c : C) {y z z' : M} {Q Q' : C} {e : z ⟶ (A.freePseudofunctor y).obj Q}
    {e' : z' ⟶ (A.freePseudofunctor y).obj Q'} {u : z ⟶ z'} {f : Q ⟶ Q'}
    (n : u ≫ e' ≅ e ≫ (A.freePseudofunctor y).map f) :
    A.actHom (𝟙 c) u ≫ (A.actHom (𝟙 c) e' ≫ actInvApp A c Q' y) ≅
      (A.actHom (𝟙 c) e ≫ actInvApp A c Q y) ≫
        (A.freePseudofunctor y).map (MC.tensorHom (𝟙 c) f) :=
  transferSquare (passTrans (A.freeFunctor y) c) n

/-- Passing a 1-morphism through a free module 2-functor is its action at a joined point. -/
theorem passNat_free {a a' : C} (f : a ⟶ a') (d : C) (m : M) :
    passNat (A.freeFunctor m) f d = overActHom A f d m := by
  have e : (A.actHomIso (Iso.refl f) ((A.freeFunctor m).toPseudofunctor.mapId d)).symm =
      A.actHomIso (Iso.refl f) (A.actIdIso d m).symm :=
    Iso.ext (congrArg (fun i => (A.actHomIso (Iso.refl f) i).inv)
      (Iso.ext (A.freePseudofunctor_mapId m d) :
        (A.freeFunctor m).toPseudofunctor.mapId d = A.actIdIso d m))
  exact congrArg (fun i => whiskerRightIso i _ ≪≫
    A.assoc.inv.naturality ((f ×ₘ 𝟙 d) ×ₘ 𝟙 m)) e

end FarTopology.Fusion

end

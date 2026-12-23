/-
The associativity cell of alpha induction lying over itself along a module 2-functor.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.OmegaCore
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.PairOver

/-!
# The cell of alpha induction over itself

The associativity cell of alpha induction is pasted from pentagonators, squares of associativities,
their units and the action of a hexagonator, all of which lie over themselves along a module
2-functor `F`.  So the cell in the target at `F y` lies over the cell in the source at `y`.

* `FarTopology.Fusion.overCell_omegaPost`: the cell lies over itself.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction Pseudofunctor

set_option backward.isDefEq.respectTransparency false

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} (F : ModuleTwoFunctor A B)
  (β : Braiding MC.toTensorAssociator)

/-- Composites up to coherence lie over composites up to coherence, the coherences being read
from the composites. -/
theorem overCell_isoComp {z w : N} {X Y : M} {e : z ⟶ F.obj X} {e' : w ⟶ F.obj Y}
    {u₁ u₂ u₃ u₄ : z ⟶ w} {p₁ p₂ p₃ p₄ : X ⟶ Y} {n₁ : u₁ ≫ e' ≅ e ≫ F.map p₁}
    {n₂ : u₂ ≫ e' ≅ e ≫ F.map p₂} {n₃ : u₃ ≫ e' ≅ e ≫ F.map p₃}
    {n₄ : u₄ ≫ e' ≅ e ≫ F.map p₄} {cD : BicategoricalCoherence u₂ u₃}
    {cA : BicategoricalCoherence p₂ p₃} {t : u₁ ≅ u₂} {t' : u₃ ≅ u₄} {s : p₁ ≅ p₂}
    {s' : p₃ ≅ p₄} (h : F.toPseudofunctor.OverCell n₁ n₂ t.hom s.hom)
    [hc : CoherenceOver cD cA n₂ n₃] (h' : F.toPseudofunctor.OverCell n₃ n₄ t'.hom s'.hom) :
    F.toPseudofunctor.OverCell n₁ n₄ (@bicategoricalIsoComp _ _ _ _ _ _ _ _ cD t t').hom
      (@bicategoricalIsoComp _ _ _ _ _ _ _ _ cA s s').hom :=
  Pseudofunctor.OverCell.bicategoricalIsoComp h h'

variable {F}

/-- A composite of three under the action by an object lies over itself. -/
theorem overCell_actBy_mapComp₃ (a : C) {z z' z'' z₃ : N} {Y Y' Y'' Y₃ : M} {e : z ⟶ F.obj Y}
    {e' : z' ⟶ F.obj Y'} {e'' : z'' ⟶ F.obj Y''} {e₃ : z₃ ⟶ F.obj Y₃} {u : z ⟶ z'}
    {v : z' ⟶ z''} {r : z'' ⟶ z₃} {p : Y ⟶ Y'} {q : Y' ⟶ Y''} {o : Y'' ⟶ Y₃}
    (n : u ≫ e' ≅ e ≫ F.map p) (m : v ≫ e'' ≅ e' ≫ F.map q) (l : r ≫ e₃ ≅ e'' ≫ F.map o) :
    F.toPseudofunctor.OverCell
      (actSquare F (𝟙 a) (F.toPseudofunctor.compOver n (F.toPseudofunctor.compOver m l)))
      (F.toPseudofunctor.compOver (actSquare F (𝟙 a) n)
        (F.toPseudofunctor.compOver (actSquare F (𝟙 a) m) (actSquare F (𝟙 a) l)))
      ((B.actBy a).mapComp₃ u v r).hom ((A.actBy a).mapComp₃ p q o).hom :=
  (overCell_actByComp F a n (F.toPseudofunctor.compOver m l)).comp
    ((overCell_actByComp F a m l).whiskerLeft _)

variable (F)

/-- The associativity cancelled under the action of an object lies over itself. -/
theorem overCell_actByUnit (a b c : C) (y : M) :
    F.toPseudofunctor.OverCell
      (F.toPseudofunctor.compOver (actSquare F (𝟙 a) (F.ω b c y).symm)
        (actSquare F (𝟙 a) (liftCell F b c y)))
      (F.toPseudofunctor.idOver (actEnd F a (F.χApp (MC.tensorObj b c) y)))
      (actByUnit B a b c (F.obj y)).hom (actByUnit A a b c y).hom :=
  Pseudofunctor.OverCell.inv (t := (B.actBy a).mapUnitIso (B.assocUnit b c (F.obj y)))
    (s := (A.actBy a).mapUnitIso (A.assocUnit b c y))
    (overCell_actByMapUnit F a (overCell_assocUnit F b c y))


/-- The cancelled inverse associativities lie over themselves. -/
theorem overCell_omegaJ (x a c : C) (y : M) :
    F.toPseudofunctor.OverCell
      (F.toPseudofunctor.compOver (actSquare F (𝟙 x) (F.ω a c y).symm)
        (F.toPseudofunctor.compOver (liftAt F x a (F.χApp c y))
          (liftCell F (MC.tensorObj x a) c y)))
      (F.toPseudofunctor.compOver (liftCell F x (MC.tensorObj a c) y)
        (passNat F (MC.assocInvApp x a c) y))
      (omegaJ B x a c (F.obj y)).hom (omegaJ A x a c y).hom :=
  (((overCell_actConj F x a c y).inv.comp (OverCell.associator_hom _ _ _)).whiskerLeft _).comp <|
    (OverCell.associator_inv _ _ _).comp <|
    ((overCell_actByUnit F x a c y).whiskerRight _).comp (OverCell.leftUnitor_hom _)

/-- The composite with the cancelling pair removed lies over itself. -/
theorem overCell_omegaSource (x a c : C) (y : M) :
    F.toPseudofunctor.OverCell
      (F.toPseudofunctor.compOver (passSquare F β x (MC.tensorObj a c) y)
        (F.toPseudofunctor.compOver (liftCell F x (MC.tensorObj a c) y)
          (passNat F (MC.assocInvApp x a c) y)))
      (F.toPseudofunctor.compOver
        (F.toPseudofunctor.compOver (liftCell F (MC.tensorObj a c) x y)
          (passNat F (β.bApp (MC.tensorObj a c) x) y))
        (passNat F (MC.assocInvApp x a c) y))
      (omegaSource B β x a c (F.obj y)).hom (omegaSource A β x a c y).hom := by
  unfold passSquare
  exact
  overCell_isoComp F ((OverCell.refl _).whiskerRight _) <|
    overCell_isoComp F
      ((((overCell_assocUnit F x (MC.tensorObj a c) y).inv
        (t := B.assocUnit x (MC.tensorObj a c) (F.obj y))
        (s := A.assocUnit x (MC.tensorObj a c) y)).whiskerLeft _).whiskerRight _) <|
    OverCell.refl _

variable (H : Hexagonators β)

/-- The rewriting by the hexagonator lies over itself. -/
theorem overCell_omegaPsi (x a c : C) (y : M) :
    F.toPseudofunctor.OverCell
      (F.toPseudofunctor.compOver (actSquare F (𝟙 a) (passSquare F β x c y))
        (F.toPseudofunctor.compOver (passAt F β x a (F.χApp c y))
          (F.toPseudofunctor.compOver (liftAt F x a (F.χApp c y))
            (liftCell F (MC.tensorObj x a) c y))))
      (F.toPseudofunctor.compOver (actSquare F (𝟙 a) (liftCell F c x y))
        (F.toPseudofunctor.compOver (liftCell F a (MC.tensorObj c x) y)
          (F.toPseudofunctor.compOver (passNat F (MC.assocInvApp a c x) y)
            (F.toPseudofunctor.compOver (passNat F (β.bApp (MC.tensorObj a c) x) y)
              (passNat F (MC.assocInvApp x a c) y)))))
      (omegaPsi B H x a c (F.obj y)).hom (omegaPsi A H x a c y).hom := by
  unfold passSquare passAt
  exact
  ((overCell_actBy_mapComp₃ a _ _ _).whiskerRight _).comp <|
    overCell_isoComp F (((OverCell.refl _).whiskerRight _).whiskerLeft _) <|
    overCell_isoComp F
      ((((overCell_assocUnit_at F x a (F.χApp c y)).inv
        (t := B.assocUnit x a (B.actObj c (F.obj y)))
        (s := A.assocUnit x a (A.actObj c y))).whiskerRight _).whiskerLeft _) <|
    overCell_isoComp F
      ((overCell_actInvIdNat F (β.bApp a x) c y).whiskerLeft _) <|
    overCell_isoComp F
      (((overCell_actConj F a x c y).inv.whiskerLeft _).whiskerRight _) <|
    overCell_isoComp F
      (((overCell_actByUnit F a x c y).whiskerLeft _).whiskerRight _) <|
    overCell_isoComp F
      (((overCell_actInvNat_point F (𝟙 a) (β.bApp c x) y).whiskerLeft _).whiskerRight _) <|
    overCell_isoComp F
      ((overCell_mapIso3 F y (H.hexS a c x)).inv.whiskerLeft _) <|
    OverCell.refl _

/-- **The cell of alpha induction lies over itself.** -/
theorem overCell_omegaPost (x a c : C) (y : M) :
    F.toPseudofunctor.OverCell
      (F.toPseudofunctor.compOver
        (F.toPseudofunctor.compOver (passSquare F β x (MC.tensorObj a c) y)
          (actSquare F (𝟙 x) (F.ω a c y).symm))
        (F.toPseudofunctor.compOver (liftAt F x a (F.χApp c y))
          (liftCell F (MC.tensorObj x a) c y)))
      (F.toPseudofunctor.compOver
        (F.toPseudofunctor.compOver (assocAt F a c (F.χApp x y))
          (F.toPseudofunctor.compOver (actSquare F (𝟙 a) (passSquare F β x c y))
            (passAt F β x a (F.χApp c y))))
        (F.toPseudofunctor.compOver (liftAt F x a (F.χApp c y))
          (liftCell F (MC.tensorObj x a) c y)))
      (omegaPost B H x a c (F.obj y)).hom (omegaPost A H x a c y).hom := by
  unfold passSquare passAt
  exact
  overCell_isoComp F (OverCell.refl _) <|
    overCell_isoComp F ((overCell_omegaJ F x a c y).whiskerLeft _) <|
    overCell_isoComp F (overCell_omegaSource F β x a c y) <|
    overCell_isoComp F
      (((overCell_assocUnit_at F a c (F.χApp x y))).whiskerRight _) <|
    overCell_isoComp F
      (((overCell_actConj F a c x y).inv.whiskerRight _).whiskerLeft _) <|
    overCell_isoComp F ((overCell_omegaPsi F β H x a c y).inv.whiskerLeft _) <|
    OverCell.refl _

end FarTopology.Fusion

end

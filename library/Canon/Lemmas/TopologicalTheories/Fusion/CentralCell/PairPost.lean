/-
The comparison of joining two acting objects with the commutations.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.OmegaCells
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.Cancel

/-!
# Joining two acting objects and commuting past a third

Commuting `a` past `b` and then past `d` and joining `b` with `d` agrees with joining first and
then commuting `a` past `b ⊗ d`. After two further inverse associativities and an associator the
comparison is pasted from associativity cells, the squares of the braiding and the image of the
hexagonator at `(a, b, d)`.

* `FarTopology.Fusion.joinCell`: two inverse associativities and an associator.
* `FarTopology.Fusion.hexagonJoined`, `FarTopology.Fusion.hexagonSplit`: the two ways to the
  composite of braidings.
* `FarTopology.Fusion.pairPost`: the comparison.
* `FarTopology.Fusion.hexagonJoined_eq_hexagonSplit`: the law that fixes it.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)
  {β : Braiding MC.toTensorAssociator} (H : Hexagonators β)

/-- Two inverse associativities followed by an associator, as the two nested ones. -/
def joinCell (a b d : C) (y : M) :
    actInvApp A a b (A.actObj d y) ≫ actInvApp A (MC.tensorObj a b) d y ≫
        A.actHom (MC.assocApp a b d) (𝟙 y) ≅
      A.actHom (𝟙 a) (actInvApp A b d y) ≫ actInvApp A a (MC.tensorObj b d) y :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (actConj A a b d y).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((A.freePseudofunctor y).mapUnitIso (MC.assocCounitIso a b d).symm).symm ≪≫
    ρ_ _

/-- The source of both sides: joining, then the composite of braidings. -/
abbrev hexagonSource (β : Braiding MC.toTensorAssociator) (a b d : C) (y : M) :=
  actInvApp A a b (A.actObj d y) ≫ actInvApp A (MC.tensorObj a b) d y ≫
    A.actHom (MC.tensorHom (β.bApp a b) (𝟙 d)) (𝟙 y) ≫
    A.actHom (MC.assocApp b a d) (𝟙 y) ≫
    A.actHom (MC.tensorHom (𝟙 b) (β.bApp a d)) (𝟙 y)

variable (β) in
/-- The commutation followed by joining, as joining followed by the braiding. -/
def commuteJoin (a b : C) (y : M) :
    moduleActApp A β b a y ≫ actInvApp A b a y ≅
      actInvApp A a b y ≫ A.actHom (β.bApp a b) (𝟙 y) :=
  braidCancel A β a b y

variable (β) in
/-- The same, under the action of an object. -/
def actCommuteJoin (c a b : C) (y : M) :
    A.actHom (𝟙 c) (moduleActApp A β b a y) ≫ A.actHom (𝟙 c) (actInvApp A b a y) ≅
      A.actHom (𝟙 c) (actInvApp A a b y) ≫ A.actHom (𝟙 c) (A.actHom (β.bApp a b) (𝟙 y)) :=
  (A.actBy c).mapSquare (commuteJoin A β a b y)

/-- The image of the hexagonator at `(a, b, d)`. -/
def actHexR (a b d : C) (y : M) :
    A.actHom (MC.assocApp a b d) (𝟙 y) ≫ A.actHom (β.bApp a (MC.tensorObj b d)) (𝟙 y) ≫
        A.actHom (MC.assocApp b d a) (𝟙 y) ≅
      A.actHom (MC.tensorHom (β.bApp a b) (𝟙 d)) (𝟙 y) ≫ A.actHom (MC.assocApp b a d) (𝟙 y) ≫
        A.actHom (MC.tensorHom (𝟙 b) (β.bApp a d)) (𝟙 y) :=
  mapIso3 (A.freePseudofunctor y) (H.hexR a b d)

/-- Joining first: the hexagonator turns the braidings into the one at `(a, b ⊗ d)`. -/
def hexagonJoined (a b d : C) (y : M) :
    hexagonSource A β a b d y ≅
      (A.actHom (𝟙 a) (actInvApp A b d y) ≫ moduleActApp A β (MC.tensorObj b d) a y) ≫
        actInvApp A (MC.tensorObj b d) a y ≫ A.actHom (MC.assocApp b d a) (𝟙 y) :=
  whiskerLeftIso _ (whiskerLeftIso _ (actHexR A H a b d y).symm) ≪⊗≫
    whiskerRightIso (joinCell A a b d y)
      (A.actHom (β.bApp a (MC.tensorObj b d)) (𝟙 y) ≫ A.actHom (MC.assocApp b d a) (𝟙 y)) ≪⊗≫
    whiskerLeftIso (A.actHom (𝟙 a) (actInvApp A b d y))
      (whiskerRightIso (commuteJoin A β a (MC.tensorObj b d) y).symm
        (A.actHom (MC.assocApp b d a) (𝟙 y))) ≪⊗≫ Iso.refl _

/-- Commuting twice: the two braidings are the two commutations. -/
def hexagonSplit (β : Braiding MC.toTensorAssociator) (a b d : C) (y : M) :
    hexagonSource A β a b d y ≅
      (moduleActApp A β b a (A.actObj d y) ≫ A.actHom (𝟙 b) (moduleActApp A β d a y)) ≫
        A.actHom (𝟙 b) (actInvApp A d a y) ≫ actInvApp A b (MC.tensorObj d a) y :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerLeftIso (actInvApp A a b (A.actObj d y))
        (actInvIdNat A (β.bApp a b) d y).symm)
      (A.actHom (MC.assocApp b a d) (𝟙 y) ≫
        A.actHom (MC.tensorHom (𝟙 b) (β.bApp a d)) (𝟙 y)) ≪⊗≫
    whiskerRightIso (commuteJoin A β a b (A.actObj d y)).symm
      (actInvApp A (MC.tensorObj b a) d y ≫ A.actHom (MC.assocApp b a d) (𝟙 y) ≫
        A.actHom (MC.tensorHom (𝟙 b) (β.bApp a d)) (𝟙 y)) ≪⊗≫
    whiskerLeftIso (moduleActApp A β b a (A.actObj d y))
      (whiskerRightIso (joinCell A b a d y)
        (A.actHom (MC.tensorHom (𝟙 b) (β.bApp a d)) (𝟙 y))) ≪⊗≫
    whiskerLeftIso (moduleActApp A β b a (A.actObj d y) ≫ A.actHom (𝟙 b) (actInvApp A a d y))
      (actInvMidNat A b (β.bApp a d) y).symm ≪⊗≫
    whiskerRightIso (whiskerLeftIso (moduleActApp A β b a (A.actObj d y))
        (actCommuteJoin A β b a d y).symm)
      (actInvApp A b (MC.tensorObj d a) y) ≪⊗≫ Iso.refl _

/-- **The comparison** of commuting twice and joining with joining and commuting, after two
inverse associativities and an associator. -/
def pairPost (a b d : C) (y : M) :
    ((moduleActApp A β b a (A.actObj d y) ≫ A.actHom (𝟙 b) (moduleActApp A β d a y)) ≫
          actInvApp A b d (A.actObj a y)) ≫
        actInvApp A (MC.tensorObj b d) a y ≫ A.actHom (MC.assocApp b d a) (𝟙 y) ≅
      (A.actHom (𝟙 a) (actInvApp A b d y) ≫ moduleActApp A β (MC.tensorObj b d) a y) ≫
        actInvApp A (MC.tensorObj b d) a y ≫ A.actHom (MC.assocApp b d a) (𝟙 y) :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (joinCell A b d a y) ≪≫ (hexagonSplit A β a b d y).symm ≪≫
    hexagonJoined A H a b d y

/-- A cell that lies over `pairPost` makes the two sides of the first hexagon law agree. -/
theorem hexagonJoined_eq_hexagonSplit {a b d : C} {y : M}
    (κ : (moduleActApp A β b a (A.actObj d y) ≫ A.actHom (𝟙 b) (moduleActApp A β d a y)) ≫
          actInvApp A b d (A.actObj a y) ≅
      A.actHom (𝟙 a) (actInvApp A b d y) ≫ moduleActApp A β (MC.tensorObj b d) a y)
    (hκ : whiskerRightIso κ
        (actInvApp A (MC.tensorObj b d) a y ≫ A.actHom (MC.assocApp b d a) (𝟙 y)) =
      pairPost A H a b d y) :
    hexagonJoined A H a b d y ≪≫ whiskerRightIso κ.symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (joinCell A b d a y) =
      hexagonSplit A β a b d y := by
  rw [show whiskerRightIso κ.symm
      (actInvApp A (MC.tensorObj b d) a y ≫ A.actHom (MC.assocApp b d a) (𝟙 y)) =
    (pairPost A H a b d y).symm from (Iso.ext rfl).trans (congrArg Iso.symm hκ), pairPost]
  ext
  simp [joinCell]

end FarTopology.Fusion

end

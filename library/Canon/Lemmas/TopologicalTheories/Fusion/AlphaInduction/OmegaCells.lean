/-
The cell of alpha induction for the associativity, written with the cells of an action.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Canon.HigherFusion.FusionTwo.ModuleTwoCategory
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.FreeFunctor.Cells

/-!
# The associativity cell of alpha induction in the cells of an action

For a module 2-category over a braided monoidal bicategory and an object `x` the composites
`c ▷ (x ▷ y) ⟶ x ▷ (c ▷ y)` satisfy the associativity of a module 2-functor up to a cell built
from the pentagonator, the squares of the associativity, the units and counits of the
associativity and the image of the hexagonator at `(a, c, x)`. Only such cells occur, so the cell
commutes with module 2-functors.

* `FarTopology.Fusion.actBy_mapUnitIso_eq`: units acted on by an object.
* `FarTopology.Fusion.moduleActApp`: the composite.
* `FarTopology.Fusion.actConj`: the pentagonator between inverse associativities.
* `FarTopology.Fusion.omegaPost`: the cell followed by two inverse associativities.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)

/-- The inverse associativity `a ▷ (b ▷ y) ⟶ (a ⊗ b) ▷ y`. -/
abbrev actInvApp (a b : C) (y : M) :
    A.actObj a (A.actObj b y) ⟶ A.actObj (MC.tensorObj a b) y :=
  A.assoc.inv.app ((a, b), y)

/-- The counit of the associativity at a triple. -/
abbrev actCounit (a b : C) (y : M) :
    actInvApp A a b y ≫ A.assocApp a b y ≅ 𝟙 (A.actObj a (A.actObj b y)) :=
  modAppIso A.assoc.counit ((a, b), y)

/-- The associativity at a triple as an adjunction. -/
abbrev actAdjunction (a b : C) (y : M) :
    Bicategory.Adjunction (A.assocApp a b y) (actInvApp A a b y) :=
  A.assoc.appAdjunction ((a, b), y)

/-- The pentagonator between inverse associativities. -/
def actConj (a b c : C) (y : M) :
    (A.actHom (𝟙 a) (actInvApp A b c y) ≫ actInvApp A a (MC.tensorObj b c) y) ≫
        A.actHom (MC.assocInvApp a b c) (𝟙 y) ≅
      actInvApp A a b (A.actObj c y) ≫ actInvApp A (MC.tensorObj a b) c y :=
  (conjugateIsoEquiv
    ((actAdjunction A (MC.tensorObj a b) c y).comp (actAdjunction A a b (A.actObj c y)))
    ((A.act.mapAdjunction ((MC.assocAdjunction a b c).prod (Adjunction.id y))).comp
      ((actAdjunction A a (MC.tensorObj b c) y).comp
        (A.act.mapAdjunction ((Adjunction.id a).prod (actAdjunction A b c y)))))
    (A.pentagonator a b c y)).symm

/-- An invertible 2-morphism between composites of three under a pseudofunctor. -/
def mapIso3 {B D : Type*} [Bicategory B] [Bicategory D] (G : B ⥤ᵖ D) {a b c d b' c' : B}
    {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} {f' : a ⟶ b'} {g' : b' ⟶ c'} {h' : c' ⟶ d}
    (e : f ≫ g ≫ h ≅ f' ≫ g' ≫ h') :
    G.map f ≫ G.map g ≫ G.map h ≅ G.map f' ≫ G.map g' ≫ G.map h' :=
  (G.mapComp₃ f g h).symm ≪≫ G.map₂Iso e ≪≫ G.mapComp₃ f' g' h'

/-- A unit acted on by an object as the image of a unit of the product. -/
theorem actBy_mapUnitIso_eq (X : C) {m n : M} {l : m ⟶ n} {r : n ⟶ m} (η : 𝟙 m ≅ l ≫ r) :
    (A.actBy X).mapUnitIso η =
      A.act.mapUnitIso (Iso.prod (ρ_ (𝟙 X)).symm η :
        𝟙 ((X, m) : C × M) ≅ (𝟙 X ×ₘ l : (X, m) ⟶ (X, n)) ≫ (𝟙 X ×ₘ r)) := by
  ext
  rw [ModuleTwoCategory.actBy_mapUnitIso_hom]
  simp [Pseudofunctor.mapUnitIso, ActionData.mergeRight,
    ActionData.actComp, ActionData.actHomIso, ← PrelaxFunctor.map₂_comp_assoc]
  rfl

variable {β : Braiding MC.toTensorAssociator}

variable (β) in
/-- The composite `c ▷ (x ▷ y) ⟶ x ▷ (c ▷ y)`: the action of the braiding between
associativities. -/
def moduleActApp (x c : C) (y : M) :
    A.actObj c (A.actObj x y) ⟶ A.actObj x (A.actObj c y) :=
  actInvApp A c x y ≫ A.actHom (β.bApp c x) (𝟙 y) ≫ A.assocApp x c y

/-- The associativity cancelled against its inverse under the action of an object. -/
def actByUnit (a b c : C) (y : M) :
    A.actHom (𝟙 a) (A.assocApp b c y) ≫ A.actHom (𝟙 a) (actInvApp A b c y) ≅
      𝟙 (A.actObj a (A.actObj (MC.tensorObj b c) y)) :=
  ((A.actBy a).mapUnitIso (A.assocUnit b c y)).symm

/-- The associativity cancelled against its inverse. -/
def actCancel (b c : C) (y : M) :
    A.assocApp b c y ≫ actInvApp A b c y ≅ 𝟙 (A.actObj (MC.tensorObj b c) y) :=
  (A.assocUnit b c y).symm

variable (β) in
/-- The action on the composite, as three factors. -/
def actBySplit (a x c : C) (y : M) :
    A.actHom (𝟙 a) (moduleActApp A β x c y) ≅
      A.actHom (𝟙 a) (actInvApp A c x y) ≫ A.actHom (𝟙 a) (A.actHom (β.bApp c x) (𝟙 y)) ≫
        A.actHom (𝟙 a) (A.assocApp x c y) :=
  (A.actBy a).mapComp₃ (actInvApp A c x y) (A.actHom (β.bApp c x) (𝟙 y)) (A.assocApp x c y)

variable (β) in
/-- The composite as its three factors. -/
def openApp (x c : C) (y : M) :
    moduleActApp A β x c y ≅
      actInvApp A c x y ≫ A.actHom (β.bApp c x) (𝟙 y) ≫ A.assocApp x c y :=
  Iso.refl _

/-- The square of the inverse associativity at a 1-morphism and two identities, the identity of
the acted object being read as the action of identities. -/
def actInvIdNat {a a' : C} (g : a ⟶ a') (c : C) (y : M) :
    A.actHom g (𝟙 (A.actObj c y)) ≫ actInvApp A a' c y ≅
      actInvApp A a c y ≫ A.actHom (MC.tensorHom g (𝟙 c)) (𝟙 y) :=
  whiskerRightIso (A.actHomIso (Iso.refl g) (A.actIdIso c y).symm) _ ≪≫
    A.assoc.inv.naturality ((g ×ₘ 𝟙 c) ×ₘ 𝟙 y)

/-- The square of the inverse associativity at an identity, a 1-morphism and an identity. -/
def actInvMidNat (a : C) {c c' : C} (g : c ⟶ c') (y : M) :
    A.actHom (𝟙 a) (A.actHom g (𝟙 y)) ≫ actInvApp A a c' y ≅
      actInvApp A a c y ≫ A.actHom (MC.tensorHom (𝟙 a) g) (𝟙 y) :=
  A.assoc.inv.naturality ((𝟙 a ×ₘ g) ×ₘ 𝟙 y)

variable (H : Hexagonators β)

/-- The image of the hexagonator at `(a, c, x)`. -/
def actHexS (a c x : C) (y : M) :
    A.actHom (MC.assocInvApp a c x) (𝟙 y) ≫
        A.actHom (β.bApp (MC.tensorObj a c) x) (𝟙 y) ≫
        A.actHom (MC.assocInvApp x a c) (𝟙 y) ≅
      A.actHom (MC.tensorHom (𝟙 a) (β.bApp c x)) (𝟙 y) ≫
        A.actHom (MC.assocInvApp a x c) (𝟙 y) ≫
        A.actHom (MC.tensorHom (β.bApp a x) (𝟙 c)) (𝟙 y) :=
  mapIso3 (A.freePseudofunctor y) (H.hexS a c x)

variable (β) in
/-- The inverse associativities at `(x, a, c, y)` cancelled against the associativity acted on
by `x`. -/
def omegaJ (x a c : C) (y : M) :
    A.actHom (𝟙 x) (A.assocApp a c y) ≫
        actInvApp A x a (A.actObj c y) ≫ actInvApp A (MC.tensorObj x a) c y ≅
      actInvApp A x (MC.tensorObj a c) y ≫ A.actHom (MC.assocInvApp x a c) (𝟙 y) :=
  whiskerLeftIso _ ((actConj A x a c y).symm ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (actByUnit A x a c y) _ ≪≫ λ_ _

variable (β) in
/-- The composite followed by inverse associativities, with the cancelling pair removed. -/
def omegaSource (x a c : C) (y : M) :
    moduleActApp A β x (MC.tensorObj a c) y ≫ actInvApp A x (MC.tensorObj a c) y ≫
        A.actHom (MC.assocInvApp x a c) (𝟙 y) ≅
      (actInvApp A (MC.tensorObj a c) x y ≫
          A.actHom (β.bApp (MC.tensorObj a c) x) (𝟙 y)) ≫
        A.actHom (MC.assocInvApp x a c) (𝟙 y) :=
  whiskerRightIso (openApp A β x (MC.tensorObj a c) y) _ ≪⊗≫
    whiskerRightIso (whiskerLeftIso
      (actInvApp A (MC.tensorObj a c) x y ≫ A.actHom (β.bApp (MC.tensorObj a c) x) (𝟙 y))
      (actCancel A x (MC.tensorObj a c) y)) (A.actHom (MC.assocInvApp x a c) (𝟙 y)) ≪⊗≫ Iso.refl _

/-- The path that both sides of the shuffle reach. -/
abbrev omegaMid (β : Braiding MC.toTensorAssociator) (x a c : C) (y : M) :=
  A.actHom (𝟙 a) (actInvApp A c x y) ≫ actInvApp A a (MC.tensorObj c x) y ≫
    A.actHom (MC.assocInvApp a c x) (𝟙 y) ≫
    A.actHom (β.bApp (MC.tensorObj a c) x) (𝟙 y) ≫ A.actHom (MC.assocInvApp x a c) (𝟙 y)

/-- The two composites through `x ▷ -` rewritten by the hexagonator at `(a, c, x)`. -/
def omegaPsi (x a c : C) (y : M) :
    A.actHom (𝟙 a) (moduleActApp A β x c y) ≫ moduleActApp A β x a (A.actObj c y) ≫
        actInvApp A x a (A.actObj c y) ≫ actInvApp A (MC.tensorObj x a) c y ≅
      omegaMid A β x a c y :=
  whiskerRightIso (actBySplit A β a x c y)
      (moduleActApp A β x a (A.actObj c y) ≫ actInvApp A x a (A.actObj c y) ≫
        actInvApp A (MC.tensorObj x a) c y) ≪≫
    whiskerLeftIso _ (whiskerRightIso (openApp A β x a (A.actObj c y)) _) ≪⊗≫
    whiskerLeftIso (A.actHom (𝟙 a) (actInvApp A c x y) ≫
        A.actHom (𝟙 a) (A.actHom (β.bApp c x) (𝟙 y)) ≫ A.actHom (𝟙 a) (A.assocApp x c y) ≫
        actInvApp A a x (A.actObj c y) ≫ A.actHom (β.bApp a x) (𝟙 (A.actObj c y)))
      (whiskerRightIso (actCancel A x a (A.actObj c y))
        (actInvApp A (MC.tensorObj x a) c y)) ≪⊗≫
    whiskerLeftIso (A.actHom (𝟙 a) (actInvApp A c x y) ≫
        A.actHom (𝟙 a) (A.actHom (β.bApp c x) (𝟙 y)) ≫ A.actHom (𝟙 a) (A.assocApp x c y) ≫
        actInvApp A a x (A.actObj c y))
      (actInvIdNat A (β.bApp a x) c y) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (A.actHom (𝟙 a) (actInvApp A c x y) ≫
        A.actHom (𝟙 a) (A.actHom (β.bApp c x) (𝟙 y)) ≫ A.actHom (𝟙 a) (A.assocApp x c y))
      (actConj A a x c y).symm) (A.actHom (MC.tensorHom (β.bApp a x) (𝟙 c)) (𝟙 y)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (A.actHom (𝟙 a) (actInvApp A c x y) ≫
        A.actHom (𝟙 a) (A.actHom (β.bApp c x) (𝟙 y)))
      (actByUnit A a x c y))
      (actInvApp A a (MC.tensorObj x c) y ≫ A.actHom (MC.assocInvApp a x c) (𝟙 y) ≫
        A.actHom (MC.tensorHom (β.bApp a x) (𝟙 c)) (𝟙 y)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (A.actHom (𝟙 a) (actInvApp A c x y))
      (actInvMidNat A a (β.bApp c x) y))
      (A.actHom (MC.assocInvApp a x c) (𝟙 y) ≫
        A.actHom (MC.tensorHom (β.bApp a x) (𝟙 c)) (𝟙 y)) ≪⊗≫
    whiskerLeftIso (A.actHom (𝟙 a) (actInvApp A c x y) ≫ actInvApp A a (MC.tensorObj c x) y)
      (actHexS A H a c x y).symm ≪⊗≫
    Iso.refl _

/-- The associativity cell of alpha induction followed by two inverse associativities. -/
def omegaPost (x a c : C) (y : M) :
    (moduleActApp A β x (MC.tensorObj a c) y ≫ A.actHom (𝟙 x) (A.assocApp a c y)) ≫
        actInvApp A x a (A.actObj c y) ≫ actInvApp A (MC.tensorObj x a) c y ≅
      (A.assocApp a c (A.actObj x y) ≫ A.actHom (𝟙 a) (moduleActApp A β x c y) ≫
          moduleActApp A β x a (A.actObj c y)) ≫
        actInvApp A x a (A.actObj c y) ≫ actInvApp A (MC.tensorObj x a) c y :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (moduleActApp A β x (MC.tensorObj a c) y) (omegaJ A x a c y) ≪⊗≫
    omegaSource A β x a c y ≪⊗≫
    whiskerRightIso (actCancel A a c (A.actObj x y)).symm
      ((actInvApp A (MC.tensorObj a c) x y ≫
          A.actHom (β.bApp (MC.tensorObj a c) x) (𝟙 y)) ≫
        A.actHom (MC.assocInvApp x a c) (𝟙 y)) ≪⊗≫
    whiskerLeftIso (A.assocApp a c (A.actObj x y))
      (whiskerRightIso (actConj A a c x y).symm
        (A.actHom (β.bApp (MC.tensorObj a c) x) (𝟙 y) ≫
          A.actHom (MC.assocInvApp x a c) (𝟙 y))) ≪⊗≫
    whiskerLeftIso (A.assocApp a c (A.actObj x y)) (omegaPsi A H x a c y).symm ≪⊗≫
    Iso.refl _

end FarTopology.Fusion

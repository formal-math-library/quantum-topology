/-
The monoidal functor that an action commuting with the tensor product defines.
-/
import Canon.Lemmas.Published5.UnitCoherence
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# Actions that commute with the tensor product

Let `C` act on the left on the underlying category of a monoidal category `D`, with coherent
isomorphisms `(c ⊙ X) ⊗ Y ≅ c ⊙ (X ⊗ Y)`. Then the action on the unit of `D` is a monoidal functor.

* `Published5.CommutingAction C D`: the isomorphisms.
* `Published5.CommutingAction.monoidal`: `c ↦ c ⊙ 𝟙` is monoidal.
-/

namespace Published5

open CategoryTheory MonoidalCategory MonoidalLeftAction

variable (C D : Type*) [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
  [MonoidalLeftAction C D]

/-- Isomorphisms `(c ⊙ X) ⊗ Y ≅ c ⊙ (X ⊗ Y)`, natural and coherent for the associators and the unit
of the action. -/
structure CommutingAction where
  /-- The isomorphisms. -/
  iso (c : C) (X Y : D) : (c ⊙ₗ X) ⊗ Y ≅ c ⊙ₗ (X ⊗ Y)
  /-- They are natural in the acting object. -/
  iso_left {c c' : C} (f : c ⟶ c') (X Y : D) :
    (f ⊵ₗ X) ▷ Y ≫ (iso c' X Y).hom = (iso c X Y).hom ≫ f ⊵ₗ (X ⊗ Y)
  /-- They are natural in the second object. -/
  iso_middle (c : C) {X X' : D} (f : X ⟶ X') (Y : D) :
    (c ⊴ₗ f) ▷ Y ≫ (iso c X' Y).hom = (iso c X Y).hom ≫ c ⊴ₗ (f ▷ Y)
  /-- They are natural in the third object. -/
  iso_right (c : C) (X : D) {Y Y' : D} (f : Y ⟶ Y') :
    (c ⊙ₗ X) ◁ f ≫ (iso c X Y').hom = (iso c X Y).hom ≫ c ⊴ₗ (X ◁ f)
  /-- They are coherent for the associator of the action. -/
  assoc_left (c d : C) (X Y : D) :
    (αₗ c d X).hom ▷ Y ≫ (iso c (d ⊙ₗ X) Y).hom ≫ c ⊴ₗ (iso d X Y).hom =
      (iso (c ⊗ d) X Y).hom ≫ (αₗ c d (X ⊗ Y)).hom
  /-- They are coherent for the associator of `D`. -/
  assoc_right (c : C) (X Y Z : D) :
    (iso c X Y).hom ▷ Z ≫ (iso c (X ⊗ Y) Z).hom ≫ c ⊴ₗ (α_ X Y Z).hom =
      (α_ (c ⊙ₗ X) Y Z).hom ≫ (iso c X (Y ⊗ Z)).hom
  /-- They are coherent for the unit of the action. -/
  unit (X Y : D) : (iso (𝟙_ C) X Y).hom ≫ (λₗ (X ⊗ Y)).hom = (λₗ X).hom ▷ Y

namespace CommutingAction

variable {C D} (t : CommutingAction C D)

attribute [reassoc] iso_left iso_middle iso_right assoc_left assoc_right unit

/-- The action on the unit, followed by multiplication, is the action. -/
def actIso (c : C) (X : D) : (c ⊙ₗ 𝟙_ D) ⊗ X ≅ c ⊙ₗ X :=
  t.iso c (𝟙_ D) X ≪≫ ((curriedAction C D).obj c).mapIso (λ_ X)

theorem actIso_hom (c : C) (X : D) :
    (t.actIso c X).hom = (t.iso c (𝟙_ D) X).hom ≫ c ⊴ₗ (λ_ X).hom :=
  rfl

@[reassoc]
theorem actIso_left {c c' : C} (f : c ⟶ c') (X : D) :
    (f ⊵ₗ 𝟙_ D) ▷ X ≫ (t.actIso c' X).hom = (t.actIso c X).hom ≫ f ⊵ₗ X := by
  rw [actIso_hom, actIso_hom, iso_left_assoc, Category.assoc, action_exchange]

@[reassoc]
theorem actIso_right (c : C) {X X' : D} (f : X ⟶ X') :
    (c ⊙ₗ 𝟙_ D) ◁ f ≫ (t.actIso c X').hom = (t.actIso c X).hom ≫ c ⊴ₗ f := by
  rw [actIso_hom, actIso_hom, iso_right_assoc, Category.assoc, ← actionHomRight_comp,
    leftUnitor_naturality, actionHomRight_comp]

@[reassoc]
theorem actIso_tensor (c : C) (X Y : D) :
    (t.actIso c X).hom ▷ Y ≫ (t.iso c X Y).hom =
      (α_ (c ⊙ₗ 𝟙_ D) X Y).hom ≫ (t.actIso c (X ⊗ Y)).hom := by
  rw [actIso_hom, actIso_hom, comp_whiskerRight, Category.assoc, iso_middle, ← assoc_right_assoc,
    ← actionHomRight_comp, leftUnitor_tensor_hom, Iso.hom_inv_id_assoc]

@[reassoc]
theorem actIso_comp (c d : C) (X : D) :
    (t.actIso (c ⊗ d) X).hom ≫ (αₗ c d X).hom =
      (αₗ c d (𝟙_ D)).hom ▷ X ≫ (t.iso c (d ⊙ₗ 𝟙_ D) X).hom ≫ c ⊴ₗ (t.actIso d X).hom := by
  rw [actIso_hom, actIso_hom, actionHomRight_comp, assoc_left_assoc, Category.assoc]
  rw [tensor_actionHomRight, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The multiplicativity of the action on the unit. -/
def tensorator (c d : C) : (c ⊙ₗ 𝟙_ D) ⊗ (d ⊙ₗ 𝟙_ D) ≅ (c ⊗ d) ⊙ₗ 𝟙_ D :=
  t.actIso c (d ⊙ₗ 𝟙_ D) ≪≫ (αₗ c d (𝟙_ D)).symm

@[reassoc]
theorem tensorator_hom_comp (c d : C) :
    (t.tensorator c d).hom ≫ (αₗ c d (𝟙_ D)).hom = (t.actIso c (d ⊙ₗ 𝟙_ D)).hom := by
  rw [tensorator, Iso.trans_hom, Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id]

theorem tensorator_assoc (c d e : C) :
    (t.tensorator c d).hom ▷ (e ⊙ₗ 𝟙_ D) ≫ (t.tensorator (c ⊗ d) e).hom ≫
        (α_ c d e).hom ⊵ₗ 𝟙_ D =
      (α_ (c ⊙ₗ 𝟙_ D) (d ⊙ₗ 𝟙_ D) (e ⊙ₗ 𝟙_ D)).hom ≫
        (c ⊙ₗ 𝟙_ D) ◁ (t.tensorator d e).hom ≫ (t.tensorator c (d ⊗ e)).hom := by
  rw [← cancel_mono (αₗ c (d ⊗ e) (𝟙_ D)).hom, ← cancel_mono (c ⊴ₗ (αₗ d e (𝟙_ D)).hom)]
  simp only [Category.assoc, associator_actionHom]
  rw [tensorator_hom_comp_assoc, actIso_comp, ← comp_whiskerRight_assoc, tensorator_hom_comp,
    tensorator_hom_comp_assoc, actIso_tensor_assoc, ← actIso_right, ← actIso_right,
    ← whiskerLeft_comp_assoc, tensorator_hom_comp]

/-- The action on the unit, with its multiplicativity. -/
def unitalTensorator : UnitalTensorator ((curriedAction C D).flip.obj (𝟙_ D)) where
  ε := (λₗ (𝟙_ D)).symm
  μ := t.tensorator
  μ_natural_left {c c'} f d := by
    change (f ⊵ₗ 𝟙_ D) ▷ (d ⊙ₗ 𝟙_ D) ≫ (t.tensorator c' d).hom =
      (t.tensorator c d).hom ≫ (f ▷ d) ⊵ₗ 𝟙_ D
    rw [whiskerRight_actionHomLeft, tensorator_hom_comp_assoc, ← actIso_left_assoc]
    rfl
  μ_natural_right c {d d'} f := by
    change (c ⊙ₗ 𝟙_ D) ◁ (f ⊵ₗ 𝟙_ D) ≫ (t.tensorator c d').hom =
      (t.tensorator c d).hom ≫ (c ◁ f) ⊵ₗ 𝟙_ D
    rw [whiskerLeft_actionHomLeft, tensorator_hom_comp_assoc, ← actIso_right_assoc]
    rfl
  associativity := t.tensorator_assoc
  unit := by
    change (λₗ (𝟙_ D)).inv ▷ 𝟙_ D ≫ (𝟙_ C ⊙ₗ 𝟙_ D) ◁ (λₗ (𝟙_ D)).inv ≫
      (t.tensorator (𝟙_ C) (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom ⊵ₗ 𝟙_ D =
        (λ_ (𝟙_ D)).hom ≫ (λₗ (𝟙_ D)).inv
    rw [leftUnitor_actionHom, tensorator_hom_comp_assoc, actIso_right_assoc,
      ← actionUnitIso_hom_naturality, ← cancel_mono (λₗ (𝟙_ D)).hom, actIso_hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← actionUnitIso_hom_naturality, unit_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
      id_whiskerRight, Category.id_comp]

end CommutingAction

end Published5

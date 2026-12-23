import Canon.Lemmas.TensorCat.ComponentFusion
import Canon.Lemmas.TensorCat.PointedSkelPivotal
import Canon.Lemmas.TensorCat.VecTrace
import Canon.TensorCat.Pivotal
import Mathlib.Algebra.Group.Int.Units

/-!
# The pivotal structure of a component

The duals of the objects of a diagonal component of a pivotal category, taken in the category,
lie in the component, and the pivotal isomorphisms make it pivotal.
-/

universe v u

namespace TensorCat.ComponentPivotalModels

open CategoryTheory MonoidalCategory PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {U : C} (R : Retract U (𝟙_ C))

/-- The component of the retract `R`. -/
abbrev Component : Type u := (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory

/-- The duals of a component are those of the category. -/
@[instance_reducible]
def componentRightRigid : RightRigidCategory (Component R) where
  rightDual X :=
    { rightDual := ⟨X.objᘁ, componentSubcategory_of_exactPairing_left X.obj X.objᘁ X.property⟩
      exact := componentExactPairing R X
        ⟨X.objᘁ, componentSubcategory_of_exactPairing_left X.obj X.objᘁ X.property⟩ }

attribute [local instance] componentRightRigid

omit [RightRigidCategory C] in
@[reassoc]
theorem whiskerRight_r_i (Y : Component R) : R.r ▷ Y.obj ≫ R.i ▷ Y.obj = 𝟙 _ := by
  rw [← comp_whiskerRight]; exact Y.property.1

omit [RightRigidCategory C] in
@[reassoc]
theorem whiskerLeft_r_i (Y : Component R) : Y.obj ◁ R.r ≫ Y.obj ◁ R.i = 𝟙 _ := by
  rw [← MonoidalCategory.whiskerLeft_comp]; exact Y.property.2

/-- The dual of a morphism of the component is its dual in the category. -/
theorem mate_hom {X Y : Component R} (f : X ⟶ Y) :
    (rightAdjointMate f).hom = rightAdjointMate f.hom := by
  dsimp only [rightAdjointMate]
  change ((ρ_ (Yᘁ : Component R).obj).inv ≫ (Yᘁ : Component R).obj ◁ R.r) ≫
      (Y.objᘁ : C) ◁ (R.i ≫ η_ X.obj (X.objᘁ : C)) ≫ (Y.objᘁ : C) ◁ f.hom ▷ (X.objᘁ : C) ≫
        (α_ (Y.objᘁ : C) Y.obj (X.objᘁ : C)).inv ≫
          (ε_ Y.obj (Y.objᘁ : C) ≫ R.r) ▷ (X.objᘁ : C) ≫
            (R.i ▷ (Xᘁ : Component R).obj ≫ (λ_ (Xᘁ : Component R).obj).hom) = _
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  erw [whiskerLeft_r_i_assoc R (Yᘁ : Component R), whiskerRight_r_i_assoc R (Xᘁ : Component R)]
  rfl

/-- The evaluation of a tensor product of duals in the component is that of the category,
followed by the retraction. -/
theorem tensor_evaluation_hom (X Y : Component R) :
    (ε_ (X ⊗ Y) ((Yᘁ : Component R) ⊗ (Xᘁ : Component R))).hom =
      ε_ (X.obj ⊗ Y.obj) ((Y.objᘁ : C) ⊗ (X.objᘁ : C)) ≫ R.r := by
  rw [tensor_evaluation_eq (C := Component R), tensor_evaluation_eq (C := C)]
  change (α_ (Y.objᘁ : C) (X.objᘁ : C) (X.obj ⊗ Y.obj)).hom ≫
      (Y.objᘁ : C) ◁ (α_ (X.objᘁ : C) X.obj Y.obj).inv ≫
        (Y.objᘁ : C) ◁ ((ε_ X.obj (X.objᘁ : C) ≫ R.r) ▷ Y.obj) ≫
          (Y.objᘁ : C) ◁ (R.i ▷ Y.obj ≫ (λ_ Y.obj).hom) ≫ ε_ Y.obj (Y.objᘁ : C) ≫ R.r = _
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc ((Y.objᘁ : C)) ((ε_ X.obj _ ≫ R.r) ▷ Y.obj),
    comp_whiskerRight, Category.assoc, whiskerRight_r_i_assoc R Y,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The comparison of duals of a tensor product is that of the category. -/
theorem rightDualTensorIso_inv_hom (X Y : Component R) :
    (rightDualTensorIso X Y).inv.hom = (rightDualTensorIso X.obj Y.obj).inv := by
  rw [rightDualTensorIso_inv_eq (C := Component R), rightDualTensorIso_inv_eq (C := C)]
  change ((ρ_ ((Y.objᘁ : C) ⊗ (X.objᘁ : C))).inv ≫ ((Y.objᘁ : C) ⊗ (X.objᘁ : C)) ◁ R.r) ≫
      ((Y.objᘁ : C) ⊗ (X.objᘁ : C)) ◁ (R.i ≫ η_ (X.obj ⊗ Y.obj) ((X.obj ⊗ Y.obj)ᘁ : C)) ≫
        (α_ ((Y.objᘁ : C) ⊗ (X.objᘁ : C)) (X.obj ⊗ Y.obj) ((X.obj ⊗ Y.obj)ᘁ : C)).inv ≫
          (ε_ (X ⊗ Y) ((Yᘁ : Component R) ⊗ (Xᘁ : Component R))).hom ▷
              ((X.obj ⊗ Y.obj)ᘁ : C) ≫
            (R.i ▷ ((X ⊗ Y)ᘁ : Component R).obj ≫ (λ_ ((X ⊗ Y)ᘁ : Component R).obj).hom) = _
  rw [tensor_evaluation_hom]
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  erw [whiskerLeft_r_i_assoc R ((Yᘁ : Component R) ⊗ (Xᘁ : Component R)),
    whiskerRight_r_i_assoc R ((X ⊗ Y)ᘁ : Component R)]
  rfl

theorem rightDualTensorIso_hom_hom (X Y : Component R) :
    (rightDualTensorIso X Y).hom.hom = (rightDualTensorIso X.obj Y.obj).hom := by
  have h := congrArg InducedCategory.Hom.hom (rightDualTensorIso X Y).hom_inv_id
  change (rightDualTensorIso X Y).hom.hom ≫ (rightDualTensorIso X Y).inv.hom = 𝟙 _ at h
  rw [rightDualTensorIso_inv_hom] at h
  exact (Iso.comp_inv_eq_id _).1 h

omit [RightRigidCategory C] in
/-- A morphism into a dual is determined by the evaluation that it gives. -/
theorem eq_of_whiskerRight_evaluation {A B B' : C} [ExactPairing B B'] {f g : A ⟶ B'}
    (h : f ▷ B ≫ ε_ B B' = g ▷ B ≫ ε_ B B') : f = g := by
  have key : ∀ f : A ⟶ B', (ρ_ A).inv ≫ A ◁ η_ B B' ≫ (α_ A B B').inv ≫
      (f ▷ B ≫ ε_ B B') ▷ B' ≫ (λ_ B').hom = f := fun f => by
    rw [comp_whiskerRight, Category.assoc, ← associator_inv_naturality_left_assoc,
      whisker_exchange_assoc, ExactPairing.coevaluation_evaluation_assoc]
    simp
  exact ((key f).symm.trans (congrArg (fun t => (ρ_ A).inv ≫ A ◁ η_ B B' ≫ (α_ A B B').inv ≫
    t ▷ B' ≫ (λ_ B').hom) h)).trans (key g)

variable [PivotalCategoryB C]

/-- The pivotal structure of the component that the category gives. -/
@[instance_reducible]
def componentPivotal : PivotalCategoryB (Component R) where
  pivotalIso X := ObjectProperty.isoMk _ (pivotalIso X.obj)
  pivotalIso_naturality {X Y} f := by
    apply ObjectProperty.hom_ext
    change f.hom ≫ (pivotalIso Y.obj).hom =
      (pivotalIso X.obj).hom ≫ (rightAdjointMate (rightAdjointMate f)).hom
    rw [mate_hom, mate_hom]
    exact pivotalIso_naturality f.hom
  pivotalIso_tensor X Y := by
    apply ObjectProperty.hom_ext
    change (pivotalIso (X.obj ⊗ Y.obj)).hom ≫
        (rightAdjointMate (rightDualTensorIso X Y).inv).hom ≫
          (rightDualTensorIso (Yᘁ : Component R) (Xᘁ : Component R)).hom.hom =
      (pivotalIso X.obj).hom ⊗ₘ (pivotalIso Y.obj).hom
    rw [mate_hom, rightDualTensorIso_inv_hom, rightDualTensorIso_hom_hom]
    exact pivotalIso_tensor X.obj Y.obj

omit [PivotalCategoryB C] in
/-- The evaluation of an object of the component is unchanged by the idempotent. -/
theorem evaluation_comp_r_i (X : Component R) :
    ε_ X.obj (X.objᘁ : C) ≫ R.r ≫ R.i = ε_ X.obj (X.objᘁ : C) := by
  have h := ((Xᘁ : Component R) ⊗ X).property.1
  have n := (whisker_exchange (R.r ≫ R.i) (ε_ X.obj (X.objᘁ : C))).symm
  change (R.r ≫ R.i) ▷ ((X.objᘁ : C) ⊗ X.obj) = 𝟙 _ at h
  rw [h, Category.id_comp, id_whiskerLeft] at n
  have := congrArg (fun g => (λ_ ((X.objᘁ : C) ⊗ X.obj)).inv ≫ g ≫ (ρ_ (𝟙_ C)).hom) n
  simpa [unitors_equal, unitors_inv_equal] using this.symm

/-! ### The signs -/

/-- The pointed category of the signs over `ℚ`. -/
abbrev Signs : Type := PointedSkel ℚ ℤˣ

/-- The odd object. -/
abbrev odd : Signs := ⟨-1⟩

/-- The sign as a rational unit. -/
def signChar : ℤˣ →* ℚˣ :=
  Units.map (Int.castRingHom ℚ).toMonoidHom

/-- The whole unit as a retract of itself. -/
abbrev wholeRetract : Retract (𝟙_ Signs) (𝟙_ Signs) :=
  Retract.refl _

/-- An object of the component of the whole unit. -/
abbrev lift (X : Signs) : Component wholeRetract :=
  ⟨X, by simp [componentSubcategory]⟩

/-- The pivotal structure on the component of the whole unit of the trivial character. -/
@[instance_reducible]
def trivialPivotal :
    @PivotalCategoryB (Component wholeRetract) _ _ (componentRightRigid wholeRetract) :=
  @componentPivotal Signs _ _ _ _ wholeRetract (PointedSkel.charPivotal 1)

end TensorCat.ComponentPivotalModels

import Canon.Other.Proofs.Category.LinearExtension.Linear
import Canon.Other.Proofs.Category.Ribbon
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The linear extension of a monoidal category

Tensor products of formal combinations are bilinear, so that the linear extension inherits a
monoidal, braided, right rigid or ribbon structure.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u r

namespace LinearExtension

noncomputable section

variable {R : Type r} [CommRing R] {C : Type u} [Category.{v} C]

variable [MonoidalCategory C]

instance instMonoidalCategoryStruct :
    MonoidalCategoryStruct (LinearExtension R C) where
  tensorObj X Y := ⟨X.obj ⊗ Y.obj⟩
  whiskerLeft X _ _ f := f.mapDomain fun g => X.obj ◁ g
  whiskerRight f Z := f.mapDomain fun g => g ▷ Z.obj
  tensorUnit := ⟨𝟙_ C⟩
  associator X Y Z := isoOfIso (α_ X.obj Y.obj Z.obj)
  leftUnitor X := isoOfIso (λ_ X.obj)
  rightUnitor X := isoOfIso (ρ_ X.obj)

@[simp]
lemma tensor_obj (X Y : LinearExtension R C) : (X ⊗ Y).obj = X.obj ⊗ Y.obj := rfl

@[simp]
lemma tensorUnit_obj : (𝟙_ (LinearExtension R C)).obj = 𝟙_ C := rfl

@[simp]
lemma associator_eq (X Y Z : LinearExtension R C) :
    α_ X Y Z = isoOfIso (α_ X.obj Y.obj Z.obj) := rfl

@[simp]
lemma leftUnitor_eq (X : LinearExtension R C) : λ_ X = isoOfIso (λ_ X.obj) := rfl

@[simp]
lemma rightUnitor_eq (X : LinearExtension R C) : ρ_ X = isoOfIso (ρ_ X.obj) := rfl

lemma whiskerLeft_ofHom (X : LinearExtension R C) {Y Z : LinearExtension R C}
    (f : Y.obj ⟶ Z.obj) : X ◁ (ofHom f : Y ⟶ Z) = ofHom (X.obj ◁ f) :=
  Finsupp.mapDomain_single

lemma ofHom_whiskerRight {X Y : LinearExtension R C} (f : X.obj ⟶ Y.obj)
    (Z : LinearExtension R C) : (ofHom f : X ⟶ Y) ▷ Z = ofHom (f ▷ Z.obj) :=
  Finsupp.mapDomain_single

lemma whiskerLeft_add' (X : LinearExtension R C) {Y Z : LinearExtension R C} (f g : Y ⟶ Z) :
    X ◁ (f + g) = X ◁ f + X ◁ g := Finsupp.mapDomain_add

lemma whiskerLeft_smul' (X : LinearExtension R C) {Y Z : LinearExtension R C} (r : R)
    (f : Y ⟶ Z) : X ◁ (r • f) = r • X ◁ f := Finsupp.mapDomain_smul r f

lemma add_whiskerRight' {X Y : LinearExtension R C} (f g : X ⟶ Y) (Z : LinearExtension R C) :
    (f + g) ▷ Z = f ▷ Z + g ▷ Z := Finsupp.mapDomain_add

lemma smul_whiskerRight' {X Y : LinearExtension R C} (r : R) (f : X ⟶ Y)
    (Z : LinearExtension R C) : (r • f) ▷ Z = r • f ▷ Z :=
  Finsupp.mapDomain_smul r f

lemma whiskerLeft_zero' (X : LinearExtension R C) {Y Z : LinearExtension R C} :
    X ◁ (0 : Y ⟶ Z) = 0 := Finsupp.mapDomain_zero

lemma zero_whiskerRight' {X Y : LinearExtension R C} (Z : LinearExtension R C) :
    (0 : X ⟶ Y) ▷ Z = 0 := Finsupp.mapDomain_zero

lemma whiskerLeft_comp' (W : LinearExtension R C) {X Y Z : LinearExtension R C} (f : X ⟶ Y)
    (g : Y ⟶ Z) : W ◁ (f ≫ g) = W ◁ f ≫ W ◁ g := by
  induction f using hom_induction with
  | zero => simp [whiskerLeft_zero']
  | add f f' hf hf' => simp [whiskerLeft_add', hf, hf']
  | smul r f =>
    induction g using hom_induction with
    | zero => simp [whiskerLeft_zero']
    | add g g' hg hg' => rw [Preadditive.comp_add, whiskerLeft_add', hg, hg', whiskerLeft_add',
        Preadditive.comp_add]
    | smul s g => simp [← ofHom_comp, whiskerLeft_ofHom, whiskerLeft_smul']

lemma comp_whiskerRight' {X Y Z : LinearExtension R C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (W : LinearExtension R C) : (f ≫ g) ▷ W = f ▷ W ≫ g ▷ W := by
  induction f using hom_induction with
  | zero => simp [zero_whiskerRight']
  | add f f' hf hf' => simp [add_whiskerRight', hf, hf']
  | smul r f =>
    induction g using hom_induction with
    | zero => simp [zero_whiskerRight']
    | add g g' hg hg' => rw [Preadditive.comp_add, add_whiskerRight', hg, hg', add_whiskerRight',
        Preadditive.comp_add]
    | smul s g => simp [← ofHom_comp, ofHom_whiskerRight, smul_whiskerRight']

lemma whisker_exchange' {W X Y Z : LinearExtension R C} (f : W ⟶ X) (g : Y ⟶ Z) :
    W ◁ g ≫ f ▷ Z = f ▷ Y ≫ X ◁ g := by
  induction f using hom_induction with
  | zero => simp [zero_whiskerRight']
  | add f f' hf hf' => simp [add_whiskerRight', hf, hf']
  | smul r f =>
    induction g using hom_induction with
    | zero => simp [whiskerLeft_zero']
    | add g g' hg hg' => simp [whiskerLeft_add', hg, hg']
    | smul s g =>
      simp [← ofHom_comp, whiskerLeft_ofHom, ofHom_whiskerRight, whiskerLeft_smul',
        smul_whiskerRight', whisker_exchange, smul_comm s r]

lemma tensorHom_eq {W X Y Z : LinearExtension R C} (f : W ⟶ X) (g : Y ⟶ Z) :
    f ⊗ₘ g = f ▷ Y ≫ X ◁ g := rfl

instance instMonoidalCategory : MonoidalCategory (LinearExtension R C) where
  tensorHom_def _ _ := rfl
  id_tensorHom_id X Y := by
    rw [tensorHom_eq, ← ofHom_id X, ← ofHom_id Y, ofHom_whiskerRight, whiskerLeft_ofHom,
      ← ofHom_comp]
    exact (congrArg ofHom (by simp)).trans (ofHom_id (X ⊗ Y))
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    simp only [tensorHom_eq, comp_whiskerRight', whiskerLeft_comp', Category.assoc]
    rw [← Category.assoc, ← Category.assoc]
    slice_lhs 2 3 => rw [whisker_exchange']
    simp only [Category.assoc]
  whiskerLeft_id X Y := by
    rw [← ofHom_id Y, whiskerLeft_ofHom]
    exact (congrArg ofHom (by simp)).trans (ofHom_id (X ⊗ Y))
  id_whiskerRight X Y := by
    rw [← ofHom_id X, ofHom_whiskerRight]
    exact (congrArg ofHom (by simp)).trans (ofHom_id (X ⊗ Y))
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f g h := by
    induction f using hom_induction with
    | zero => simp [tensorHom_eq, zero_whiskerRight']
    | add f f' hf hf' =>
      simp only [tensorHom_eq, add_whiskerRight', Preadditive.add_comp, Preadditive.comp_add]
        at hf hf' ⊢
      rw [hf, hf']
    | smul r f =>
      induction g using hom_induction with
      | zero => simp [tensorHom_eq, zero_whiskerRight', whiskerLeft_zero']
      | add g g' hg hg' =>
        simp only [tensorHom_eq, add_whiskerRight', whiskerLeft_add', Preadditive.add_comp,
          Preadditive.comp_add] at hg hg' ⊢
        rw [hg, hg']
      | smul s g =>
        induction h using hom_induction with
        | zero => simp [tensorHom_eq, whiskerLeft_zero']
        | add h h' hh hh' =>
          simp only [tensorHom_eq, whiskerLeft_add', Preadditive.add_comp,
            Preadditive.comp_add] at hh hh' ⊢
          rw [hh, hh']
        | smul t h =>
          simp only [tensorHom_eq, whiskerLeft_smul', smul_whiskerRight', ofHom_whiskerRight,
            whiskerLeft_ofHom, Linear.smul_comp, Linear.comp_smul, smul_smul, associator_eq,
            isoOfIso_hom, tensor_obj, ← ofHom_comp]
          rw [mul_assoc]
          congr 2
          monoidal
  leftUnitor_naturality {X Y} f := by
    induction f using hom_induction with
    | zero => simp [whiskerLeft_zero']
    | add f g hf hg => simp_all [whiskerLeft_add']
    | smul r f => simp [whiskerLeft_smul', whiskerLeft_ofHom, ← ofHom_comp]
  rightUnitor_naturality {X Y} f := by
    induction f using hom_induction with
    | zero => simp [zero_whiskerRight']
    | add f g hf hg => simp_all [add_whiskerRight']
    | smul r f => simp [smul_whiskerRight', ofHom_whiskerRight, ← ofHom_comp]
  pentagon W X Y Z := by
    simp [whiskerLeft_ofHom, ofHom_whiskerRight, ← ofHom_comp]
  triangle X Y := by
    simp [whiskerLeft_ofHom, ofHom_whiskerRight, ← ofHom_comp]

instance instMonoidalPreadditive : MonoidalPreadditive (LinearExtension R C) where
  whiskerLeft_zero := whiskerLeft_zero' _
  zero_whiskerRight := zero_whiskerRight' _
  whiskerLeft_add f g := whiskerLeft_add' _ f g
  add_whiskerRight f g := add_whiskerRight' f g _

instance instMonoidalLinear : MonoidalLinear R (LinearExtension R C) where
  whiskerLeft_smul X _ _ r f := whiskerLeft_smul' X r f
  smul_whiskerRight r _ _ f Z := smul_whiskerRight' r f Z

instance instBraidedCategory [BraidedCategory C] :
    BraidedCategory (LinearExtension R C) where
  braiding X Y := isoOfIso (β_ X.obj Y.obj)
  braiding_naturality_right X _ _ f := by
    induction f using hom_induction with
    | zero => simp
    | add f g hf hg => simp_all
    | smul r f =>
      simp [whiskerLeft_ofHom, ofHom_whiskerRight, ← ofHom_comp]
  braiding_naturality_left {_ _} f Z := by
    induction f using hom_induction with
    | zero => simp
    | add f g hf hg => simp_all
    | smul r f =>
      simp [whiskerLeft_ofHom, ofHom_whiskerRight, ← ofHom_comp]
  hexagon_forward X Y Z := by
    simp [whiskerLeft_ofHom, ofHom_whiskerRight, ← ofHom_comp]
  hexagon_reverse X Y Z := by
    simp [whiskerLeft_ofHom, ofHom_whiskerRight, ← ofHom_comp]

variable [RightRigidCategory C]

instance instHasRightDual (X : LinearExtension R C) : HasRightDual X where
  rightDual := ⟨X.objᘁ⟩
  exact :=
    { coevaluation' := ofHom (η_ X.obj X.objᘁ)
      evaluation' := ofHom (ε_ X.obj X.objᘁ)
      coevaluation_evaluation' := by
        simp [whiskerLeft_ofHom, ofHom_whiskerRight, ← ofHom_comp]
      evaluation_coevaluation' := by
        simp [whiskerLeft_ofHom, ofHom_whiskerRight, ← ofHom_comp] }

instance instRightRigidCategory : RightRigidCategory (LinearExtension R C) where

lemma rightAdjointMate_ofHom {X Y : LinearExtension R C} (f : X.obj ⟶ Y.obj) :
    rightAdjointMate (ofHom f : X ⟶ Y) = ofHom (rightAdjointMate f) := by
  change (ρ_ _).inv ≫ _ ◁ ofHom (η_ X.obj X.objᘁ) ≫ _ ◁ (ofHom f) ▷ _ ≫ (α_ _ _ _).inv ≫
    ofHom (ε_ Y.obj Y.objᘁ) ▷ _ ≫ (λ_ _).hom = _
  simp [rightAdjointMate, whiskerLeft_ofHom, ofHom_whiskerRight, ← ofHom_comp]

/-- The linear extension of a ribbon category is a ribbon category: the tensor product is that
of `C`, extended bilinearly to combinations, and braiding, twist and duality are those of `C`,
each taken as a combination with one term.

-/
instance ribbonCategory [BraidedCategory C] [RibbonCategory C] :
    RibbonCategory (LinearExtension R C) where
  twist X := isoOfIso (RibbonCategory.twist X.obj)
  twist_naturality {X Y} f := by
    induction f using hom_induction with
    | zero => simp
    | add f g hf hg => simp_all
    | smul r f => simp [← ofHom_comp, RibbonCategory.twist_naturality]
  twist_tensor X Y := by
    change _ = (isoOfIso (β_ X.obj Y.obj)).hom ≫ (isoOfIso (β_ Y.obj X.obj)).hom ≫ _
    simp [tensorHom_def, whiskerLeft_ofHom, ofHom_whiskerRight, ← ofHom_comp,
      RibbonCategory.twist_tensor]
  twist_rightDual X := by
    simp only [isoOfIso_hom, rightAdjointMate_ofHom]
    exact congrArg ofHom (RibbonCategory.twist_rightDual X.obj)

end

end LinearExtension

end Canon

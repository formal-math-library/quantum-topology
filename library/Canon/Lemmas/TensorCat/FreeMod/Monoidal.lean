import Canon.Lemmas.TensorCat.FreeMod.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The tensor product of free modules over a commutative algebra

For a commutative algebra `A` of a braided monoidal category `C`, the category
`TensorCat.FreeMod A` of free `A`-modules is monoidal: the tensor product of objects is that of
`C`, and a morphism `X ⟶ X' ⊗ A` is whiskered on the right by an object `W` by moving the factor
`A` to the right with the inverse braiding `(β_ W A)⁻¹ : A ⊗ W ⟶ W ⊗ A`.  The two whiskerings
commute because `A` is commutative.

With this convention the braiding `β_ X W` of `C` is natural in `W` for all morphisms of free
modules, so that `X ↦ (X, β_ X -)` lifts the free module functor to the Drinfeld centre.

## Main results

* `TensorCat.FreeMod.monoidalCategory`: the category of free modules is monoidal, and
  `TensorCat.FreeMod.monoidalPreadditive`, `TensorCat.FreeMod.monoidalLinear`: its tensor
  product is additive, and linear when that of `C` is.
* `TensorCat.FreeMod.freeMonoidal`: the free module functor is monoidal, with identity
  structure morphisms.
-/

open CategoryTheory MonoidalCategory MonObj

universe w v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

namespace FreeMod

variable {A : C}

/-! ### Moving the factor `A` -/

/-- Moving the factor `A` to the right past an object `W`, next to an object `V`, by the
inverse braiding. -/
def slide (A V W : C) : (V ⊗ A) ⊗ W ⟶ (V ⊗ W) ⊗ A :=
  (α_ V A W).hom ≫ V ◁ (β_ W A).inv ≫ (α_ V W A).inv

/-- `slide` is natural in its first object. -/
@[reassoc]
theorem whiskerRight_slide {V V' : C} (a : V ⟶ V') (W : C) :
    (a ▷ A) ▷ W ≫ slide A V' W = slide A V W ≫ (a ▷ W) ▷ A := by
  simp only [slide, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left]

/-- `slide` is natural in its second object. -/
@[reassoc]
theorem whiskerLeft_slide (V : C) {W W' : C} (g : W ⟶ W') :
    (V ⊗ A) ◁ g ≫ slide A V W' = slide A V W ≫ (V ◁ g) ▷ A := by
  simp only [slide, Category.assoc]
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    BraidedCategory.braiding_inv_naturality_right, whiskerLeft_comp_assoc,
    associator_inv_naturality_middle]

/-- Moving the factor `A` past a tensor product. -/
@[reassoc]
theorem slide_tensor (V W U : C) :
    slide A V W ▷ U ≫ slide A (V ⊗ W) U ≫ (α_ V W U).hom ▷ A =
      (α_ (V ⊗ A) W U).hom ≫ slide A V (W ⊗ U) := by
  simp only [slide, BraidedCategory.braiding_tensor_left_inv]
  monoidal

/-- Moving the factor `A` past the unit object. -/
theorem slide_unit (V : C) :
    slide A V (𝟙_ C) ≫ (ρ_ V).hom ▷ A = (ρ_ (V ⊗ A)).hom := by
  simp only [slide, braiding_inv_tensorUnit_left]
  monoidal

variable [MonObj A]

/-- Whiskering the unit of a free module on the right and moving the factor `A` is the unit of
the tensor product. -/
theorem unit_whiskerRight_slide (V W : C) : unit A V ▷ W ≫ slide A V W = unit A (V ⊗ W) := by
  have h : unit A V ▷ W ≫ slide A V W = (ρ_ V).inv ▷ W ≫ (α_ V (𝟙_ C) W).hom ≫
      V ◁ (η[A] ▷ W ≫ (β_ W A).inv) ≫ (α_ V W A).inv := by
    simp only [unit, slide]
    monoidal
  rw [h, BraidedCategory.braiding_inv_naturality_left, braiding_inv_tensorUnit_right]
  simp only [unit]
  monoidal

/-- Whiskering the action of `A` on the right and moving the factor `A` is moving both factors
and acting on the tensor product. -/
theorem act_whiskerRight_slide (V W : C) :
    act A V ▷ W ≫ slide A V W = slide A (V ⊗ A) W ≫ slide A V W ▷ A ≫ act A (V ⊗ W) := by
  have h : act A V ▷ W ≫ slide A V W = (α_ V A A).hom ▷ W ≫ (α_ V (A ⊗ A) W).hom ≫
      V ◁ (μ[A] ▷ W ≫ (β_ W A).inv) ≫ (α_ V W A).inv := by
    simp only [act, slide]
    monoidal
  rw [h, BraidedCategory.braiding_inv_naturality_left,
    BraidedCategory.braiding_tensor_right_inv]
  simp only [act, slide]
  monoidal

/-! ### The tensor product -/

/-- The tensor product of free modules: that of `C` on the generating objects; a morphism is
whiskered on the right by moving its factor `A` to the right. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct (FreeMod A) where
  tensorObj V W := of (V.obj ⊗ W.obj)
  whiskerLeft V {_ W'} g := ⟨V.obj ◁ g.hom ≫ (α_ V.obj W'.obj A).inv⟩
  whiskerRight {_ V'} f W := ⟨f.hom ▷ W.obj ≫ slide A V'.obj W.obj⟩
  tensorHom {V V' W W'} f g :=
    (⟨f.hom ▷ W.obj ≫ slide A V'.obj W.obj⟩ :
        (of (V.obj ⊗ W.obj) : FreeMod A) ⟶ of (V'.obj ⊗ W.obj)) ≫
      (⟨V'.obj ◁ g.hom ≫ (α_ V'.obj W'.obj A).inv⟩ :
        (of (V'.obj ⊗ W.obj) : FreeMod A) ⟶ of (V'.obj ⊗ W'.obj))
  tensorUnit := of (𝟙_ C)
  associator V W U := incIso (α_ V.obj W.obj U.obj)
  leftUnitor V := incIso (λ_ V.obj)
  rightUnitor V := incIso (ρ_ V.obj)

/-- The tensor product of free modules is the free module on the tensor product of the generating
objects. -/
@[simp] theorem tensorObj_obj (V W : FreeMod A) : (V ⊗ W).obj = V.obj ⊗ W.obj := rfl
/-- The unit of the tensor product of free modules is the free module on the unit of `C`. -/
@[simp] theorem tensorUnit_obj : (𝟙_ (FreeMod A)).obj = 𝟙_ C := rfl
/-- A morphism of free modules whiskered on the left: the whiskered morphism of `C`, followed by an
associator. -/
theorem whiskerLeft_hom (V : FreeMod A) {W W' : FreeMod A} (g : W ⟶ W') :
    (V ◁ g).hom = V.obj ◁ g.hom ≫ (α_ V.obj W'.obj A).inv := rfl
/-- A morphism of free modules whiskered on the right: the whiskered morphism of `C`, followed by
moving the factor `A` to the right. -/
theorem whiskerRight_hom {V V' : FreeMod A} (f : V ⟶ V') (W : FreeMod A) :
    (f ▷ W).hom = f.hom ▷ W.obj ≫ slide A V'.obj W.obj := rfl
/-- The tensor product of two morphisms of free modules is the first whiskered on the right followed
by the second whiskered on the left. -/
theorem tensorHom_eq {V V' W W' : FreeMod A} (f : V ⟶ V') (g : W ⟶ W') :
    f ⊗ₘ g = f ▷ W ≫ V' ◁ g := rfl
/-- The associator of free modules is given by the associator of `C`. -/
theorem associator_eq (V W U : FreeMod A) : α_ V W U = incIso (α_ V.obj W.obj U.obj) := rfl
/-- The left unitor of free modules is given by the left unitor of `C`. -/
theorem leftUnitor_eq (V : FreeMod A) : λ_ V = incIso (λ_ V.obj) := rfl
/-- The right unitor of free modules is given by the right unitor of `C`. -/
theorem rightUnitor_eq (V : FreeMod A) : ρ_ V = incIso (ρ_ V.obj) := rfl

/-! ### Whiskering -/

/-- Whiskering on the left by an object sends the morphism of a morphism of `C` to that of
the whiskered morphism. -/
theorem whiskerLeft_inc (V : FreeMod A) {W W' : FreeMod A} (a : W.obj ⟶ W'.obj) :
    V ◁ (inc a : W ⟶ W') = (inc (V.obj ◁ a) : V ⊗ W ⟶ V ⊗ W') := by
  ext
  rw [whiskerLeft_hom, inc_hom, inc_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    whiskerLeft_unit]

/-- Whiskering on the right by an object sends the morphism of a morphism of `C` to that of
the whiskered morphism. -/
theorem inc_whiskerRight {V V' : FreeMod A} (a : V.obj ⟶ V'.obj) (W : FreeMod A) :
    (inc a : V ⟶ V') ▷ W = (inc (a ▷ W.obj) : V ⊗ W ⟶ V' ⊗ W) := by
  ext
  rw [whiskerRight_hom, inc_hom, inc_hom, MonoidalCategory.comp_whiskerRight, Category.assoc,
    unit_whiskerRight_slide]

/-- Whiskering on the left is compatible with composition. -/
theorem whiskerLeft_comp' (V : FreeMod A) {W W' W'' : FreeMod A} (g : W ⟶ W') (g' : W' ⟶ W'') :
    V ◁ (g ≫ g') = V ◁ g ≫ V ◁ g' := by
  ext
  simp only [whiskerLeft_hom, comp_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    MonoidalCategory.comp_whiskerRight, tensorObj_obj]
  rw [whiskerLeft_act, associator_inv_naturality_middle_assoc]

/-- Whiskering on the right is compatible with composition. -/
theorem comp_whiskerRight' {V V' V'' : FreeMod A} (f : V ⟶ V') (f' : V' ⟶ V'')
    (W : FreeMod A) : (f ≫ f') ▷ W = f ▷ W ≫ f' ▷ W := by
  ext
  simp only [whiskerRight_hom, comp_hom, MonoidalCategory.comp_whiskerRight, Category.assoc,
    tensorObj_obj]
  rw [act_whiskerRight_slide, whiskerRight_slide_assoc]

/-- Whiskering the identity on the left. -/
theorem whiskerLeft_id' (V W : FreeMod A) : V ◁ 𝟙 W = 𝟙 (V ⊗ W) := by
  ext
  rw [whiskerLeft_hom, id_hom, whiskerLeft_unit]
  rfl

/-- Whiskering the identity on the right. -/
theorem id_whiskerRight' (V W : FreeMod A) : 𝟙 V ▷ W = 𝟙 (V ⊗ W) := by
  ext
  rw [whiskerRight_hom, id_hom, unit_whiskerRight_slide]
  rfl

/-! ### Naturality of the associator and of the unitors -/

/-- The associator is natural in its first object. -/
@[reassoc]
theorem associator_naturality_left' {V V' : FreeMod A} (f : V ⟶ V') (W U : FreeMod A) :
    f ▷ W ▷ U ≫ (α_ V' W U).hom = (α_ V W U).hom ≫ f ▷ (W ⊗ U) := by
  ext
  simp only [associator_eq, incIso_hom, comp_inc_hom, inc_comp_hom, whiskerRight_hom,
    MonoidalCategory.comp_whiskerRight, tensorObj_obj, Category.assoc]
  rw [slide_tensor, associator_naturality_left_assoc]

/-- The associator is natural in its second object. -/
@[reassoc]
theorem associator_naturality_middle' (V : FreeMod A) {W W' : FreeMod A} (g : W ⟶ W')
    (U : FreeMod A) : (V ◁ g) ▷ U ≫ (α_ V W' U).hom = (α_ V W U).hom ≫ V ◁ g ▷ U := by
  ext
  simp only [associator_eq, incIso_hom, comp_inc_hom, inc_comp_hom, whiskerRight_hom,
    whiskerLeft_hom, tensorObj_obj, slide]
  monoidal

/-- The associator is natural in its third object. -/
theorem associator_naturality_right' (V W : FreeMod A) {U U' : FreeMod A} (h : U ⟶ U') :
    (V ⊗ W) ◁ h ≫ (α_ V W U').hom = (α_ V W U).hom ≫ V ◁ W ◁ h := by
  ext
  simp only [associator_eq, incIso_hom, comp_inc_hom, inc_comp_hom, whiskerLeft_hom,
    tensorObj_obj]
  monoidal

/-- The left unitor is natural. -/
theorem leftUnitor_naturality' {V W : FreeMod A} (f : V ⟶ W) :
    𝟙_ (FreeMod A) ◁ f ≫ (λ_ W).hom = (λ_ V).hom ≫ f := by
  ext
  simp only [leftUnitor_eq, incIso_hom, comp_inc_hom, inc_comp_hom, whiskerLeft_hom,
    tensorUnit_obj]
  monoidal

/-- The right unitor is natural. -/
theorem rightUnitor_naturality' {V W : FreeMod A} (f : V ⟶ W) :
    f ▷ 𝟙_ (FreeMod A) ≫ (ρ_ W).hom = (ρ_ V).hom ≫ f := by
  ext
  simp only [rightUnitor_eq, incIso_hom, comp_inc_hom, inc_comp_hom, whiskerRight_hom,
    tensorUnit_obj, Category.assoc]
  rw [slide_unit, rightUnitor_naturality]

/-! ### The monoidal structure -/

variable [IsCommMonObj A]

/-- Moving the factor `A` past a product with a last factor `A`, and acting: the two factors
`A` may be exchanged, as `A` is commutative. -/
theorem slide_tensor_self_act (V W : C) :
    slide A V (W ⊗ A) ≫ (α_ V W A).inv ▷ A ≫ act A (V ⊗ W) =
      (α_ (V ⊗ A) W A).inv ≫ slide A V W ▷ A ≫ act A (V ⊗ W) := by
  have h : slide A V (W ⊗ A) ≫ (α_ V W A).inv ▷ A ≫ act A (V ⊗ W) =
      (α_ (V ⊗ A) W A).inv ≫ slide A V W ▷ A ≫ (α_ (V ⊗ W) A A).hom ≫
        (V ⊗ W) ◁ ((β_ A A).inv ≫ μ[A]) := by
    simp only [slide, act, BraidedCategory.braiding_tensor_left_inv]
    monoidal
  rw [h, IsCommMonObj.mul_comm']
  rfl

/-- The two whiskerings commute. -/
@[reassoc]
theorem whisker_exchange' {V V' W W' : FreeMod A} (f : V ⟶ V') (g : W ⟶ W') :
    V ◁ g ≫ f ▷ W' = f ▷ W ≫ V' ◁ g := by
  ext
  simp only [whiskerRight_hom, whiskerLeft_hom, comp_hom, MonoidalCategory.comp_whiskerRight,
    tensorObj_obj, Category.assoc]
  rw [← whiskerLeft_slide_assoc, slide_tensor_self_act,
    ← associator_inv_naturality_left_assoc, whisker_exchange_assoc]

/-- The category of free modules over a commutative algebra of a braided monoidal category
is monoidal. -/
instance monoidalCategory : MonoidalCategory (FreeMod A) where
  tensorHom_def _ _ := rfl
  id_tensorHom_id V W := by
    rw [tensorHom_eq, id_whiskerRight', whiskerLeft_id', Category.comp_id]
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    simp only [tensorHom_eq, comp_whiskerRight', whiskerLeft_comp', Category.assoc]
    rw [whisker_exchange'_assoc]
  whiskerLeft_id := whiskerLeft_id'
  id_whiskerRight := id_whiskerRight'
  associator_naturality f₁ f₂ f₃ := by
    simp only [tensorHom_eq, comp_whiskerRight', whiskerLeft_comp', Category.assoc]
    rw [associator_naturality_right', associator_naturality_middle'_assoc,
      associator_naturality_left'_assoc]
  leftUnitor_naturality := leftUnitor_naturality'
  rightUnitor_naturality := rightUnitor_naturality'
  pentagon V W U X := by
    simp only [associator_eq, incIso_hom, inc_whiskerRight, whiskerLeft_inc, ← inc_comp]
    exact congrArg _ (MonoidalCategory.pentagon V.obj W.obj U.obj X.obj)
  triangle V W := by
    simp only [associator_eq, leftUnitor_eq, rightUnitor_eq, incIso_hom, inc_whiskerRight,
      whiskerLeft_inc, ← inc_comp]
    exact congrArg _ (MonoidalCategory.triangle V.obj W.obj)

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C]

/-- The tensor product of free modules is additive in each variable. -/
instance monoidalPreadditive : MonoidalPreadditive (FreeMod A) where
  whiskerLeft_zero := by
    intros
    ext
    simp [whiskerLeft_hom]
  zero_whiskerRight := by
    intros
    ext
    simp [whiskerRight_hom]
  whiskerLeft_add := by
    intros
    ext
    simp [whiskerLeft_hom]
  add_whiskerRight := by
    intros
    ext
    simp [whiskerRight_hom]

/-- The tensor product of free modules over an algebra of a linear monoidal category is linear
in each variable. -/
instance monoidalLinear (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C] :
    MonoidalLinear k (FreeMod A) where
  whiskerLeft_smul := by
    intros
    ext
    simp [whiskerLeft_hom]
  smul_whiskerRight := by
    intros
    ext
    simp [whiskerRight_hom]

end Preadditive

/-- The free module functor is monoidal, with identity structure morphisms. -/
instance freeMonoidal : (free A).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f X' =>
        (Category.comp_id _).trans ((inc_whiskerRight f (of X')).trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun X' f =>
        (Category.comp_id _).trans ((whiskerLeft_inc (of X') f).trans (Category.id_comp _).symm)
      associativity := fun X Y Z => by
        change 𝟙 (of X ⊗ of Y : FreeMod A) ▷ of Z ≫ 𝟙 _ ≫ inc (α_ X Y Z).hom =
          (α_ (of X : FreeMod A) (of Y) (of Z)).hom ≫ of X ◁ 𝟙 (of Y ⊗ of Z) ≫ 𝟙 _
        rw [id_whiskerRight', whiskerLeft_id', Category.id_comp, Category.id_comp,
          Category.comp_id, Category.comp_id]
        rfl
      left_unitality := fun X => by
        change (λ_ (of X : FreeMod A)).hom = 𝟙 (𝟙_ (FreeMod A)) ▷ of X ≫ 𝟙 _ ≫ inc (λ_ X).hom
        rw [id_whiskerRight', Category.id_comp, Category.id_comp]
        rfl
      right_unitality := fun X => by
        change (ρ_ (of X : FreeMod A)).hom = of X ◁ 𝟙 (𝟙_ (FreeMod A)) ≫ 𝟙 _ ≫ inc (ρ_ X).hom
        rw [whiskerLeft_id', Category.id_comp, Category.id_comp]
        rfl }

/-- The tensorator of the free module functor is the identity. -/
theorem free_μ (V W : C) : Functor.LaxMonoidal.μ (free A) V W = 𝟙 _ := rfl

/-- The unit morphism of the free module functor is the identity. -/
theorem free_ε : Functor.LaxMonoidal.ε (free A) = 𝟙 _ := rfl

end FreeMod

end TensorCat

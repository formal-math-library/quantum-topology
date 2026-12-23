import Canon.Lemmas.TensorCat.Orbit.Basic
import Canon.Lemmas.TensorCat.CenterOfBraided
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The orbit category of a central involution is monoidal

For a central involution `B` of a preadditive monoidal category `C`, with object `Z`, the orbit
category `TensorCat.Orbit B` is monoidal: the tensor product of objects is that of `C`, and
morphisms are whiskered by moving the factor `Z` of a twisted part to the right, with the
half-braiding of `Z`.  The two whiskerings commute because the half-braiding of `Z` with itself is
trivial, and whiskering on the right is compatible with composition because the contraction
`Z ⊗ Z ≅ 𝟙` is compatible with the half-braiding.

## Main results

* `TensorCat.Orbit.monoidalCategory`: the orbit category is monoidal, and
  `TensorCat.Orbit.monoidalPreadditiveB`, `TensorCat.Orbit.monoidalLinear`: its tensor product is
  additive, and linear when that of `C` is.
* `TensorCat.Orbit.functorMonoidal`: the functor from `C` to the orbit category is monoidal, with
  identity structure morphisms (`TensorCat.Orbit.functor_μ`).
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace Orbit

variable {B : CentralInvolution C}

/-! ### Moving and contracting factors `Z` -/

/-- `slide` is natural in its first object. -/
@[reassoc]
theorem whiskerRight_slide {V V' : C} (a : V ⟶ V') (W : C) :
    (a ▷ B.Z.1) ▷ W ≫ slide B V' W = slide B V W ≫ (a ▷ W) ▷ B.Z.1 := by
  simp only [slide, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left]

/-- `slide` is natural in its second object. -/
@[reassoc]
theorem whiskerLeft_slide (V : C) {W W' : C} (g : W ⟶ W') :
    (V ⊗ B.Z.1) ◁ g ≫ slide B V W' = slide B V W ≫ (V ◁ g) ▷ B.Z.1 := by
  simp only [slide, Category.assoc]
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, B.Z.2.naturality,
    whiskerLeft_comp_assoc, associator_inv_naturality_middle]

/-- Moving a factor `Z` past a tensor product. -/
@[reassoc]
theorem slide_tensor (V W U : C) :
    slide B V W ▷ U ≫ slide B (V ⊗ W) U ≫ (α_ V W U).hom ▷ B.Z.1 =
      (α_ (V ⊗ B.Z.1) W U).hom ≫ slide B V (W ⊗ U) := by
  simp only [slide, B.Z.2.monoidal]
  monoidal

/-- Moving a factor `Z` past a product with a last factor `Z`: the two factors `Z` may be
exchanged, as the half-braiding of `Z` with itself is trivial. -/
@[reassoc]
theorem slide_tensor_self (V W : C) :
    slide B V (W ⊗ B.Z.1) ≫ (α_ V W B.Z.1).inv ▷ B.Z.1 =
      (α_ (V ⊗ B.Z.1) W B.Z.1).inv ≫ slide B V W ▷ B.Z.1 := by
  simp only [slide, B.Z.2.monoidal, B.braiding_self]
  monoidal

/-- Contracting two factors `Z` and then whiskering is moving both past the object and
contracting. -/
theorem contract_whiskerRight (V W : C) :
    contract B V ▷ W = slide B (V ⊗ B.Z.1) W ≫ slide B V W ▷ B.Z.1 ≫ contract B (V ⊗ W) := by
  have h1 : contract B V ▷ W = (α_ (V ⊗ B.Z.1) B.Z.1 W).hom ≫ (α_ V B.Z.1 (B.Z.1 ⊗ W)).hom ≫
      V ◁ (α_ B.Z.1 B.Z.1 W).inv ≫ V ◁ (B.ι.hom ▷ W ≫ (λ_ W).hom ≫ (ρ_ W).inv) ≫
        V ◁ (ρ_ W).hom := by
    simp only [contract]
    monoidal
  rw [h1, B.central W]
  simp only [slide, contract]
  monoidal

/-- Moving a factor `Z` past the unit object. -/
theorem slide_unit (V : C) :
    slide B V (𝟙_ C) ≫ (ρ_ V).hom ▷ B.Z.1 = (ρ_ (V ⊗ B.Z.1)).hom := by
  simp only [slide, halfBraiding_unit_hom]
  monoidal

/-! ### Composition with untwisted morphisms -/

variable [Preadditive C]

/-- The untwisted part of an untwisted morphism followed by a morphism. -/
@[simp]
theorem inc_comp_f₀ {V W U : Orbit B} (a : V.obj ⟶ W.obj) (g : W ⟶ U) :
    ((inc a : V ⟶ W) ≫ g).f₀ = a ≫ g.f₀ := by
  simp [comp_f₀]

/-- The twisted part of an untwisted morphism followed by a morphism. -/
@[simp]
theorem inc_comp_f₁ {V W U : Orbit B} (a : V.obj ⟶ W.obj) (g : W ⟶ U) :
    ((inc a : V ⟶ W) ≫ g).f₁ = a ≫ g.f₁ := by
  simp [comp_f₁]

/-- The twisted part of a morphism followed by an untwisted morphism. -/
@[simp]
theorem comp_inc_f₁ {V W U : Orbit B} (f : V ⟶ W) (a : W.obj ⟶ U.obj) :
    (f ≫ (inc a : W ⟶ U)).f₁ = f.f₁ ≫ a ▷ B.Z.1 := by
  simp [comp_f₁]

variable [MonoidalPreadditive C]

/-- The untwisted part of a morphism followed by an untwisted morphism. -/
@[simp]
theorem comp_inc_f₀ {V W U : Orbit B} (f : V ⟶ W) (a : W.obj ⟶ U.obj) :
    (f ≫ (inc a : W ⟶ U)).f₀ = f.f₀ ≫ a := by
  simp [comp_f₀]

/-! ### The tensor product -/

/-- The tensor product of the orbit category: that of `C` on objects and on untwisted parts; on
twisted parts, the factor `Z` is moved to the right. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct (Orbit B) where
  tensorObj V W := of (V.obj ⊗ W.obj)
  whiskerLeft V {_ W'} g := ⟨V.obj ◁ g.f₀, V.obj ◁ g.f₁ ≫ (α_ V.obj W'.obj B.Z.1).inv⟩
  whiskerRight {_ V'} f W := ⟨f.f₀ ▷ W.obj, f.f₁ ▷ W.obj ≫ slide B V'.obj W.obj⟩
  tensorHom {V V' W W'} f g :=
    (⟨f.f₀ ▷ W.obj, f.f₁ ▷ W.obj ≫ slide B V'.obj W.obj⟩ :
        of (V.obj ⊗ W.obj) ⟶ of (V'.obj ⊗ W.obj)) ≫
      (⟨V'.obj ◁ g.f₀, V'.obj ◁ g.f₁ ≫ (α_ V'.obj W'.obj B.Z.1).inv⟩ :
        of (V'.obj ⊗ W.obj) ⟶ of (V'.obj ⊗ W'.obj))
  tensorUnit := of (𝟙_ C)
  associator V W U := incIso (α_ V.obj W.obj U.obj)
  leftUnitor V := incIso (λ_ V.obj)
  rightUnitor V := incIso (ρ_ V.obj)

@[simp] theorem tensorObj_obj (V W : Orbit B) : (V ⊗ W).obj = V.obj ⊗ W.obj := rfl
@[simp] theorem tensorUnit_obj : (𝟙_ (Orbit B)).obj = 𝟙_ C := rfl
theorem whiskerLeft_f₀ (V : Orbit B) {W W' : Orbit B} (g : W ⟶ W') :
    (V ◁ g).f₀ = V.obj ◁ g.f₀ := rfl
theorem whiskerLeft_f₁ (V : Orbit B) {W W' : Orbit B} (g : W ⟶ W') :
    (V ◁ g).f₁ = V.obj ◁ g.f₁ ≫ (α_ V.obj W'.obj B.Z.1).inv := rfl
theorem whiskerRight_f₀ {V V' : Orbit B} (f : V ⟶ V') (W : Orbit B) :
    (f ▷ W).f₀ = f.f₀ ▷ W.obj := rfl
theorem whiskerRight_f₁ {V V' : Orbit B} (f : V ⟶ V') (W : Orbit B) :
    (f ▷ W).f₁ = f.f₁ ▷ W.obj ≫ slide B V'.obj W.obj := rfl
theorem tensorHom_eq {V V' W W' : Orbit B} (f : V ⟶ V') (g : W ⟶ W') :
    f ⊗ₘ g = f ▷ W ≫ V' ◁ g := rfl
theorem associator_eq (V W U : Orbit B) : α_ V W U = incIso (α_ V.obj W.obj U.obj) := rfl
theorem leftUnitor_eq (V : Orbit B) : λ_ V = incIso (λ_ V.obj) := rfl
theorem rightUnitor_eq (V : Orbit B) : ρ_ V = incIso (ρ_ V.obj) := rfl

/-! ### Whiskering -/

/-- Whiskering on the left by an object sends an untwisted morphism to an untwisted one. -/
theorem whiskerLeft_inc (V : Orbit B) {W W' : Orbit B} (a : W.obj ⟶ W'.obj) :
    V ◁ (inc a : W ⟶ W') = (inc (V.obj ◁ a) : V ⊗ W ⟶ V ⊗ W') := by
  ext
  · rfl
  · simp [whiskerLeft_f₁]

/-- Whiskering on the right by an object sends an untwisted morphism to an untwisted one. -/
theorem inc_whiskerRight {V V' : Orbit B} (a : V.obj ⟶ V'.obj) (W : Orbit B) :
    (inc a : V ⟶ V') ▷ W = (inc (a ▷ W.obj) : V ⊗ W ⟶ V' ⊗ W) := by
  ext
  · rfl
  · simp [whiskerRight_f₁]

/-- Whiskering on the left is compatible with composition. -/
theorem whiskerLeft_comp' (V : Orbit B) {W W' W'' : Orbit B} (g : W ⟶ W') (g' : W' ⟶ W'') :
    V ◁ (g ≫ g') = V ◁ g ≫ V ◁ g' := by
  ext
  · simp only [whiskerLeft_f₀, comp_f₀, whiskerLeft_f₁, MonoidalPreadditive.whiskerLeft_add,
      MonoidalCategory.whiskerLeft_comp, tensorObj_obj]
    congr 1
    simp only [contract]
    monoidal
  · simp only [whiskerLeft_f₀, comp_f₁, whiskerLeft_f₁, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.add_comp, tensorObj_obj]
    congr 1 <;> monoidal

/-- Whiskering on the right is compatible with composition. -/
theorem comp_whiskerRight' {V V' V'' : Orbit B} (f : V ⟶ V') (f' : V' ⟶ V'') (W : Orbit B) :
    (f ≫ f') ▷ W = f ▷ W ≫ f' ▷ W := by
  ext
  · simp only [whiskerRight_f₀, comp_f₀, whiskerRight_f₁, MonoidalPreadditive.add_whiskerRight,
      MonoidalCategory.comp_whiskerRight, tensorObj_obj, Category.assoc]
    congr 1
    rw [contract_whiskerRight, whiskerRight_slide_assoc]
  · simp only [whiskerRight_f₀, comp_f₁, whiskerRight_f₁, MonoidalPreadditive.add_whiskerRight,
      MonoidalCategory.comp_whiskerRight, Preadditive.add_comp, Category.assoc, tensorObj_obj]
    congr 2
    rw [whiskerRight_slide]

/-- The two whiskerings commute. -/
@[reassoc]
theorem whisker_exchange' {V V' W W' : Orbit B} (f : V ⟶ V') (g : W ⟶ W') :
    V ◁ g ≫ f ▷ W' = f ▷ W ≫ V' ◁ g := by
  ext
  · simp only [whiskerRight_f₀, whiskerLeft_f₀, comp_f₀, whiskerRight_f₁, whiskerLeft_f₁,
      MonoidalCategory.comp_whiskerRight, tensorObj_obj, Category.assoc]
    congr 1
    · exact whisker_exchange _ _
    · rw [← whiskerLeft_slide_assoc, slide_tensor_self_assoc,
        ← associator_inv_naturality_left_assoc, whisker_exchange_assoc]
  · simp only [whiskerRight_f₀, whiskerLeft_f₀, comp_f₁, whiskerRight_f₁, whiskerLeft_f₁,
      tensorObj_obj, Category.assoc]
    rw [add_comm]
    congr 1
    · rw [← associator_inv_naturality_left, whisker_exchange_assoc]
    · rw [← whiskerLeft_slide, whisker_exchange_assoc]

/-- Whiskering the identity on the left. -/
theorem whiskerLeft_id' (V W : Orbit B) : V ◁ 𝟙 W = 𝟙 (V ⊗ W) := by
  ext
  · simp [whiskerLeft_f₀]
  · simp [whiskerLeft_f₁]

/-- Whiskering the identity on the right. -/
theorem id_whiskerRight' (V W : Orbit B) : 𝟙 V ▷ W = 𝟙 (V ⊗ W) := by
  ext
  · simp [whiskerRight_f₀]
  · simp [whiskerRight_f₁]

/-! ### Naturality of the associator and of the unitors -/

/-- The associator is natural in its first object. -/
@[reassoc]
theorem associator_naturality_left' {V V' : Orbit B} (f : V ⟶ V') (W U : Orbit B) :
    f ▷ W ▷ U ≫ (α_ V' W U).hom = (α_ V W U).hom ≫ f ▷ (W ⊗ U) := by
  ext
  · simp [associator_eq, incIso, whiskerRight_f₀]
  · simp only [associator_eq, incIso, comp_inc_f₁, inc_comp_f₁, whiskerRight_f₁,
      MonoidalCategory.comp_whiskerRight, tensorObj_obj, Category.assoc]
    rw [slide_tensor, associator_naturality_left_assoc]

/-- The associator is natural in its second object. -/
@[reassoc]
theorem associator_naturality_middle' (V : Orbit B) {W W' : Orbit B} (g : W ⟶ W') (U : Orbit B) :
    (V ◁ g) ▷ U ≫ (α_ V W' U).hom = (α_ V W U).hom ≫ V ◁ g ▷ U := by
  ext
  · simp [associator_eq, incIso, whiskerRight_f₀, whiskerLeft_f₀]
  · simp only [associator_eq, incIso, comp_inc_f₁, inc_comp_f₁, whiskerRight_f₁, whiskerLeft_f₁,
      tensorObj_obj, slide]
    monoidal

/-- The associator is natural in its third object. -/
theorem associator_naturality_right' (V W : Orbit B) {U U' : Orbit B} (h : U ⟶ U') :
    (V ⊗ W) ◁ h ≫ (α_ V W U').hom = (α_ V W U).hom ≫ V ◁ W ◁ h := by
  ext
  · simp [associator_eq, incIso, whiskerLeft_f₀]
  · simp only [associator_eq, incIso, comp_inc_f₁, inc_comp_f₁, whiskerLeft_f₁, tensorObj_obj]
    monoidal

/-- The left unitor is natural. -/
theorem leftUnitor_naturality' {V W : Orbit B} (f : V ⟶ W) :
    𝟙_ (Orbit B) ◁ f ≫ (λ_ W).hom = (λ_ V).hom ≫ f := by
  ext
  · simp [leftUnitor_eq, incIso, whiskerLeft_f₀]
  · simp only [leftUnitor_eq, incIso, comp_inc_f₁, inc_comp_f₁, whiskerLeft_f₁, tensorUnit_obj]
    monoidal

/-- The right unitor is natural. -/
theorem rightUnitor_naturality' {V W : Orbit B} (f : V ⟶ W) :
    f ▷ 𝟙_ (Orbit B) ≫ (ρ_ W).hom = (ρ_ V).hom ≫ f := by
  ext
  · simp [rightUnitor_eq, incIso, whiskerRight_f₀]
  · simp only [rightUnitor_eq, incIso, comp_inc_f₁, inc_comp_f₁, whiskerRight_f₁, tensorUnit_obj,
      Category.assoc]
    rw [slide_unit, rightUnitor_naturality]

/-- The orbit category is a monoidal category. -/
instance monoidalCategory : MonoidalCategory (Orbit B) where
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
    simp only [associator_eq, incIso, inc_whiskerRight, whiskerLeft_inc, ← inc_comp]
    exact congrArg _ (MonoidalCategory.pentagon V.obj W.obj U.obj X.obj)
  triangle V W := by
    simp only [associator_eq, leftUnitor_eq, rightUnitor_eq, incIso, inc_whiskerRight,
      whiskerLeft_inc, ← inc_comp]
    exact congrArg _ (MonoidalCategory.triangle V.obj W.obj)

/-- The tensor product of the orbit category is additive in each variable. -/
instance monoidalPreadditiveB : MonoidalPreadditive (Orbit B) where
  whiskerLeft_zero := by
    intros
    ext <;> simp [whiskerLeft_f₀, whiskerLeft_f₁]
  zero_whiskerRight := by
    intros
    ext <;> simp [whiskerRight_f₀, whiskerRight_f₁]
  whiskerLeft_add := by
    intros
    ext <;> simp [whiskerLeft_f₀, whiskerLeft_f₁]
  add_whiskerRight := by
    intros
    ext <;> simp [whiskerRight_f₀, whiskerRight_f₁]

/-- The tensor product of the orbit category of a linear monoidal category is linear in each
variable. -/
instance monoidalLinear (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C] :
    MonoidalLinear k (Orbit B) where
  whiskerLeft_smul := by
    intros
    ext <;> simp [whiskerLeft_f₀, whiskerLeft_f₁]
  smul_whiskerRight := by
    intros
    ext <;> simp [whiskerRight_f₀, whiskerRight_f₁]

/-- The functor to the orbit category is monoidal, with identity structure morphisms. -/
instance functorMonoidal : (functor B).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f X' =>
        (Category.comp_id _).trans ((inc_whiskerRight f (of X')).trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun X' f =>
        (Category.comp_id _).trans ((whiskerLeft_inc (of X') f).trans (Category.id_comp _).symm)
      associativity := fun X Y Z => by
        change 𝟙 (of X ⊗ of Y : Orbit B) ▷ of Z ≫ 𝟙 _ ≫ inc (α_ X Y Z).hom =
          (α_ (of X : Orbit B) (of Y) (of Z)).hom ≫ of X ◁ 𝟙 (of Y ⊗ of Z) ≫ 𝟙 _
        rw [id_whiskerRight', whiskerLeft_id', Category.id_comp, Category.id_comp,
          Category.comp_id, Category.comp_id]
        rfl
      left_unitality := fun X => by
        change (λ_ (of X : Orbit B)).hom = 𝟙 (𝟙_ (Orbit B)) ▷ of X ≫ 𝟙 _ ≫ inc (λ_ X).hom
        rw [id_whiskerRight', Category.id_comp, Category.id_comp]
        rfl
      right_unitality := fun X => by
        change (ρ_ (of X : Orbit B)).hom = of X ◁ 𝟙 (𝟙_ (Orbit B)) ≫ 𝟙 _ ≫ inc (ρ_ X).hom
        rw [whiskerLeft_id', Category.id_comp, Category.id_comp]
        rfl }

/-- The tensorator of the functor to the orbit category is the identity. -/
theorem functor_μ (V W : C) : Functor.LaxMonoidal.μ (functor B) V W = 𝟙 _ := rfl

end Orbit

end TensorCat

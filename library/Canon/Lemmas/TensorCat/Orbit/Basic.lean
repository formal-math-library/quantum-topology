import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The orbit category of a central involution

A *central involution* of a monoidal category `C` is an object `Z` of the Drinfeld centre of `C`
with an isomorphism `Z ⊗ Z ≅ 𝟙` that is associative, compatible with the half-braiding, and whose
half-braiding with itself is trivial.  For a preadditive monoidal category `C`, the *orbit
category* has the objects of `C`, and a morphism from `V` to `W` is a pair of morphisms `V ⟶ W`
and `V ⟶ W ⊗ Z` of `C`: it is the category obtained from `C` by making tensoring with `Z`
isomorphic to the identity, written without direct sums.

## Main definitions

* `TensorCat.CentralInvolution`: a central involution of a monoidal category.
* `TensorCat.Orbit`: the orbit category, with its `Category`, `Preadditive` and `Linear`
  instances.
* `TensorCat.Orbit.functor`: the faithful additive functor from `C` to the orbit category.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

/-- A central involution of a monoidal category `C`: an object `Z` of the Drinfeld centre of `C`
with an isomorphism `ι : Z ⊗ Z ≅ 𝟙` that is associative, compatible with the half-braiding of
`Z`, and such that the half-braiding of `Z` with itself is the identity. -/
structure CentralInvolution (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  /-- The object, with its half-braiding. -/
  Z : Center C
  /-- The isomorphism from the square of the object to the unit object. -/
  ι : Z.1 ⊗ Z.1 ≅ 𝟙_ C
  /-- The half-braiding of the object with itself is trivial. -/
  braiding_self : (Z.2.β Z.1).hom = 𝟙 (Z.1 ⊗ Z.1)
  /-- The two ways of contracting two of three factors agree. -/
  assoc : ι.hom ▷ Z.1 ≫ (λ_ Z.1).hom = (α_ Z.1 Z.1 Z.1).hom ≫ Z.1 ◁ ι.hom ≫ (ρ_ Z.1).hom
  /-- The contraction is compatible with the half-braiding. -/
  central : ∀ W : C, ι.hom ▷ W ≫ (λ_ W).hom ≫ (ρ_ W).inv =
    (α_ Z.1 Z.1 W).hom ≫ Z.1 ◁ (Z.2.β W).hom ≫ (α_ Z.1 W Z.1).inv ≫
      (Z.2.β W).hom ▷ Z.1 ≫ (α_ W Z.1 Z.1).hom ≫ W ◁ ι.hom

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The orbit category of a central involution `B`: its objects are those of `C`, and a morphism
from `V` to `W` is a pair of morphisms `V ⟶ W` and `V ⟶ W ⊗ Z` of `C`. -/
structure Orbit (B : CentralInvolution C) where
  /-- The object of the orbit category given by an object of `C`. -/
  of ::
  /-- The underlying object of `C`. -/
  obj : C

namespace Orbit

variable {B : CentralInvolution C}

/-- A morphism of the orbit category: an untwisted part `V ⟶ W` and a twisted part
`V ⟶ W ⊗ Z`. -/
@[ext]
structure Hom (V W : Orbit B) where
  /-- The untwisted part. -/
  f₀ : V.obj ⟶ W.obj
  /-- The twisted part. -/
  f₁ : V.obj ⟶ W.obj ⊗ B.Z.1

/-- Contracting two factors `Z` on the right of an object. -/
def contract (B : CentralInvolution C) (W : C) : (W ⊗ B.Z.1) ⊗ B.Z.1 ⟶ W :=
  (α_ W B.Z.1 B.Z.1).hom ≫ W ◁ B.ι.hom ≫ (ρ_ W).hom

/-- Moving a factor `Z` to the right past an object `W`, next to an object `V`. -/
def slide (B : CentralInvolution C) (V W : C) : (V ⊗ B.Z.1) ⊗ W ⟶ (V ⊗ W) ⊗ B.Z.1 :=
  (α_ V B.Z.1 W).hom ≫ V ◁ (B.Z.2.β W).hom ≫ (α_ V W B.Z.1).inv

/-- The contraction of two factors `Z` is natural in the object. -/
@[reassoc]
theorem contract_naturality (B : CentralInvolution C) {V W : C} (h : V ⟶ W) :
    (h ▷ B.Z.1) ▷ B.Z.1 ≫ contract B W = contract B V ≫ h := by
  simp only [contract, Category.assoc, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, rightUnitor_naturality]

/-- Contracting the last two of three factors `Z` agrees with contracting the first two. -/
theorem contract_tensor (B : CentralInvolution C) (T : C) :
    contract B (T ⊗ B.Z.1) = contract B T ▷ B.Z.1 := by
  have h : contract B T ▷ B.Z.1 = (α_ T B.Z.1 B.Z.1).hom ▷ B.Z.1 ≫
      (α_ T (B.Z.1 ⊗ B.Z.1) B.Z.1).hom ≫ T ◁ (B.ι.hom ▷ B.Z.1 ≫ (λ_ B.Z.1).hom) := by
    unfold contract
    monoidal
  rw [h, B.assoc]
  unfold contract
  monoidal

section Preadditive

variable [Preadditive C]

instance categoryStruct : CategoryStruct (Orbit B) where
  Hom := Hom
  id V := ⟨𝟙 V.obj, 0⟩
  comp {_ _ U} f g :=
    ⟨f.f₀ ≫ g.f₀ + f.f₁ ≫ g.f₁ ▷ B.Z.1 ≫ contract B U.obj,
      f.f₀ ≫ g.f₁ + f.f₁ ≫ g.f₀ ▷ B.Z.1⟩

@[simp] theorem id_f₀ (V : Orbit B) : Hom.f₀ (𝟙 V) = 𝟙 V.obj := rfl
@[simp] theorem id_f₁ (V : Orbit B) : Hom.f₁ (𝟙 V) = 0 := rfl
theorem comp_f₀ {V W U : Orbit B} (f : V ⟶ W) (g : W ⟶ U) :
    (f ≫ g).f₀ = f.f₀ ≫ g.f₀ + f.f₁ ≫ g.f₁ ▷ B.Z.1 ≫ contract B U.obj := rfl
theorem comp_f₁ {V W U : Orbit B} (f : V ⟶ W) (g : W ⟶ U) :
    (f ≫ g).f₁ = f.f₀ ≫ g.f₁ + f.f₁ ≫ g.f₀ ▷ B.Z.1 := rfl

@[ext]
theorem hom_ext {V W : Orbit B} {f g : V ⟶ W} (h₀ : f.f₀ = g.f₀) (h₁ : f.f₁ = g.f₁) : f = g :=
  Hom.ext h₀ h₁

/-- The morphisms of the orbit category as pairs. -/
def homEquiv (V W : Orbit B) : (V ⟶ W) ≃ (V.obj ⟶ W.obj) × (V.obj ⟶ W.obj ⊗ B.Z.1) where
  toFun f := (f.f₀, f.f₁)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance homAddCommGroup (V W : Orbit B) : AddCommGroup (V ⟶ W) :=
  (homEquiv V W).addCommGroup

@[simp] theorem add_f₀ {V W : Orbit B} (f g : V ⟶ W) : (f + g).f₀ = f.f₀ + g.f₀ := rfl
@[simp] theorem add_f₁ {V W : Orbit B} (f g : V ⟶ W) : (f + g).f₁ = f.f₁ + g.f₁ := rfl
@[simp] theorem zero_f₀ {V W : Orbit B} : (0 : V ⟶ W).f₀ = 0 := rfl
@[simp] theorem zero_f₁ {V W : Orbit B} : (0 : V ⟶ W).f₁ = 0 := rfl

section Module

variable (k : Type w) [Semiring k] [Linear k C]

instance homModule (V W : Orbit B) : Module k (V ⟶ W) :=
  (homEquiv V W).module k

@[simp] theorem smul_f₀ {V W : Orbit B} (c : k) (f : V ⟶ W) : (c • f).f₀ = c • f.f₀ := rfl
@[simp] theorem smul_f₁ {V W : Orbit B} (c : k) (f : V ⟶ W) : (c • f).f₁ = c • f.f₁ := rfl

end Module

/-- The morphism of the orbit category given by a morphism of `C`: no twisted part. -/
def inc {V W : C} (f : V ⟶ W) : (of V : Orbit B) ⟶ of W := ⟨f, 0⟩

@[simp] theorem inc_f₀ {V W : C} (f : V ⟶ W) : (inc f : (of V : Orbit B) ⟶ of W).f₀ = f := rfl
@[simp] theorem inc_f₁ {V W : C} (f : V ⟶ W) : (inc f : (of V : Orbit B) ⟶ of W).f₁ = 0 := rfl

/-- The morphism of the orbit category given by an identity of `C` is an identity. -/
theorem inc_id (V : C) : (inc (𝟙 V) : (of V : Orbit B) ⟶ of V) = 𝟙 _ := rfl

variable [MonoidalPreadditive C]

/-- The orbit category is a category. -/
instance category : Category (Orbit B) where
  id_comp f := by
    ext
    · simp [comp_f₀]
    · simp [comp_f₁]
  comp_id f := by
    ext
    · simp [comp_f₀]
    · simp [comp_f₁]
  assoc f g h := by
    ext
    · simp only [comp_f₀, comp_f₁, Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
        MonoidalPreadditive.add_whiskerRight, comp_whiskerRight, contract_naturality]
      abel
    · simp only [comp_f₀, comp_f₁, Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
        MonoidalPreadditive.add_whiskerRight, comp_whiskerRight, ← contract_tensor,
        contract_naturality]
      abel

/-- The orbit category is preadditive. -/
instance preadditive : Preadditive (Orbit B) where
  add_comp _ _ _ f f' g := by
    ext
    · simp only [comp_f₀, add_f₀, add_f₁, Preadditive.add_comp]
      abel
    · simp only [comp_f₁, add_f₀, add_f₁, Preadditive.add_comp]
      abel
  comp_add _ _ _ f g g' := by
    ext
    · simp only [comp_f₀, add_f₀, add_f₁, Preadditive.comp_add, Preadditive.add_comp,
        MonoidalPreadditive.add_whiskerRight]
      abel
    · simp only [comp_f₁, add_f₀, add_f₁, Preadditive.comp_add,
        MonoidalPreadditive.add_whiskerRight]
      abel

section Linear

variable (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- The orbit category of a linear monoidal category is linear. -/
instance linear : Linear k (Orbit B) where
  smul_comp _ _ _ c f g := by
    ext
    · simp only [comp_f₀, smul_f₀, smul_f₁, Linear.smul_comp, smul_add]
    · simp only [comp_f₁, smul_f₀, smul_f₁, Linear.smul_comp, smul_add]
  comp_smul _ _ _ f c g := by
    ext
    · simp only [comp_f₀, smul_f₀, smul_f₁, Linear.comp_smul, Linear.smul_comp, smul_add,
        MonoidalLinear.smul_whiskerRight]
    · simp only [comp_f₁, smul_f₀, smul_f₁, Linear.comp_smul, smul_add,
        MonoidalLinear.smul_whiskerRight]

end Linear

/-- The morphism of the orbit category given by a composite is the composite. -/
theorem inc_comp {V W U : C} (f : V ⟶ W) (g : W ⟶ U) :
    (inc (f ≫ g) : (of V : Orbit B) ⟶ of U) = inc f ≫ inc g := by
  ext
  · simp [comp_f₀]
  · simp [comp_f₁]

/-- The isomorphism of the orbit category given by an isomorphism of `C`. -/
def incIso {V W : C} (e : V ≅ W) : (of V : Orbit B) ≅ of W where
  hom := inc e.hom
  inv := inc e.inv
  hom_inv_id := by rw [← inc_comp, e.hom_inv_id, inc_id]
  inv_hom_id := by rw [← inc_comp, e.inv_hom_id, inc_id]

variable (B) in
/-- The functor from `C` to the orbit category: the identity on objects, and a morphism goes to
the morphism with that untwisted part and no twisted part. -/
def functor : C ⥤ Orbit B where
  obj := of
  map := inc
  map_id := inc_id
  map_comp := inc_comp

/-- The functor to the orbit category is faithful. -/
instance functor_faithful : (functor B).Faithful where
  map_injective h := congrArg Hom.f₀ h

/-- The functor to the orbit category is additive. -/
instance functor_additive : (functor B).Additive where
  map_add {V W} f g := by
    ext
    · rfl
    · exact (add_zero (0 : V ⟶ W ⊗ B.Z.1)).symm

end Preadditive

end Orbit

end TensorCat

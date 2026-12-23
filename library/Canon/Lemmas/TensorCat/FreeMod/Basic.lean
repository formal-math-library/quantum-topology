import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The category of free modules over an algebra of a monoidal category

Let `A` be an algebra (a monoid object) of a monoidal category `C`.  The category
`TensorCat.FreeMod A` of free right `A`-modules has the objects of `C`, and a morphism from `X`
to `Y` is a morphism `X ⟶ Y ⊗ A` of `C`: a morphism of right `A`-modules `X ⊗ A ⟶ Y ⊗ A` is
determined by its restriction to `X`.  Composition multiplies the two factors `A`.  This is
the Kleisli category of the monad `- ⊗ A`, written out so that the tensor product and the
linear structure can be put on it.

## Main definitions

* `TensorCat.FreeMod A`: the category of free right `A`-modules, with its `Category`,
  `Preadditive` and `Linear` instances.
* `TensorCat.FreeMod.inc`: the morphism `X ⟶ Y` of `FreeMod A` given by a morphism of `C`, and
  `TensorCat.FreeMod.free A : C ⥤ FreeMod A`, the free module functor.
* `TensorCat.FreeMod.act`: the action `(W ⊗ A) ⊗ A ⟶ W ⊗ A` of `A` on the free module on `W`.
-/

open CategoryTheory MonoidalCategory MonObj

universe w v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The category of free right modules over an algebra `A` of a monoidal category `C`: its
objects are those of `C`, and a morphism from `X` to `Y` is a morphism `X ⟶ Y ⊗ A` of `C`. -/
structure FreeMod (A : C) where
  /-- The free module on an object of `C`. -/
  of ::
  /-- The object of `C` that generates the free module. -/
  obj : C

namespace FreeMod

variable {A : C}

/-- A morphism of free `A`-modules from the free module on `X` to that on `Y`: a morphism
`X ⟶ Y ⊗ A` of `C`. -/
@[ext]
structure Hom (V W : FreeMod A) where
  /-- The morphism of `C` from the generating object to the free module. -/
  hom : V.obj ⟶ W.obj ⊗ A

variable [MonObj A]

/-- The action of `A` on the free module on `W`: the multiplication of the two factors `A`. -/
def act (A : C) [MonObj A] (W : C) : (W ⊗ A) ⊗ A ⟶ W ⊗ A :=
  (α_ W A A).hom ≫ W ◁ μ[A]

/-- The unit of the free module on `W`: the morphism `W ⟶ W ⊗ A` given by the unit of `A`. -/
def unit (A : C) [MonObj A] (W : C) : W ⟶ W ⊗ A :=
  (ρ_ W).inv ≫ W ◁ η[A]

/-- The action of `A` on free modules is natural in the generating object. -/
@[reassoc]
theorem act_naturality {V W : C} (h : V ⟶ W) :
    (h ▷ A) ▷ A ≫ act A W = act A V ≫ h ▷ A := by
  simp only [act, Category.assoc, associator_naturality_left_assoc, whisker_exchange]

/-- The unit of free modules is natural in the generating object. -/
@[reassoc]
theorem unit_naturality {V W : C} (h : V ⟶ W) : h ≫ unit A W = unit A V ≫ h ▷ A := by
  simp only [unit, Category.assoc, ← whisker_exchange, rightUnitor_inv_naturality_assoc]

/-- The action of `A` on a free module is associative. -/
@[reassoc]
theorem act_whiskerRight_act (W : C) :
    act A W ▷ A ≫ act A W = act A (W ⊗ A) ≫ act A W := by
  have h : act A W ▷ A ≫ act A W = (α_ W A A).hom ▷ A ≫ (α_ W (A ⊗ A) A).hom ≫
      W ◁ (μ[A] ▷ A ≫ μ[A]) := by
    simp only [act]
    monoidal
  rw [h, MonObj.mul_assoc]
  simp only [act]
  monoidal

/-- The unit of `A` acts trivially on a free module. -/
@[reassoc (attr := simp)]
theorem unit_act (W : C) : unit A (W ⊗ A) ≫ act A W = 𝟙 (W ⊗ A) := by
  have h : unit A (W ⊗ A) ≫ act A W = (ρ_ (W ⊗ A)).inv ≫ (α_ W A (𝟙_ C)).hom ≫
      W ◁ (A ◁ η[A] ≫ μ[A]) := by
    simp only [act, unit]
    monoidal
  rw [h, MonObj.mul_one]
  monoidal

/-- The action of `A` on the unit of a free module is the identity. -/
@[reassoc (attr := simp)]
theorem unit_whiskerRight_act (W : C) : unit A W ▷ A ≫ act A W = 𝟙 (W ⊗ A) := by
  have h : unit A W ▷ A ≫ act A W = (ρ_ W).inv ▷ A ≫ (α_ W (𝟙_ C) A).hom ≫
      W ◁ (η[A] ▷ A ≫ μ[A]) := by
    simp only [act, unit]
    monoidal
  rw [h, MonObj.one_mul]
  monoidal

/-- Whiskering the action of `A` on the left is the action on the tensor product. -/
theorem whiskerLeft_act (V W : C) :
    V ◁ act A W ≫ (α_ V W A).inv =
      (α_ V (W ⊗ A) A).inv ≫ (α_ V W A).inv ▷ A ≫ act A (V ⊗ W) := by
  simp only [act]
  monoidal

/-- Whiskering the unit of a free module on the left is the unit of the tensor product. -/
theorem whiskerLeft_unit (V W : C) : V ◁ unit A W ≫ (α_ V W A).inv = unit A (V ⊗ W) := by
  simp only [unit]
  monoidal

instance categoryStruct : CategoryStruct (FreeMod A) where
  Hom := Hom
  id V := ⟨unit A V.obj⟩
  comp {_ _ U} f g := ⟨f.hom ≫ g.hom ▷ A ≫ act A U.obj⟩

/-- The identity of the free module on `V` is the unit `V ⟶ V ⊗ A`. -/
@[simp] theorem id_hom (V : FreeMod A) : Hom.hom (𝟙 V) = unit A V.obj := rfl

/-- The composite of two morphisms of free modules: the first, then the second on the first factor,
then the multiplication of the two factors `A`. -/
theorem comp_hom {V W U : FreeMod A} (f : V ⟶ W) (g : W ⟶ U) :
    (f ≫ g).hom = f.hom ≫ g.hom ▷ A ≫ act A U.obj := rfl

/-- Two morphisms of free modules with the same morphism of `C` are equal. -/
@[ext]
theorem hom_ext {V W : FreeMod A} {f g : V ⟶ W} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- The free modules over `A` form a category. -/
instance category : Category (FreeMod A) where
  id_comp f := by
    ext
    rw [comp_hom, id_hom, ← unit_naturality_assoc, unit_act, Category.comp_id]
  comp_id f := by
    ext
    rw [comp_hom, id_hom, unit_whiskerRight_act, Category.comp_id]
  assoc f g h := by
    ext
    simp only [comp_hom, Category.assoc, comp_whiskerRight, act_whiskerRight_act,
      act_naturality_assoc]

/-- The morphisms of `FreeMod A` as morphisms of `C`. -/
def homEquiv (V W : FreeMod A) : (V ⟶ W) ≃ (V.obj ⟶ W.obj ⊗ A) where
  toFun f := f.hom
  invFun p := ⟨p⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The morphism of free modules given by a morphism of `C` between the generating
objects. -/
def inc {V W : C} (f : V ⟶ W) : (of V : FreeMod A) ⟶ of W := ⟨f ≫ unit A W⟩

/-- The morphism of free modules given by a morphism `f` of `C` is `f` followed by the unit. -/
theorem inc_hom {V W : C} (f : V ⟶ W) : (inc f : (of V : FreeMod A) ⟶ of W).hom = f ≫ unit A W :=
  rfl

/-- The morphism of free modules given by an identity of `C` is an identity. -/
@[simp]
theorem inc_id (V : C) : (inc (𝟙 V) : (of V : FreeMod A) ⟶ of V) = 𝟙 _ := by
  ext
  simp [inc_hom]

/-- A morphism of `C` followed by a morphism of free modules. -/
@[simp]
theorem inc_comp_hom {V W U : FreeMod A} (a : V.obj ⟶ W.obj) (g : W ⟶ U) :
    ((inc a : V ⟶ W) ≫ g).hom = a ≫ g.hom := by
  rw [comp_hom, inc_hom, Category.assoc, ← unit_naturality_assoc, unit_act, Category.comp_id]

/-- A morphism of free modules followed by a morphism of `C`. -/
@[simp]
theorem comp_inc_hom {V W U : FreeMod A} (f : V ⟶ W) (a : W.obj ⟶ U.obj) :
    (f ≫ (inc a : W ⟶ U)).hom = f.hom ≫ a ▷ A := by
  rw [comp_hom, inc_hom, comp_whiskerRight, Category.assoc, unit_whiskerRight_act,
    Category.comp_id]

/-- The morphism of free modules given by a composite is the composite. -/
theorem inc_comp {V W U : C} (f : V ⟶ W) (g : W ⟶ U) :
    (inc (f ≫ g) : (of V : FreeMod A) ⟶ of U) = inc f ≫ inc g := by
  ext
  rw [inc_comp_hom, inc_hom, inc_hom, Category.assoc]

/-- The isomorphism of free modules given by an isomorphism of `C`. -/
@[simps]
def incIso {V W : C} (e : V ≅ W) : (of V : FreeMod A) ≅ of W where
  hom := inc e.hom
  inv := inc e.inv
  hom_inv_id := by rw [← inc_comp, e.hom_inv_id, inc_id]
  inv_hom_id := by rw [← inc_comp, e.inv_hom_id, inc_id]

variable (A) in
/-- The free module functor from `C` to the category of free `A`-modules: the identity on
objects, and a morphism `f` goes to `f` followed by the unit of `A`. -/
@[simps]
def free : C ⥤ FreeMod A where
  obj := of
  map := inc
  map_id := inc_id
  map_comp := inc_comp

section Preadditive

variable [Preadditive C]

instance homAddCommGroup (V W : FreeMod A) : AddCommGroup (V ⟶ W) :=
  (homEquiv V W).addCommGroup

/-- The morphism of `C` of a sum of morphisms of free modules is the sum. -/
@[simp] theorem add_hom {V W : FreeMod A} (f g : V ⟶ W) : (f + g).hom = f.hom + g.hom := rfl
/-- The morphism of `C` of the zero morphism of free modules is zero. -/
@[simp] theorem zero_hom {V W : FreeMod A} : (0 : V ⟶ W).hom = 0 := rfl

/-- The morphism of free modules given by a sum of morphisms of `C`. -/
theorem inc_add {V W : C} (f g : V ⟶ W) :
    (inc (f + g) : (of V : FreeMod A) ⟶ of W) = inc f + inc g := by
  ext
  simp only [inc_hom, add_hom, Preadditive.add_comp]

section Module

variable (k : Type w) [Semiring k] [Linear k C]

instance homModule (V W : FreeMod A) : Module k (V ⟶ W) :=
  (homEquiv V W).module k

/-- The morphism of `C` of a scalar multiple of a morphism of free modules is the scalar
multiple. -/
@[simp] theorem smul_hom {V W : FreeMod A} (c : k) (f : V ⟶ W) : (c • f).hom = c • f.hom := rfl

/-- The morphisms of `FreeMod A` as morphisms of `C`, linearly. -/
def homLinearEquiv (V W : FreeMod A) : (V ⟶ W) ≃ₗ[k] (V.obj ⟶ W.obj ⊗ A) :=
  { homEquiv V W with
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- The morphism of free modules given by a multiple of a morphism of `C`. -/
theorem inc_smul {V W : C} (c : k) (f : V ⟶ W) :
    (inc (c • f) : (of V : FreeMod A) ⟶ of W) = c • inc f := by
  ext
  simp only [inc_hom, smul_hom, Linear.smul_comp]

end Module

variable [MonoidalPreadditive C]

/-- The category of free modules over an algebra of a preadditive monoidal category is
preadditive. -/
instance preadditive : Preadditive (FreeMod A) where
  add_comp _ _ _ f f' g := by
    ext
    simp only [comp_hom, add_hom, Preadditive.add_comp]
  comp_add _ _ _ f g g' := by
    ext
    simp only [comp_hom, add_hom, Preadditive.comp_add, Preadditive.add_comp,
      MonoidalPreadditive.add_whiskerRight]

/-- The free module functor is additive. -/
instance free_additive : (free A).Additive where
  map_add := inc_add _ _

section Linear

variable (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- The category of free modules over an algebra of a linear monoidal category is linear. -/
instance linear : Linear k (FreeMod A) where
  smul_comp _ _ _ c f g := by
    ext
    simp only [comp_hom, smul_hom, Linear.smul_comp]
  comp_smul _ _ _ f c g := by
    ext
    simp only [comp_hom, smul_hom, Linear.comp_smul, Linear.smul_comp,
      MonoidalLinear.smul_whiskerRight]

end Linear

end Preadditive

end FreeMod

end TensorCat

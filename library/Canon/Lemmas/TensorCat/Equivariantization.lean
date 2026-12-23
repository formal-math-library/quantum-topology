/-
Formulas for the tensor product of equivariant objects, and the forgetful functor.
-/
import Canon.TensorCat.Equivariantization.Monoidal
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The equivariantization: formulas and the forgetful functor

For an action `T` of a group on a monoidal category `C`:

* the underlying object, structure isomorphisms and underlying morphisms of the tensor
  product, the unit, the associator and the unitors of `TensorCat.Equivariant T`;
* `TensorCat.Equivariant.forgetMonoidal`: the forgetful functor to `C` is monoidal, with
  identities as structure isomorphisms;
* when `C` is preadditive (linear) and the functors of the action are additive (linear),
  the forgetful functor is additive (linear), and the tensor product of `Equivariant T` is
  additive (linear) in each variable when that of `C` is.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

universe w w' v u

namespace Equivariant

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {T : GroupAction G C}

/-- The underlying object of a tensor product of equivariant objects is the tensor product of the
underlying objects. -/
@[simp]
theorem tensorObj_obj (X Y : Equivariant T) : (X ⊗ Y).obj = X.obj ⊗ Y.obj :=
  rfl

/-- The structure isomorphisms of a tensor product of equivariant objects: the comparison map of the
functor of `g`, then the tensor product of the structure isomorphisms of the factors. -/
theorem tensorObj_u_hom (X Y : Equivariant T) (g : G) :
    ((X ⊗ Y).u g).hom = δ (T.F g) X.obj Y.obj ≫ ((X.u g).hom ⊗ₘ (Y.u g).hom) :=
  rfl

/-- The underlying object of the unit of the equivariantization is the unit of `C`. -/
@[simp]
theorem tensorUnit_obj : (𝟙_ (Equivariant T)).obj = 𝟙_ C :=
  rfl

/-- The structure isomorphisms of the unit of the equivariantization are the unit comparison maps of
the functors of the action. -/
theorem tensorUnit_u_hom (g : G) : ((𝟙_ (Equivariant T)).u g).hom = η (T.F g) :=
  rfl

/-- The underlying morphism of a left whiskering is the left whiskering of the underlying morphism.
-/
@[simp]
theorem whiskerLeft_val (X : Equivariant T) {Y Z : Equivariant T} (f : Y ⟶ Z) :
    (X ◁ f).1 = X.obj ◁ f.1 :=
  rfl

/-- The underlying morphism of a right whiskering is the right whiskering of the underlying
morphism. -/
@[simp]
theorem whiskerRight_val {X Y : Equivariant T} (f : X ⟶ Y) (Z : Equivariant T) :
    (f ▷ Z).1 = f.1 ▷ Z.obj :=
  rfl

/-- The underlying morphism of a tensor product of morphisms is the tensor product of the underlying
morphisms. -/
@[simp]
theorem tensorHom_val {X Y X' Y' : Equivariant T} (f : X ⟶ Y) (f' : X' ⟶ Y') :
    (f ⊗ₘ f').1 = f.1 ⊗ₘ f'.1 :=
  (tensorHom_def f.1 f'.1).symm

/-- The underlying morphism of the associator of equivariant objects is the associator of the
underlying objects. -/
@[simp]
theorem associator_hom_val (X Y Z : Equivariant T) :
    (α_ X Y Z).hom.1 = (α_ X.obj Y.obj Z.obj).hom :=
  rfl

/-- The underlying morphism of the inverse associator of equivariant objects is the inverse
associator of the underlying objects. -/
@[simp]
theorem associator_inv_val (X Y Z : Equivariant T) :
    (α_ X Y Z).inv.1 = (α_ X.obj Y.obj Z.obj).inv :=
  rfl

/-- The underlying morphism of the left unitor of an equivariant object is the left unitor of the
underlying object. -/
@[simp]
theorem leftUnitor_hom_val (X : Equivariant T) : (λ_ X).hom.1 = (λ_ X.obj).hom :=
  rfl

/-- The underlying morphism of the inverse left unitor of an equivariant object is the inverse left
unitor of the underlying object. -/
@[simp]
theorem leftUnitor_inv_val (X : Equivariant T) : (λ_ X).inv.1 = (λ_ X.obj).inv :=
  rfl

/-- The underlying morphism of the right unitor of an equivariant object is the right unitor of the
underlying object. -/
@[simp]
theorem rightUnitor_hom_val (X : Equivariant T) : (ρ_ X).hom.1 = (ρ_ X.obj).hom :=
  rfl

/-- The underlying morphism of the inverse right unitor of an equivariant object is the inverse
right unitor of the underlying object. -/
@[simp]
theorem rightUnitor_inv_val (X : Equivariant T) : (ρ_ X).inv.1 = (ρ_ X.obj).inv :=
  rfl

/-- The forgetful functor from the equivariantization is monoidal, with identities as
structure isomorphisms. -/
instance forgetMonoidal : (forget T).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f X => by
        change f.1 ▷ X.obj ≫ 𝟙 _ = 𝟙 _ ≫ f.1 ▷ X.obj
        rw [Category.id_comp, Category.comp_id]
      μIso_hom_natural_right := fun X f => by
        change X.obj ◁ f.1 ≫ 𝟙 _ = 𝟙 _ ≫ X.obj ◁ f.1
        rw [Category.id_comp, Category.comp_id]
      associativity := fun X Y Z => by
        change 𝟙 (X.obj ⊗ Y.obj) ▷ Z.obj ≫ 𝟙 _ ≫ (α_ X.obj Y.obj Z.obj).hom =
          (α_ X.obj Y.obj Z.obj).hom ≫ X.obj ◁ 𝟙 (Y.obj ⊗ Z.obj) ≫ 𝟙 _
        simp
      left_unitality := fun X => by
        change (λ_ X.obj).hom = 𝟙 (𝟙_ C) ▷ X.obj ≫ 𝟙 _ ≫ (λ_ X.obj).hom
        simp
      right_unitality := fun X => by
        change (ρ_ X.obj).hom = X.obj ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ X.obj).hom
        simp }

/-- The tensor comparison maps of the forgetful functor are identities. -/
theorem forget_μ (X Y : Equivariant T) : μ (forget T) X Y = 𝟙 (X.obj ⊗ Y.obj) :=
  rfl

/-- The unit comparison map of the forgetful functor is the identity. -/
theorem forget_ε : ε (forget T) = 𝟙 (𝟙_ C) :=
  rfl

section Preadditive

variable [Preadditive C] [∀ g, (T.F g).Additive]

/-- The underlying morphism of the zero morphism of equivariant objects is zero. -/
@[simp]
theorem zero_val (X Y : Equivariant T) : (0 : X ⟶ Y).1 = 0 :=
  rfl

/-- The underlying morphism of a sum of morphisms of equivariant objects is the sum of the
underlying morphisms. -/
@[simp]
theorem add_val {X Y : Equivariant T} (f f' : X ⟶ Y) : (f + f').1 = f.1 + f'.1 :=
  rfl

/-- The underlying morphism of the negative of a morphism of equivariant objects is the negative of
the underlying morphism. -/
@[simp]
theorem neg_val {X Y : Equivariant T} (f : X ⟶ Y) : (-f).1 = -f.1 :=
  rfl

/-- The forgetful functor from the equivariantization is additive. -/
instance forget_additive : (forget T).Additive where

/-- The tensor product of equivariant objects is additive in each variable when that of the
underlying category is. -/
instance monoidalPreadditiveB [MonoidalPreadditive C] : MonoidalPreadditive (Equivariant T) where
  whiskerLeft_zero := Subtype.ext MonoidalPreadditive.whiskerLeft_zero
  zero_whiskerRight := Subtype.ext MonoidalPreadditive.zero_whiskerRight
  whiskerLeft_add f f' := Subtype.ext (MonoidalPreadditive.whiskerLeft_add f.1 f'.1)
  add_whiskerRight f f' := Subtype.ext (MonoidalPreadditive.add_whiskerRight f.1 f'.1)

end Preadditive

section Linear

variable (k : Type w') [Semiring k] [Preadditive C] [Linear k C] [∀ g, (T.F g).Additive]
  [∀ g, (T.F g).Linear k]

/-- The underlying morphism of a scalar multiple of a morphism of equivariant objects is the scalar
multiple of the underlying morphism. -/
@[simp]
theorem smul_val {X Y : Equivariant T} (a : k) (f : X ⟶ Y) : (a • f).1 = a • f.1 :=
  rfl

/-- The forgetful functor from the equivariantization is linear. -/
instance forget_linear : (forget T).Linear k where

/-- The tensor product of equivariant objects is linear in each variable when that of the
underlying category is. -/
instance monoidalLinear [MonoidalPreadditive C] [MonoidalLinear k C] :
    MonoidalLinear k (Equivariant T) where
  whiskerLeft_smul X _ _ a f := Subtype.ext (MonoidalLinear.whiskerLeft_smul X.obj a f.1)
  smul_whiskerRight a _ _ f X := Subtype.ext (MonoidalLinear.smul_whiskerRight a f.1 X.obj)

end Linear

end Equivariant

end TensorCat

/-
Linear structures on categories with shrunk spaces of morphisms.
-/
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Shrinking the spaces of morphisms of a linear category

The category with the same objects and shrunk spaces of morphisms of a linear category is linear,
and so is the functor to it.

## Main definitions

* `TensorCat.shrinkHomsLinear`: the linear structure.
-/

universe w w' v u

open CategoryTheory

namespace TensorCat

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [LocallySmall.{w'} C]

/-- The scalar multiplication on the shrunk spaces of morphisms of a linear category: the
scalar multiplication of the category, read through the bijections with the spaces of
morphisms. -/
noncomputable local instance shrinkHomsSMul (X Y : ShrinkHoms.{u} C) : SMul k (X ⟶ Y) :=
  ⟨fun a f => (ShrinkHoms.functor C).map (a • (ShrinkHoms.inverse C).map f)⟩

/-- The functor from the category with shrunk spaces of morphisms back to the category
commutes with the scalar multiplications. -/
theorem shrinkHoms_inverse_map_smul {X Y : ShrinkHoms.{u} C} (a : k) (f : X ⟶ Y) :
    (ShrinkHoms.inverse C).map (a • f) = a • (ShrinkHoms.inverse C).map f :=
  Equiv.symm_apply_apply _ _

/-- The linear structure on the category with shrunk spaces of morphisms of a linear
category. -/
noncomputable local instance shrinkHomsLinear : Linear k (ShrinkHoms.{u} C) where
  homModule X Y :=
    Function.Injective.module k ((ShrinkHoms.inverse C).mapAddHom (X := X) (Y := Y))
      (ShrinkHoms.inverse C).map_injective (fun a f => shrinkHoms_inverse_map_smul k C a f)
  smul_comp X Y Z a f g := (ShrinkHoms.inverse C).map_injective (by
    rw [Functor.map_comp, shrinkHoms_inverse_map_smul, shrinkHoms_inverse_map_smul,
      Functor.map_comp, Linear.smul_comp])
  comp_smul X Y Z f a g := (ShrinkHoms.inverse C).map_injective (by
    rw [Functor.map_comp, shrinkHoms_inverse_map_smul, shrinkHoms_inverse_map_smul,
      Functor.map_comp, Linear.comp_smul])

/-- The functor from a linear category to the category with shrunk spaces of morphisms is
linear. -/
instance shrinkHoms_functor_linear : (ShrinkHoms.functor.{w'} C).Linear k where
  map_smul f a := (ShrinkHoms.inverse C).map_injective (by
    have h : ∀ {X Y : C} (g : X ⟶ Y),
        (ShrinkHoms.inverse C).map ((ShrinkHoms.functor C).map g) = g := fun g =>
      Equiv.symm_apply_apply _ _
    rw [shrinkHoms_inverse_map_smul, h, h]
    rfl)

end TensorCat

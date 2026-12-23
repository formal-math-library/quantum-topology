/-
Module categories used as examples: the regular one and the zero one.
-/
import Canon.TensorCat.ModuleCategory
import Canon.Lemmas.TensorCat.ModuleCategory
import Canon.Lemmas.TensorCat.ModuleEndRegular
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.ZeroBimodule
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The regular and the zero module category

Instances for the examples of module categories:

* `TensorCat.isModuleCategory_self`: a multitensor category is a module category over itself;
* `TensorCat.instIsTensorFGModuleCat`, `TensorCat.instSimpleUnitFGModuleCat`: the
  finite-dimensional vector spaces over a field form a tensor category with simple unit object;
* `TensorCat.zeroCatLeftAction`, `TensorCat.isModuleCategory_zeroCat`: the zero category with
  the trivial action is a module category over every linear monoidal category.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂ u

/-- A multitensor category is a module category over itself. -/
instance isModuleCategory_self (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsMultitensor k C] :
    IsModuleCategory k C C := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
  exact
    { toIsLocallyFinite := inferInstance
      toActionLinear := actionLinear_self k C
      preservesFiniteLimits_actionRight := fun m => preservesFiniteLimits_tensorRight m
      preservesFiniteColimits_actionRight := fun m => preservesFiniteColimits_tensorRight m }

/-- The finite-dimensional vector spaces over a field form a tensor category. -/
instance instIsTensorFGModuleCat (k : Type u) [Field k] : IsTensor k (FGModuleCat.{u} k) :=
  fgModuleCat_isTensor

/-- The unit object of the finite-dimensional vector spaces, the ground field, is simple. -/
instance instSimpleUnitFGModuleCat (k : Type u) [Field k] : Simple (𝟙_ (FGModuleCat.{u} k)) :=
  fgModuleCat_simple_field

/-- The zero category with the trivial action of a monoidal category: every object acts as the
identity functor. -/
instance zeroCatLeftAction (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] :
    MonoidalLeftAction C ZeroCat.{v₂, u₂} :=
  trivialLeftAction C ZeroCat

/-- The zero category is a module category over every linear monoidal category. -/
instance isModuleCategory_zeroCat (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] :
    IsModuleCategory k C ZeroCat.{v₂, u₂} where
  toIsLocallyFinite := (ZeroCat.isFiniteAbelian k).toIsLocallyFinite
  add_actionHomLeft _ _ _ := Subsingleton.elim _ _
  actionHomRight_add _ _ _ _ _ := Subsingleton.elim _ _
  smul_actionHomLeft _ _ _ _ _ := Subsingleton.elim _ _
  actionHomRight_smul _ _ _ _ _ := Subsingleton.elim _ _
  preservesFiniteLimits_actionRight _ := ⟨fun _ _ _ => ⟨⟨fun _ => ⟨ZeroCat.isLimit _⟩⟩⟩⟩
  preservesFiniteColimits_actionRight _ := ⟨fun _ _ _ => ⟨⟨fun _ => ⟨ZeroCat.isColimit _⟩⟩⟩⟩

end TensorCat

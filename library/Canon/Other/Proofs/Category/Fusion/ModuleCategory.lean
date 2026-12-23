import Canon.Other.Proofs.Category.Fusion.Basic
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Module categories

A module category over a linear monoidal category `C` is a linear category `M` with Mathlib's
`MonoidalLeftAction C M`, subject to conditions on the action stated here as `Prop` classes.

## Main definitions

* `Canon.IsBilinearAction R C M`: the action is `R`-bilinear on morphisms.
* `Canon.IsModuleCategory k C M`: a module category over a multitensor category.
* `Canon.IsExactModuleCategory k C M`: the action sends projectives of `C` to projectives of `M`.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits

namespace Canon

universe w v₁ v₂ u₁ u₂

/-- A left action of `C` on `M` is bilinear when acting on morphisms is additive and `R`-linear
in the morphism of `C` and in the morphism of `M`.

-/
class IsBilinearAction (R : Type w) [Semiring R] (C : Type u₁) [Category.{v₁} C] [Preadditive C]
    [Linear R C] [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear R M]
    [MonoidalLeftAction C M] : Prop where
  /-- Additivity in the morphism of `C`. -/
  add_actionHomLeft : ∀ {c c' : C} (f g : c ⟶ c') (m : M), (f + g) ⊵ₗ m = f ⊵ₗ m + g ⊵ₗ m
  /-- Linearity in the morphism of `C`. -/
  smul_actionHomLeft : ∀ (r : R) {c c' : C} (f : c ⟶ c') (m : M), (r • f) ⊵ₗ m = r • f ⊵ₗ m
  /-- Additivity in the morphism of `M`. -/
  actionHomRight_add : ∀ (c : C) {m m' : M} (f g : m ⟶ m'), c ⊴ₗ (f + g) = c ⊴ₗ f + c ⊴ₗ g
  /-- Linearity in the morphism of `M`. -/
  actionHomRight_smul : ∀ (r : R) (c : C) {m m' : M} (f : m ⟶ m'), c ⊴ₗ (r • f) = r • c ⊴ₗ f

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Abelian M] [Linear k M]
  [MonoidalLeftAction C M]

/-- A module category over `C`: a locally finite `k`-linear abelian category with a left action
of `C` which is bilinear on morphisms and exact in the object of `C`.


-/
class IsModuleCategory : Prop extends IsBilinearAction k C M, IsLocallyFinite k M where
  /-- For a fixed object of `M` the action is left exact in the object of `C`. -/
  preservesFiniteLimits : ∀ m : M, PreservesFiniteLimits (actionRight C m)
  /-- For a fixed object of `M` the action is right exact in the object of `C`. -/
  preservesFiniteColimits : ∀ m : M, PreservesFiniteColimits (actionRight C m)

/-- An exact module category: the action of a projective object of `C` on any object of `M` gives
a projective object of `M`.


-/
class IsExactModuleCategory : Prop extends IsModuleCategory k C M where
  /-- A projective object acts into the projective objects. -/
  projective_actionObj : ∀ (P : C) [Projective P] (m : M), Projective (P ⊙ₗ m : M)

end Canon

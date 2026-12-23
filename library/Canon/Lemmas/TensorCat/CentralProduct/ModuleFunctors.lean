/-
The tensor products with a fixed object as module functors for the actions on a monoidal bimodule.
-/
import Canon.Lemmas.CategoryTheory.CentralActionLinear
import Canon.TensorCat.CentralBimoduleAction

/-!
# Tensoring in a monoidal bimodule commutes with the actions

Let `P` be a monoidal `A`–`B`-bimodule with functor `φ`. For a fixed object `X` of `P` the functors
`X ⊗ -` and `- ⊗ X` commute with the right action `x ⊗ φ (𝟙, b)` of `B` and with the left action
`φ (a, 𝟙) ⊗ x` of `A`.
-/

noncomputable section

namespace TensorCat.CentralBimodule

open CategoryTheory MonoidalCategory

universe w v u

attribute [local instance] endofunctorMonoidalCategory sectLUnitMonoidal sectRUnitMonoidal
attribute [local instance] leftAction rightAction

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A] [BraidedCategory A] {B : Type u} [Category.{v} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B]
  (P : CentralBimodule.{w, v, u} k A B)

/-- The functor `a ↦ φ (a, 𝟙)` of a monoidal bimodule, to Mathlib's centre. -/
def leftCenter : A ⥤ Center P.carrier := P.left

/-- The functor `b ↦ φ (𝟙, b)` of a monoidal bimodule, to Mathlib's centre. -/
def rightCenter : B ⥤ Center P.carrier := P.right

instance : P.leftCenter.Monoidal := inferInstanceAs P.left.Monoidal

instance : P.rightCenter.Monoidal := inferInstanceAs P.right.Monoidal

/-- `- ⊗ X` commutes with the right action: the half-braiding of `φ (𝟙, b)` moves it across `X`. -/
@[instance_reducible]
def tensorRightRightLinear (X : P.carrier) : (tensorRight X).RightLinear B :=
  Center.tensorRightRightLinear P.rightCenter X

/-- `X ⊗ -` commutes with the right action by the inverse associator. -/
@[instance_reducible]
def tensorLeftRightLinear (X : P.carrier) : (tensorLeft X).RightLinear B :=
  Center.tensorLeftRightLinear P.rightCenter X

/-- `- ⊗ X` commutes with the left action by the associator. -/
@[instance_reducible]
def tensorRightLeftLinear (X : P.carrier) : (tensorRight X).LeftLinear A :=
  Center.tensorRightLeftLinear P.leftCenter X

/-- `X ⊗ -` commutes with the left action: the half-braiding of `φ (a, 𝟙)` moves it across `X`. -/
@[instance_reducible]
def tensorLeftLeftLinear (X : P.carrier) : (tensorLeft X).LeftLinear A :=
  Center.tensorLeftLeftLinear P.leftCenter X

end TensorCat.CentralBimodule

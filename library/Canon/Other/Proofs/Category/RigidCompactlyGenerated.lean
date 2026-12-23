import Mathlib.Algebra.Field.Defs
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.LocallyPresentable

/-!
# Rigid compactly generated braided tensor categories

Braided tensor categories among compactly generated presentable linear categories, with
cocontinuous functors keeping compact objects, are rigid when their compact objects have duals.
-/

universe w v u

namespace Canon

open CategoryTheory Limits MonoidalCategory

/-- A rigid braided tensor category among compactly generated presentable `k`-linear categories: a
`k`-linear braided monoidal category which is compactly generated, with bilinear tensor product
cocontinuous in each variable and keeping compact objects, compact unit, and a left and a right
dual of every compact object.


-/
class IsRigidCompactlyGenerated (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [BraidedCategory C] : Prop where
  /-- The category is compactly generated. -/
  isLocallyFinitelyPresentable : IsLocallyFinitelyPresentable.{v} C
  /-- Tensoring on the left is cocontinuous. -/
  preservesColimits_tensorLeft : ∀ X : C, PreservesColimitsOfSize.{v, v} (tensorLeft X)
  /-- Tensoring on the right is cocontinuous. -/
  preservesColimits_tensorRight : ∀ X : C, PreservesColimitsOfSize.{v, v} (tensorRight X)
  /-- The unit is compact. -/
  isFinitelyPresentable_unit : IsFinitelyPresentable.{v} (𝟙_ C)
  /-- The tensor product of compact objects is compact. -/
  isFinitelyPresentable_tensor : ∀ X Y : C, IsFinitelyPresentable.{v} X →
    IsFinitelyPresentable.{v} Y → IsFinitelyPresentable.{v} (X ⊗ Y)
  /-- Compact objects have both duals. -/
  hasDuals_of_compact : ∀ X : C, IsFinitelyPresentable.{v} X →
    Nonempty (HasLeftDual X) ∧ Nonempty (HasRightDual X)

end Canon

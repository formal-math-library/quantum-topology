import Canon.Other.Proofs.Category.IndFiniteSemisimple
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Fusion categories as cocomplete tensor categories

The cocomplete versions of multifusion and fusion categories: tensor categories in presentable
linear categories which are ind-completions of finite semisimple categories and in which every
compact object has both duals. A braided fusion category is one with a braiding.
-/

universe w v u

namespace Canon

open CategoryTheory Limits MonoidalCategory

/-- A cocomplete multifusion category: a linear monoidal category which is the ind-completion of
a finite semisimple category, with tensor product cocontinuous in each variable, in which every
compact object has a left and a right dual.


-/
class IsIndMultifusionCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] : Prop
    extends IsIndFiniteSemisimple k C where
  preservesColimits_tensorLeft : ∀ X : C, PreservesColimitsOfSize.{v, v} (tensorLeft X)
  preservesColimits_tensorRight : ∀ X : C, PreservesColimitsOfSize.{v, v} (tensorRight X)
  hasDuals_of_compact : ∀ X : C, IsFinitelyPresentable.{v} X →
    Nonempty (HasLeftDual X) ∧ Nonempty (HasRightDual X)

/-- A fusion category in the cocomplete sense: a cocomplete multifusion category whose unit
object is simple, with the scalars as its only endomorphisms.


-/
class IsIndFusionCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] : Prop
    extends IsIndMultifusionCategory k C where
  simple_unit : Simple (𝟙_ C)
  end_unit : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, c • 𝟙 (𝟙_ C) = f

end Canon

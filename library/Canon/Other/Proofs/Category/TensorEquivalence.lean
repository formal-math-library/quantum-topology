import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Equivalences of linear monoidal categories

Two linear monoidal categories are tensor equivalent if some linear monoidal functor between them
is an equivalence of categories, and braided tensor equivalent if this functor can moreover be
chosen to respect the braidings.
-/

universe w v₁ v₂ u₁ u₂

namespace Canon

open CategoryTheory

variable (k : Type w) [Semiring k]
  (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- Two `k`-linear monoidal categories are tensor equivalent if there is a `k`-linear monoidal
functor between them which is an equivalence of categories.

-/
def TensorEquivalent : Prop :=
  ∃ (F : C ⥤ D) (_ : F.Monoidal),
    F.Additive ∧ Functor.Linear k F ∧ F.IsEquivalence

/-- Two `k`-linear braided monoidal categories are braided tensor equivalent if there is a braided
monoidal functor between them which is an equivalence of categories. As for every equivalence of
`k`-linear categories, the functor is required to be additive and `k`-linear.

-/
def BraidedTensorEquivalent [BraidedCategory C] [BraidedCategory D] : Prop :=
  ∃ (F : C ⥤ D) (_ : F.Braided),
    F.Additive ∧ Functor.Linear k F ∧ F.IsEquivalence

end Canon

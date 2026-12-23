import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Simple
import Canon.Other.Proofs.Category.Pivotal

/-!
# Pivotal categories with positive dimensions

Over the complex numbers a pivotal structure may give every simple object a positive real
dimension, as the canonical spherical structure of a pseudo-unitary fusion category does.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategory C]

/-- All simple objects have positive real dimension: the dimension of each is a positive real
multiple of the identity of the unit object, as for the canonical spherical structure of a
pseudo-unitary fusion category.


-/
def HasPositiveDimensions : Prop :=
  ∀ X : C, Simple X → ∃ r : ℝ, 0 < r ∧ catDim X = (r : ℂ) • 𝟙 (𝟙_ C)

end Canon

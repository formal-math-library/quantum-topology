import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Separable algebra objects

An algebra object of a monoidal category is separable if its multiplication has a section that is
a map of bimodules. For the category of modules over a commutative ring this is the classical
notion of separable algebra.
-/

open CategoryTheory MonoidalCategory MonObj

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An algebra object `A` is separable if its multiplication `A ⊗ A ⟶ A` has a section
`A ⟶ A ⊗ A` which commutes with multiplication by `A` on the left and on the right, `A` acting on
the outer factors of `A ⊗ A`.


-/
def IsSeparableAlgebraObject (A : C) [MonObj A] : Prop :=
  ∃ s : A ⟶ A ⊗ A,
    s ≫ μ = 𝟙 A ∧
    μ ≫ s = (A ◁ s) ≫ (α_ A A A).inv ≫ (μ ▷ A) ∧
    μ ≫ s = (s ▷ A) ≫ (α_ A A A).hom ≫ (A ◁ μ)

end Canon

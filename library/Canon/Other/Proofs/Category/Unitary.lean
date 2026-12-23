import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Unitary monoidal and braided categories

A unitary structure on a `ℂ`-linear monoidal category is an antilinear involutive dagger which is
positive, compatible with the tensor product, and makes the coherence isomorphisms unitary; on a
braided category it moreover makes the braiding unitary.
-/

open CategoryTheory MonoidalCategory ComplexConjugate

namespace Canon

universe v u

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]

/-- A unitary structure on a `ℂ`-linear monoidal category: a dagger `f ↦ f†` reversing arrows
and fixing objects, antilinear, involutive and positive (`f ∘ f† = 0` forces `f = 0`),
multiplicative on tensor products, and sending associators and unitors to their inverses. A
fusion category with such a structure is a unitary fusion category.


-/
structure MonoidalUnitaryStructure where
  /-- The adjoint of a morphism. -/
  dagger : ∀ {X Y : C}, (X ⟶ Y) → (Y ⟶ X)
  /-- The dagger reverses composition. -/
  dagger_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), dagger (f ≫ g) = dagger g ≫ dagger f
  /-- The dagger is involutive. -/
  dagger_dagger : ∀ {X Y : C} (f : X ⟶ Y), dagger (dagger f) = f
  /-- The dagger is additive. -/
  dagger_add : ∀ {X Y : C} (f g : X ⟶ Y), dagger (f + g) = dagger f + dagger g
  /-- The dagger conjugates scalars. -/
  dagger_smul : ∀ {X Y : C} (z : ℂ) (f : X ⟶ Y), dagger (z • f) = conj z • dagger f
  /-- Positivity. -/
  eq_zero_of_dagger_comp_self : ∀ {X Y : C} (f : X ⟶ Y), dagger f ≫ f = 0 → f = 0
  /-- The dagger is monoidal. -/
  dagger_tensorHom : ∀ {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y'),
    dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g
  /-- Associators are unitary. -/
  dagger_associator : ∀ X Y Z : C, dagger (α_ X Y Z).hom = (α_ X Y Z).inv
  /-- Left unitors are unitary. -/
  dagger_leftUnitor : ∀ X : C, dagger (λ_ X).hom = (λ_ X).inv
  /-- Right unitors are unitary. -/
  dagger_rightUnitor : ∀ X : C, dagger (ρ_ X).hom = (ρ_ X).inv

/-- A unitary structure on a `ℂ`-linear braided monoidal category: a unitary structure on the
monoidal category which also sends braidings to their inverses.


-/
structure UnitaryStructure [BraidedCategory C] extends MonoidalUnitaryStructure C where
  /-- Braidings are unitary. -/
  dagger_braiding : ∀ X Y : C, dagger (β_ X Y).hom = (β_ X Y).inv

/-- A braided `ℂ`-linear category is unitary if it admits a unitary structure.


-/
def IsUnitary [BraidedCategory C] : Prop :=
  Nonempty (UnitaryStructure C)

end Canon

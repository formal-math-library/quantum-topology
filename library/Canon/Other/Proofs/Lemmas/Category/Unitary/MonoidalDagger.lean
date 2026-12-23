import Canon.Other.Proofs.Category.Unitary

/-!
# Monoidal daggers

A dagger on a linear monoidal category that is antilinear, involutive and monoidal, without any
positivity. Together with positivity it is a monoidal unitary structure; the category of modules
with Hermitian forms carries one, and positivity is then a property of its objects.

## Main definitions

* `Canon.MonoidalDagger`: the structure.
* `Canon.MonoidalDagger.toUnitaryStructure`: the unitary structure of a definite one.
-/

open CategoryTheory MonoidalCategory ComplexConjugate

noncomputable section

namespace Canon

universe v u

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]

/-- An antilinear involutive monoidal dagger, not assumed positive. -/
structure MonoidalDagger where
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
  /-- The dagger is monoidal. -/
  dagger_tensorHom : ∀ {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y'),
    dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g
  /-- Associators are unitary. -/
  dagger_associator : ∀ X Y Z : C, dagger (α_ X Y Z).hom = (α_ X Y Z).inv
  /-- Left unitors are unitary. -/
  dagger_leftUnitor : ∀ X : C, dagger (λ_ X).hom = (λ_ X).inv
  /-- Right unitors are unitary. -/
  dagger_rightUnitor : ∀ X : C, dagger (ρ_ X).hom = (ρ_ X).inv

namespace MonoidalDagger

variable {C} (U : MonoidalDagger C)

theorem dagger_id (X : C) : U.dagger (𝟙 X) = 𝟙 X := by
  have h := U.dagger_comp (U.dagger (𝟙 X)) (𝟙 X)
  rw [Category.comp_id, U.dagger_dagger, Category.comp_id] at h
  exact h.symm

theorem dagger_zero (X Y : C) : U.dagger (0 : X ⟶ Y) = 0 := by
  simpa using U.dagger_smul 0 (0 : X ⟶ Y)

/-- The unitary structure of a dagger without isotropic morphisms and with unitary braidings. -/
def toUnitaryStructure [BraidedCategory C]
    (h : ∀ {X Y : C} (f : X ⟶ Y), U.dagger f ≫ f = 0 → f = 0)
    (hβ : ∀ X Y : C, U.dagger (β_ X Y).hom = (β_ X Y).inv) : UnitaryStructure C :=
  { U with eq_zero_of_dagger_comp_self := h, dagger_braiding := hβ }

end MonoidalDagger

end Canon

end

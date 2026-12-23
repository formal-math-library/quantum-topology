/-
Calculations with the inner product of morphisms.
-/
import Canon.Published3.TensorCat.HomInner

/-!
# Calculations with the inner product of morphisms

The inner product of `f` and `g` is the number `c` with `f† ∘ g = c • 𝟙 S`.
-/

open CategoryTheory TensorCat DaggerCategory

namespace Published3

variable {C : Type*} [Category C] [Preadditive C] [Linear ℂ C] [DaggerCategory C] {S X : C}
  {hS : Function.Bijective (algebraMap ℂ (End S))} {f g : S ⟶ X}

/-- The number that the composite `f† ∘ g` is. -/
theorem homInner_eq_iff {c : ℂ} : homInner hS f g = c ↔ g ≫ dagger f = c • 𝟙 S :=
  (Equiv.ofBijective _ hS).symm_apply_eq

/-- The composite `f† ∘ g` is the inner product times the identity. -/
theorem comp_dagger_eq : g ≫ dagger f = homInner hS f g • 𝟙 S :=
  homInner_eq_iff.1 rfl

end Published3

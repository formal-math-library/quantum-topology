import Canon.Other.Proofs.Lemmas.Category.FiniteCategory.Separator

/-!
# Projective generators of finite categories

A finite category has a projective object from which finitely many morphisms reach every object:
a projective separator, with bases of its spaces of morphisms.

See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Section 1.8.
-/

open CategoryTheory Limits

namespace Canon

universe w v u

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [IsFiniteCategory k C]

include k

/-- A finite category has a projective object from which finitely many morphisms reach every given
object jointly epimorphically. -/
theorem exists_projective_generator :
    ∃ U : C, Projective U ∧ ∀ X : C, ∃ (n : ℕ) (s : Fin n → (U ⟶ X)), ∀ {Z : C} (f g : X ⟶ Z),
      (∀ i, s i ≫ f = s i ≫ g) → f = g := by
  obtain ⟨U, hU, hsep⟩ := exists_projective_separator k C
  exact ⟨U, hU, fun X ↦ ⟨_, Module.finBasis k (U ⟶ X), fun f g h ↦ sub_eq_zero.1
    (eq_zero_of_separator hsep _ (Module.finBasis k (U ⟶ X)) fun i ↦ by
      rw [Preadditive.comp_sub, sub_eq_zero]
      exact h i)⟩⟩

end Canon

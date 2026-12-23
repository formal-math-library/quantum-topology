import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Mathlib.Algebra.Algebra.Hom

/-!
# Universal arrows and actions of algebras

An algebra that acts on an object acts on the target of a universal arrow out of it, and the
actions are compatible with the factors of universal arrows for composites.

## Main results

* `CategoryTheory.Functor.IsUniversalArrowTo.exists_algHom`: the action on the target.
* `CategoryTheory.Functor.IsUniversalArrowTo.exists_factor`: factors of universal arrows.
-/

namespace CategoryTheory.Functor.IsUniversalArrowTo

variable {B C D : Type*} [Category* B] [Category* C] [Category* D]

/-- **An algebra that acts on an object acts on the target of a universal arrow** out of it. -/
theorem exists_algHom {k A : Type*} [CommRing k] [Semiring A] [Algebra k A] [Preadditive C]
    [CategoryTheory.Linear k C] [Preadditive D] [CategoryTheory.Linear k D] {G : D ⥤ C}
    [G.Additive] [G.Linear k] {M : C} {N : D} {η : M ⟶ G.obj N} (hη : G.IsUniversalArrowTo η)
    (α : A →ₐ[k] End M) :
    ∃ β : A →ₐ[k] End N, ∀ a, (α a : M ⟶ M) ≫ η = η ≫ G.map (β a : N ⟶ N) := by
  choose β hβ using fun a => (hη N).2 ((α a : M ⟶ M) ≫ η)
  dsimp at hβ
  have h (a) {φ : N ⟶ N} (hφ : η ≫ G.map φ = (α a : M ⟶ M) ≫ η) : β a = φ :=
    (hη N).1 ((hβ a).trans hφ.symm)
  refine ⟨AlgHom.ofLinearMap (B := End N)
    { toFun := β
      map_add' := fun a b => h _ ?_
      map_smul' := fun c a => h _ ?_ } (h _ ?_) fun a b => h _ ?_, fun a => (hβ a).symm⟩
  · rw [Functor.map_add, Preadditive.comp_add, hβ, hβ, _root_.map_add]
    exact (Preadditive.add_comp ..).symm
  · rw [Functor.map_smul, CategoryTheory.Linear.comp_smul, hβ, _root_.map_smul]
    exact (CategoryTheory.Linear.smul_comp ..).symm
  · rw [map_one]
    simp [End.one_def]
  · rw [map_mul]
    simp [End.mul_def, reassoc_of% hβ, hβ]

/-- **Factors of universal arrows**: a universal arrow for a composite of functors factors through
a universal arrow for the second one in one for the first one, compatibly with maps. -/
theorem exists_factor {G : D ⥤ C} {R : C ⥤ B} {P : D ⥤ B} (hP : P = G ⋙ R) {X : B} {M : C} {N : D}
    {σ : X ⟶ R.obj M} (hσ : R.IsUniversalArrowTo σ) {τ : X ⟶ P.obj N}
    (hτ : P.IsUniversalArrowTo τ) :
    ∃ η : M ⟶ G.obj N, G.IsUniversalArrowTo η ∧ ∀ (α : X ⟶ X) (γ : M ⟶ M) (β : N ⟶ N),
      α ≫ σ = σ ≫ R.map γ → α ≫ τ = τ ≫ P.map β → γ ≫ η = η ≫ G.map β := by
  subst hP
  obtain ⟨η, rfl : σ ≫ R.map η = τ⟩ := (hσ _).2 τ
  refine ⟨η, (comp_iff hσ η).1 hτ, fun α γ β h₁ h₂ => (hσ _).1 ?_⟩
  dsimp at h₂ ⊢
  rw [R.map_comp, ← reassoc_of% h₁, h₂, R.map_comp, Category.assoc]

end CategoryTheory.Functor.IsUniversalArrowTo

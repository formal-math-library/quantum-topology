/-
The two unit triangles of a bimodule action follow from its two pentagons and the naturality
of the middle associativity isomorphism.
-/
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# The triangles of a bimodule action follow from the pentagons

Let `A` act on `M` from the left and `B` from the right, and let
`γ a m b : (a ⊙ₗ m) ⊙ᵣ b ≅ a ⊙ₗ (m ⊙ᵣ b)` be a family of isomorphisms.

* `PrTensorLemmas.middleAssoc_triangle_left`: if `γ` is natural in `a` and in `m` and satisfies
  the pentagon against the associativity isomorphism of the left action, then
  `γ 1 m b ≫ λₗ (m ⊙ᵣ b) = λₗ m ⊵ᵣ b`.
* `PrTensorLemmas.middleAssoc_triangle_right`: if `γ` is natural in `m` and in `b` and satisfies
  the pentagon against the associativity isomorphism of the right action, then
  `γ a m 1 ≫ a ⊴ₗ ρᵣ m = ρᵣ (a ⊙ₗ m)`.

This is Kelly's argument for the unit of a monoidal category: acting by the unit object is a
faithful functor, and after acting by the unit the triangle is the pentagon at two unit objects
together with the unit triangle of the one-sided action.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction

variable {A B M : Type*} [Category A] [MonoidalCategory A] [Category B] [MonoidalCategory B]
  [Category M] [MonoidalLeftAction A M] [MonoidalRightAction B M]

/-- The triangle of a middle associativity isomorphism with the unit isomorphism of the left
action follows from its naturality and its pentagon against the left action. -/
theorem middleAssoc_triangle_left
    (γ : ∀ (a : A) (m : M) (b : B), (a ⊙ₗ m) ⊙ᵣ b ≅ a ⊙ₗ (m ⊙ᵣ b))
    (naturality_left : ∀ {a a' : A} (f : a ⟶ a') (m : M) (b : B),
      (f ⊵ₗ m) ⊵ᵣ b ≫ (γ a' m b).hom = (γ a m b).hom ≫ f ⊵ₗ (m ⊙ᵣ b))
    (naturality_mid : ∀ (a : A) {m m' : M} (g : m ⟶ m') (b : B),
      (a ⊴ₗ g) ⊵ᵣ b ≫ (γ a m' b).hom = (γ a m b).hom ≫ a ⊴ₗ (g ⊵ᵣ b))
    (pentagon_left : ∀ (a a' : A) (m : M) (b : B),
      (γ (a ⊗ a') m b).hom ≫ (αₗ a a' (m ⊙ᵣ b)).hom =
        (αₗ a a' m).hom ⊵ᵣ b ≫ (γ a (a' ⊙ₗ m) b).hom ≫ a ⊴ₗ (γ a' m b).hom)
    (m : M) (b : B) :
    (γ (𝟙_ A) m b).hom ≫ (λₗ (m ⊙ᵣ b)).hom = (λₗ m).hom ⊵ᵣ b := by
  have key : 𝟙_ A ⊴ₗ ((γ (𝟙_ A) m b).hom ≫ (λₗ (m ⊙ᵣ b)).hom) =
      𝟙_ A ⊴ₗ ((λₗ m).hom ⊵ᵣ b) := by
    rw [← cancel_epi ((αₗ (𝟙_ A) (𝟙_ A) m).hom ⊵ᵣ b ≫ (γ (𝟙_ A) (𝟙_ A ⊙ₗ m) b).hom)]
    calc ((αₗ (𝟙_ A) (𝟙_ A) m).hom ⊵ᵣ b ≫ (γ (𝟙_ A) (𝟙_ A ⊙ₗ m) b).hom) ≫
          𝟙_ A ⊴ₗ ((γ (𝟙_ A) m b).hom ≫ (λₗ (m ⊙ᵣ b)).hom)
        = ((αₗ (𝟙_ A) (𝟙_ A) m).hom ⊵ᵣ b ≫ (γ (𝟙_ A) (𝟙_ A ⊙ₗ m) b).hom ≫
            𝟙_ A ⊴ₗ (γ (𝟙_ A) m b).hom) ≫ 𝟙_ A ⊴ₗ (λₗ (m ⊙ᵣ b)).hom := by
          rw [MonoidalLeftAction.actionHomRight_comp]
          simp only [Category.assoc]
      _ = (γ (𝟙_ A ⊗ 𝟙_ A) m b).hom ≫ (ρ_ (𝟙_ A)).hom ⊵ₗ (m ⊙ᵣ b) := by
          rw [← pentagon_left, Category.assoc, MonoidalLeftAction.rightUnitor_actionHom]
      _ = ((ρ_ (𝟙_ A)).hom ⊵ₗ m) ⊵ᵣ b ≫ (γ (𝟙_ A) m b).hom := (naturality_left _ m b).symm
      _ = (αₗ (𝟙_ A) (𝟙_ A) m).hom ⊵ᵣ b ≫
            ((𝟙_ A ⊴ₗ (λₗ m).hom) ⊵ᵣ b ≫ (γ (𝟙_ A) m b).hom) := by
          rw [MonoidalLeftAction.rightUnitor_actionHom, MonoidalRightAction.comp_actionHomLeft,
            Category.assoc]
      _ = ((αₗ (𝟙_ A) (𝟙_ A) m).hom ⊵ᵣ b ≫ (γ (𝟙_ A) (𝟙_ A ⊙ₗ m) b).hom) ≫
            𝟙_ A ⊴ₗ ((λₗ m).hom ⊵ᵣ b) := by
          rw [naturality_mid, Category.assoc]
  have h₁ := MonoidalLeftAction.actionUnitIso_hom_naturality (C := A)
    ((γ (𝟙_ A) m b).hom ≫ (λₗ (m ⊙ᵣ b)).hom)
  have h₂ := MonoidalLeftAction.actionUnitIso_hom_naturality (C := A) ((λₗ[A] m).hom ⊵ᵣ b)
  rw [key] at h₁
  exact (cancel_epi (λₗ[A] ((𝟙_ A ⊙ₗ m) ⊙ᵣ b)).hom).1 (h₁.trans h₂.symm)

/-- The triangle of a middle associativity isomorphism with the unit isomorphism of the right
action follows from its naturality and its pentagon against the right action. -/
theorem middleAssoc_triangle_right
    (γ : ∀ (a : A) (m : M) (b : B), (a ⊙ₗ m) ⊙ᵣ b ≅ a ⊙ₗ (m ⊙ᵣ b))
    (naturality_mid : ∀ (a : A) {m m' : M} (g : m ⟶ m') (b : B),
      (a ⊴ₗ g) ⊵ᵣ b ≫ (γ a m' b).hom = (γ a m b).hom ≫ a ⊴ₗ (g ⊵ᵣ b))
    (naturality_right : ∀ (a : A) (m : M) {b b' : B} (h : b ⟶ b'),
      (a ⊙ₗ m) ⊴ᵣ h ≫ (γ a m b').hom = (γ a m b).hom ≫ a ⊴ₗ (m ⊴ᵣ h))
    (pentagon_right : ∀ (a : A) (m : M) (b b' : B),
      (γ a m (b ⊗ b')).hom ≫ a ⊴ₗ (αᵣ m b b').hom =
        (αᵣ (a ⊙ₗ m) b b').hom ≫ (γ a m b).hom ⊵ᵣ b' ≫ (γ a (m ⊙ᵣ b) b').hom)
    (a : A) (m : M) :
    (γ a m (𝟙_ B)).hom ≫ a ⊴ₗ (ρᵣ m).hom = (ρᵣ (a ⊙ₗ m)).hom := by
  have key : ((γ a m (𝟙_ B)).hom ≫ a ⊴ₗ (ρᵣ m).hom) ⊵ᵣ 𝟙_ B = (ρᵣ (a ⊙ₗ m)).hom ⊵ᵣ 𝟙_ B := by
    rw [← cancel_epi (αᵣ (a ⊙ₗ m) (𝟙_ B) (𝟙_ B)).hom, ← cancel_mono (γ a m (𝟙_ B)).hom]
    calc ((αᵣ (a ⊙ₗ m) (𝟙_ B) (𝟙_ B)).hom ≫
          ((γ a m (𝟙_ B)).hom ≫ a ⊴ₗ (ρᵣ m).hom) ⊵ᵣ 𝟙_ B) ≫ (γ a m (𝟙_ B)).hom
        = ((αᵣ (a ⊙ₗ m) (𝟙_ B) (𝟙_ B)).hom ≫ (γ a m (𝟙_ B)).hom ⊵ᵣ 𝟙_ B ≫
            (γ a (m ⊙ᵣ 𝟙_ B) (𝟙_ B)).hom) ≫ a ⊴ₗ ((ρᵣ m).hom ⊵ᵣ 𝟙_ B) := by
          rw [MonoidalRightAction.comp_actionHomLeft]
          simp only [Category.assoc]
          rw [naturality_mid]
      _ = (γ a m (𝟙_ B ⊗ 𝟙_ B)).hom ≫ a ⊴ₗ (m ⊴ᵣ (λ_ (𝟙_ B)).hom) := by
          rw [← pentagon_right, Category.assoc, ← MonoidalLeftAction.actionHomRight_comp,
            MonoidalRightAction.actionHom_leftUnitor]
      _ = (a ⊙ₗ m) ⊴ᵣ (λ_ (𝟙_ B)).hom ≫ (γ a m (𝟙_ B)).hom := (naturality_right a m _).symm
      _ = ((αᵣ (a ⊙ₗ m) (𝟙_ B) (𝟙_ B)).hom ≫ (ρᵣ (a ⊙ₗ m)).hom ⊵ᵣ 𝟙_ B) ≫
            (γ a m (𝟙_ B)).hom := by
          rw [MonoidalRightAction.actionHom_leftUnitor]
  have h₁ := MonoidalRightAction.actionUnitIso_hom_naturality (C := B)
    ((γ a m (𝟙_ B)).hom ≫ a ⊴ₗ (ρᵣ m).hom)
  have h₂ := MonoidalRightAction.actionUnitIso_hom_naturality (C := B) (ρᵣ[B] (a ⊙ₗ m)).hom
  rw [key] at h₁
  exact (cancel_epi (ρᵣ[B] ((a ⊙ₗ m) ⊙ᵣ 𝟙_ B)).hom).1 (h₁.trans h₂.symm)

end PrTensorLemmas

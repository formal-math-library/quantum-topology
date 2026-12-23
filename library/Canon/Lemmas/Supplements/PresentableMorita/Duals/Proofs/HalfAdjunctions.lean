import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Adjunctions from one triangle identity and a universal unit

Let `η : 𝟙 a ⟶ f ≫ g` and `ε : g ≫ f ⟶ 𝟙 b` satisfy the triangle identity of `f`.  Then `f` is a
left adjoint if `η` comes from some `η₀ : 𝟙 a ⟶ f ≫ g₀` such that all 2-morphisms from `g₀` to
itself that keep `η₀` are invertible.

## Main results

* `Supplements.nonempty_adjunction_of_left_triangle`
-/

universe w v u

open CategoryTheory Bicategory

namespace Supplements

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g g₀ : b ⟶ a}

/-- If the triangle identity of `f` holds, the other composite keeps the unit. -/
theorem unit_comp_rightZigzag (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b)
    (h : leftZigzag η ε = (λ_ _).hom ≫ (ρ_ _).inv) :
    η ≫ f ◁ ((ρ_ g).inv ≫ rightZigzag η ε ≫ (λ_ g).hom) = η := by
  calc
    _ = 𝟙 _ ⊗≫ (η ▷ 𝟙 a ≫ (f ≫ g) ◁ η) ⊗≫ f ◁ ε ▷ g ⊗≫ 𝟙 _ := by
      dsimp only [rightZigzag]; bicategory
    _ = 𝟙 _ ⊗≫ 𝟙 a ◁ η ⊗≫ leftZigzag η ε ▷ g ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; dsimp only [leftZigzag]; bicategory
    _ = η := by
      rw [h]; bicategory

/-- **One triangle identity suffices** if the unit comes from a rigid one. -/
theorem nonempty_adjunction_of_left_triangle {η : 𝟙 a ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 b}
    (h : leftZigzag η ε = (λ_ _).hom ≫ (ρ_ _).inv) {η₀ : 𝟙 a ⟶ f ≫ g₀} (φ : g₀ ⟶ g)
    (hφ : η₀ ≫ f ◁ φ = η) (h₀ : ∀ ψ : g₀ ⟶ g₀, η₀ ≫ f ◁ ψ = η₀ → IsIso ψ) :
    Nonempty (Bicategory.Adjunction f g₀) := by
  have hl : leftZigzag η₀ (φ ▷ f ≫ ε) = (λ_ _).hom ≫ (ρ_ _).inv := by
    rw [← h, ← hφ]
    dsimp only [leftZigzag]
    bicategory
  have hi := h₀ _ (unit_comp_rightZigzag η₀ _ hl)
  have : IsIso (rightZigzag η₀ (φ ▷ f ≫ ε)) := by
    have h' := (isIso_comp_left_iff (ρ_ g₀).inv _).1 hi
    exact (isIso_comp_right_iff _ (λ_ g₀).hom).1 h'
  refine ⟨⟨η₀, φ ▷ f ≫ ε, hl, ?_⟩⟩
  rw [← cancel_mono ((λ_ g₀).hom ≫ (ρ_ g₀).inv ≫ rightZigzag η₀ (φ ▷ f ≫ ε))]
  have h₂ := rightZigzag_idempotent_of_left_triangle η₀ _ hl
  simpa [bicategoricalComp] using h₂

end Supplements

import Canon.Other.Proofs.Lemmas.Category.Bicategory.Pseudofunctor.Three

/-!
# Pasting the five cells of a pentagon of readings

Five rebracketing cells of readings make a pentagon. Two exchanges reduce this to the equation of
the associahedron with its last edge extended along a 1-morphism, and that is the equation itself
followed by naturality in the last variable. A pseudofunctor is distributed over a rebracketing.
-/

namespace Canon

open CategoryTheory Bicategory

universe w v u w' v' u'

variable {B : Type u} [Bicategory.{w, v} B]

/-- The five rebracketings make a pentagon when their cores do. -/
theorem pentagon_pasting {o₀ o₁ o₂ o₃ o₄ o₅ o₆ p₁ : B}
    {u₁ : o₀ ⟶ o₁} {u₂ : o₁ ⟶ o₂} {u₃ : o₂ ⟶ o₃} {A₀ : o₃ ⟶ o₄} {R' : o₄ ⟶ o₅} {K : o₅ ⟶ o₆}
    {a₁ : B} {A₁ : o₂ ⟶ a₁} {e₁ : a₁ ⟶ o₄} {R'' : a₁ ⟶ o₅}
    {b₁ b₂ b₃ b₄ : B} {x₁ : o₄ ⟶ b₁} {y : b₁ ⟶ b₄} {z : b₄ ⟶ o₅}
    {y₁ : b₁ ⟶ b₂} {y₂ : b₂ ⟶ b₃} {y₃ : b₃ ⟶ b₄}
    {c₁ c₂ : B} {g₁ : a₁ ⟶ c₁} {g₂ : c₁ ⟶ c₂} {g₃ : c₂ ⟶ b₃} {W' : c₂ ⟶ o₅}
    {d₁ d₂ : B} {B₁ : o₁ ⟶ d₁} {B₂ : d₁ ⟶ d₂} {A₃ : d₂ ⟶ c₂}
    {f₁ f₂ f₃ : B} {C₁ : o₀ ⟶ f₁} {w : f₁ ⟶ d₁} {C₂ : f₁ ⟶ f₂} {w₂ : f₂ ⟶ d₂}
    {A₅ : f₂ ⟶ f₃} {A₆ : f₃ ⟶ b₃} {k₁ : B} {h₃ : f₃ ⟶ k₁} {A₇ : k₁ ⟶ b₄}
    {v₁ : o₀ ⟶ p₁} {v₂ : p₁ ⟶ o₃} {r₁ r₂ : B} {A₈ : p₁ ⟶ r₁} {A₉ : r₁ ⟶ b₁}
    {h₁ : r₁ ⟶ r₂} {A₁₀ : r₂ ⟶ b₂} {h₂ : r₂ ⟶ f₃}
    (N₂ : u₃ ≫ A₀ ⟶ A₁ ≫ e₁) (D : R' ≅ x₁ ≫ y ≫ z) (c : y ⟶ y₁ ≫ y₂ ≫ y₃)
    (η : e₁ ≫ x₁ ≫ y₁ ≫ y₂ ⟶ g₁ ≫ g₂ ≫ g₃) (D' : R'' ≅ g₁ ≫ g₂ ≫ W')
    (V : W' ≅ g₃ ≫ y₃ ≫ z)
    (K₂ : u₂ ≫ A₁ ≫ g₁ ≫ g₂ ⟶ B₁ ≫ B₂ ≫ A₃) (F₄ : u₁ ≫ B₁ ⟶ C₁ ≫ w)
    (I₄ : w ≫ B₂ ⟶ C₂ ≫ w₂) (P₅ : w₂ ≫ A₃ ≫ g₃ ⟶ A₅ ≫ A₆) (N₅ : A₆ ≫ y₃ ⟶ h₃ ≫ A₇)
    (P₀ : u₁ ≫ u₂ ≫ u₃ ⟶ v₁ ≫ v₂) (P₄ : v₂ ≫ A₀ ≫ x₁ ⟶ A₈ ≫ A₉)
    (M₁ : A₉ ≫ y₁ ⟶ h₁ ≫ A₁₀) (M₂ : A₁₀ ≫ y₂ ⟶ h₂ ≫ A₆)
    (P₉ : v₁ ≫ A₈ ≫ h₁ ≫ h₂ ⟶ C₁ ≫ C₂ ≫ A₅)
    (core : 𝟙 ((u₁ ≫ u₂ ≫ u₃) ≫ A₀ ≫ x₁ ≫ y₁ ≫ y₂) ⊗≫ u₁ ◁ u₂ ◁ N₂ ▷ (x₁ ≫ y₁ ≫ y₂) ⊗≫
        u₁ ◁ u₂ ◁ A₁ ◁ η ⊗≫ u₁ ◁ K₂ ▷ g₃ ⊗≫ F₄ ▷ (B₂ ≫ A₃ ≫ g₃) ⊗≫ C₁ ◁ I₄ ▷ (A₃ ≫ g₃) ⊗≫
        C₁ ◁ C₂ ◁ P₅ ⊗≫ 𝟙 (C₁ ≫ C₂ ≫ A₅ ≫ A₆) =
      𝟙 _ ⊗≫ P₀ ▷ (A₀ ≫ x₁ ≫ y₁ ≫ y₂) ⊗≫ v₁ ◁ P₄ ▷ (y₁ ≫ y₂) ⊗≫
        v₁ ◁ A₈ ◁ M₁ ▷ y₂ ⊗≫ v₁ ◁ A₈ ◁ h₁ ◁ M₂ ⊗≫ P₉ ▷ A₆ ⊗≫ 𝟙 _) :
    𝟙 ((u₁ ≫ u₂ ≫ u₃) ≫ A₀ ≫ R' ≫ K) ⊗≫ u₁ ◁ u₂ ◁ N₂ ▷ (R' ≫ K) ⊗≫
        u₁ ◁ u₂ ◁ A₁ ◁ (e₁ ◁ D.hom ⊗≫ e₁ ◁ x₁ ◁ c ▷ z ⊗≫ η ▷ (y₃ ≫ z) ⊗≫
          g₁ ◁ g₂ ◁ V.inv ⊗≫ D'.inv) ▷ K ⊗≫
        u₁ ◁ u₂ ◁ A₁ ◁ D'.hom ▷ K ⊗≫ u₁ ◁ K₂ ▷ (W' ≫ K) ⊗≫ F₄ ▷ (B₂ ≫ A₃ ≫ W' ≫ K) ⊗≫
        C₁ ◁ I₄ ▷ (A₃ ≫ W' ≫ K) ⊗≫ C₁ ◁ C₂ ◁ w₂ ◁ A₃ ◁ V.hom ▷ K ⊗≫
        C₁ ◁ C₂ ◁ P₅ ▷ (y₃ ≫ z ≫ K) ⊗≫ C₁ ◁ C₂ ◁ A₅ ◁ N₅ ▷ (z ≫ K) ⊗≫
        𝟙 (C₁ ≫ C₂ ≫ A₅ ≫ h₃ ≫ A₇ ≫ z ≫ K) =
      𝟙 _ ⊗≫ P₀ ▷ (A₀ ≫ R' ≫ K) ⊗≫ v₁ ◁ v₂ ◁ A₀ ◁ D.hom ▷ K ⊗≫ v₁ ◁ P₄ ▷ (y ≫ z ≫ K) ⊗≫
        v₁ ◁ A₈ ◁ A₉ ◁ c ▷ (z ≫ K) ⊗≫ v₁ ◁ A₈ ◁ M₁ ▷ (y₂ ≫ y₃ ≫ z ≫ K) ⊗≫
        v₁ ◁ A₈ ◁ h₁ ◁ M₂ ▷ (y₃ ≫ z ≫ K) ⊗≫ v₁ ◁ A₈ ◁ h₁ ◁ h₂ ◁ N₅ ▷ (z ≫ K) ⊗≫
        P₉ ▷ (h₃ ≫ A₇ ≫ z ≫ K) ⊗≫ 𝟙 _ := by
  calc
    _ = 𝟙 _ ⊗≫ ((u₁ ≫ u₂) ◁ N₂) ▷ (R' ≫ K) ⊗≫ u₁ ◁ u₂ ◁ A₁ ◁ e₁ ◁ D.hom ▷ K ⊗≫
        u₁ ◁ u₂ ◁ A₁ ◁ e₁ ◁ x₁ ◁ c ▷ (z ≫ K) ⊗≫ u₁ ◁ u₂ ◁ A₁ ◁ η ▷ (y₃ ≫ z ≫ K) ⊗≫
        u₁ ◁ u₂ ◁ A₁ ◁ g₁ ◁ g₂ ◁ V.inv ▷ K ⊗≫ u₁ ◁ K₂ ▷ (W' ≫ K) ⊗≫
        F₄ ▷ (B₂ ≫ A₃ ≫ W' ≫ K) ⊗≫ C₁ ◁ I₄ ▷ (A₃ ≫ W' ≫ K) ⊗≫
        C₁ ◁ C₂ ◁ w₂ ◁ A₃ ◁ V.hom ▷ K ⊗≫ C₁ ◁ C₂ ◁ P₅ ▷ (y₃ ≫ z ≫ K) ⊗≫ C₁ ◁ C₂ ◁ A₅ ◁ N₅ ▷
            (z ≫ K) ⊗≫ 𝟙 _ := by
      calc _ = 𝟙 _ ⊗≫ u₁ ◁ u₂ ◁ N₂ ▷ (R' ≫ K) ⊗≫ u₁ ◁ u₂ ◁ A₁ ◁ e₁ ◁ D.hom ▷ K ⊗≫
          u₁ ◁ u₂ ◁ A₁ ◁ e₁ ◁ x₁ ◁ c ▷ (z ≫ K) ⊗≫ u₁ ◁ u₂ ◁ A₁ ◁ η ▷ (y₃ ≫ z ≫ K) ⊗≫
          u₁ ◁ u₂ ◁ A₁ ◁ g₁ ◁ g₂ ◁ V.inv ▷ K ⊗≫ u₁ ◁ u₂ ◁ A₁ ◁ (D'.inv ≫ D'.hom) ▷ K ⊗≫
          u₁ ◁ K₂ ▷ (W' ≫ K) ⊗≫ F₄ ▷ (B₂ ≫ A₃ ≫ W' ≫ K) ⊗≫ C₁ ◁ I₄ ▷ (A₃ ≫ W' ≫ K) ⊗≫
          C₁ ◁ C₂ ◁ w₂ ◁ A₃ ◁ V.hom ▷ K ⊗≫ C₁ ◁ C₂ ◁ P₅ ▷ (y₃ ≫ z ≫ K) ⊗≫
          C₁ ◁ C₂ ◁ A₅ ◁ N₅ ▷ (z ≫ K) ⊗≫ 𝟙 _ := by bicategory
        _ = _ := by rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ ((((u₁ ≫ u₂) ◁ N₂) ▷ (R' ≫ K)) ≫ ((u₁ ≫ u₂) ≫ A₁ ≫ e₁) ◁ (D.hom ▷ K)) ⊗≫
        u₁ ◁ u₂ ◁ A₁ ◁ e₁ ◁ x₁ ◁ c ▷ (z ≫ K) ⊗≫ u₁ ◁ u₂ ◁ A₁ ◁ η ▷ (y₃ ≫ z ≫ K) ⊗≫
        u₁ ◁ u₂ ◁ A₁ ◁ g₁ ◁ g₂ ◁ V.inv ▷ K ⊗≫ u₁ ◁ K₂ ▷ (W' ≫ K) ⊗≫
        F₄ ▷ (B₂ ≫ A₃ ≫ W' ≫ K) ⊗≫ C₁ ◁ I₄ ▷ (A₃ ≫ W' ≫ K) ⊗≫
        C₁ ◁ C₂ ◁ w₂ ◁ A₃ ◁ V.hom ▷ K ⊗≫ C₁ ◁ C₂ ◁ P₅ ▷ (y₃ ≫ z ≫ K) ⊗≫ C₁ ◁ C₂ ◁ A₅ ◁ N₅ ▷
            (z ≫ K) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ u₁ ◁ u₂ ◁ u₃ ◁ A₀ ◁ D.hom ▷ K ⊗≫
        ((((u₁ ≫ u₂) ◁ N₂) ▷ x₁) ▷ (y ≫ z ≫ K) ≫ (((u₁ ≫ u₂) ≫ A₁ ≫ e₁) ≫ x₁) ◁ (c ▷ (z ≫ K))) ⊗≫
        u₁ ◁ u₂ ◁ A₁ ◁ η ▷ (y₃ ≫ z ≫ K) ⊗≫
        u₁ ◁ u₂ ◁ A₁ ◁ g₁ ◁ g₂ ◁ V.inv ▷ K ⊗≫ u₁ ◁ K₂ ▷ (W' ≫ K) ⊗≫
        F₄ ▷ (B₂ ≫ A₃ ≫ W' ≫ K) ⊗≫ C₁ ◁ I₄ ▷ (A₃ ≫ W' ≫ K) ⊗≫
        C₁ ◁ C₂ ◁ w₂ ◁ A₃ ◁ V.hom ▷ K ⊗≫ C₁ ◁ C₂ ◁ P₅ ▷ (y₃ ≫ z ≫ K) ⊗≫ C₁ ◁ C₂ ◁ A₅ ◁ N₅ ▷
            (z ≫ K) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ u₁ ◁ u₂ ◁ u₃ ◁ A₀ ◁ D.hom ▷ K ⊗≫ (u₁ ≫ u₂ ≫ u₃) ◁ A₀ ◁ x₁ ◁ c ▷ (z ≫ K) ⊗≫
        u₁ ◁ u₂ ◁ N₂ ▷ (x₁ ≫ y₁ ≫ y₂ ≫ y₃ ≫ z ≫ K) ⊗≫ u₁ ◁ u₂ ◁ A₁ ◁ η ▷ (y₃ ≫ z ≫ K) ⊗≫
        u₁ ◁ ((u₂ ≫ A₁ ≫ g₁ ≫ g₂) ◁ (V.inv ▷ K) ≫ K₂ ▷ (W' ≫ K)) ⊗≫
        F₄ ▷ (B₂ ≫ A₃ ≫ W' ≫ K) ⊗≫ C₁ ◁ I₄ ▷ (A₃ ≫ W' ≫ K) ⊗≫
        C₁ ◁ C₂ ◁ w₂ ◁ A₃ ◁ V.hom ▷ K ⊗≫ C₁ ◁ C₂ ◁ P₅ ▷ (y₃ ≫ z ≫ K) ⊗≫ C₁ ◁ C₂ ◁ A₅ ◁ N₅ ▷
            (z ≫ K) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ u₁ ◁ u₂ ◁ u₃ ◁ A₀ ◁ D.hom ▷ K ⊗≫ (u₁ ≫ u₂ ≫ u₃) ◁ A₀ ◁ x₁ ◁ c ▷ (z ≫ K) ⊗≫
        u₁ ◁ u₂ ◁ N₂ ▷ (x₁ ≫ y₁ ≫ y₂ ≫ y₃ ≫ z ≫ K) ⊗≫ u₁ ◁ u₂ ◁ A₁ ◁ η ▷ (y₃ ≫ z ≫ K) ⊗≫
        u₁ ◁ K₂ ▷ (g₃ ≫ y₃ ≫ z ≫ K) ⊗≫
        ((u₁ ≫ B₁) ◁ (B₂ ◁ A₃ ◁ V.inv ▷ K) ≫ F₄ ▷ (B₂ ≫ A₃ ≫ W' ≫ K)) ⊗≫
        C₁ ◁ I₄ ▷ (A₃ ≫ W' ≫ K) ⊗≫
        C₁ ◁ C₂ ◁ w₂ ◁ A₃ ◁ V.hom ▷ K ⊗≫ C₁ ◁ C₂ ◁ P₅ ▷ (y₃ ≫ z ≫ K) ⊗≫ C₁ ◁ C₂ ◁ A₅ ◁ N₅ ▷
            (z ≫ K) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ u₁ ◁ u₂ ◁ u₃ ◁ A₀ ◁ D.hom ▷ K ⊗≫ (u₁ ≫ u₂ ≫ u₃) ◁ A₀ ◁ x₁ ◁ c ▷ (z ≫ K) ⊗≫
        u₁ ◁ u₂ ◁ N₂ ▷ (x₁ ≫ y₁ ≫ y₂ ≫ y₃ ≫ z ≫ K) ⊗≫ u₁ ◁ u₂ ◁ A₁ ◁ η ▷ (y₃ ≫ z ≫ K) ⊗≫
        u₁ ◁ K₂ ▷ (g₃ ≫ y₃ ≫ z ≫ K) ⊗≫ F₄ ▷ (B₂ ≫ A₃ ≫ g₃ ≫ y₃ ≫ z ≫ K) ⊗≫
        C₁ ◁ ((w ≫ B₂) ◁ (A₃ ◁ V.inv ▷ K) ≫ I₄ ▷ (A₃ ≫ W' ≫ K)) ⊗≫
        C₁ ◁ C₂ ◁ w₂ ◁ A₃ ◁ V.hom ▷ K ⊗≫ C₁ ◁ C₂ ◁ P₅ ▷ (y₃ ≫ z ≫ K) ⊗≫ C₁ ◁ C₂ ◁ A₅ ◁ N₅ ▷
            (z ≫ K) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ u₁ ◁ u₂ ◁ u₃ ◁ A₀ ◁ D.hom ▷ K ⊗≫ (u₁ ≫ u₂ ≫ u₃) ◁ A₀ ◁ x₁ ◁ c ▷ (z ≫ K) ⊗≫
        u₁ ◁ u₂ ◁ N₂ ▷ (x₁ ≫ y₁ ≫ y₂ ≫ y₃ ≫ z ≫ K) ⊗≫ u₁ ◁ u₂ ◁ A₁ ◁ η ▷ (y₃ ≫ z ≫ K) ⊗≫
        u₁ ◁ K₂ ▷ (g₃ ≫ y₃ ≫ z ≫ K) ⊗≫ F₄ ▷ (B₂ ≫ A₃ ≫ g₃ ≫ y₃ ≫ z ≫ K) ⊗≫
        C₁ ◁ I₄ ▷ (A₃ ≫ g₃ ≫ y₃ ≫ z ≫ K) ⊗≫ C₁ ◁ C₂ ◁ w₂ ◁ A₃ ◁ (V.inv ≫ V.hom) ▷ K ⊗≫
        C₁ ◁ C₂ ◁ P₅ ▷ (y₃ ≫ z ≫ K) ⊗≫ C₁ ◁ C₂ ◁ A₅ ◁ N₅ ▷ (z ≫ K) ⊗≫ 𝟙 _ :=
            by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ u₁ ◁ u₂ ◁ u₃ ◁ A₀ ◁ D.hom ▷ K ⊗≫ (u₁ ≫ u₂ ≫ u₃) ◁ A₀ ◁ x₁ ◁ c ▷ (z ≫ K) ⊗≫
        (𝟙 ((u₁ ≫ u₂ ≫ u₃) ≫ A₀ ≫ x₁ ≫ y₁ ≫ y₂) ⊗≫ u₁ ◁ u₂ ◁ N₂ ▷ (x₁ ≫ y₁ ≫ y₂) ⊗≫
          u₁ ◁ u₂ ◁ A₁ ◁ η ⊗≫ u₁ ◁ K₂ ▷ g₃ ⊗≫ F₄ ▷ (B₂ ≫ A₃ ≫ g₃) ⊗≫
          C₁ ◁ I₄ ▷ (A₃ ≫ g₃) ⊗≫ C₁ ◁ C₂ ◁ P₅ ⊗≫ 𝟙 (C₁ ≫ C₂ ≫ A₅ ≫ A₆)) ▷ (y₃ ≫ z ≫ K) ⊗≫
        C₁ ◁ C₂ ◁ A₅ ◁ N₅ ▷ (z ≫ K) ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ u₁ ◁ u₂ ◁ u₃ ◁ A₀ ◁ D.hom ▷ K ⊗≫
        ((u₁ ≫ u₂ ≫ u₃) ◁ (A₀ ◁ x₁ ◁ c ▷ (z ≫ K)) ≫ P₀ ▷ (A₀ ≫ x₁ ≫ (y₁ ≫ y₂ ≫ y₃) ≫ z ≫ K)) ⊗≫
        v₁ ◁ P₄ ▷ (y₁ ≫ y₂ ≫ y₃ ≫ z ≫ K) ⊗≫
        v₁ ◁ A₈ ◁ M₁ ▷ (y₂ ≫ y₃ ≫ z ≫ K) ⊗≫ v₁ ◁ A₈ ◁ h₁ ◁ M₂ ▷ (y₃ ≫ z ≫ K) ⊗≫
        P₉ ▷ (A₆ ≫ y₃ ≫ z ≫ K) ⊗≫ C₁ ◁ C₂ ◁ A₅ ◁ N₅ ▷ (z ≫ K) ⊗≫ 𝟙 _ := by rw [core]; bicategory
    _ = 𝟙 _ ⊗≫
        ((u₁ ≫ u₂ ≫ u₃) ◁ (A₀ ◁ D.hom ▷ K) ≫ P₀ ▷ (A₀ ≫ (x₁ ≫ y ≫ z) ≫ K)) ⊗≫
        v₁ ◁ ((v₂ ≫ A₀ ≫ x₁) ◁ (c ▷ (z ≫ K)) ≫ P₄ ▷ ((y₁ ≫ y₂ ≫ y₃) ≫ z ≫ K)) ⊗≫
        v₁ ◁ A₈ ◁ M₁ ▷ (y₂ ≫ y₃ ≫ z ≫ K) ⊗≫ v₁ ◁ A₈ ◁ h₁ ◁ M₂ ▷ (y₃ ≫ z ≫ K) ⊗≫
        (P₉ ▷ (A₆ ≫ y₃) ≫ (C₁ ≫ C₂ ≫ A₅) ◁ N₅) ▷ (z ≫ K) ⊗≫ 𝟙 _ :=
            by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ P₀ ▷ (A₀ ≫ R' ≫ K) ⊗≫ v₁ ◁ v₂ ◁ A₀ ◁ D.hom ▷ K ⊗≫
        v₁ ◁ P₄ ▷ (y ≫ z ≫ K) ⊗≫ v₁ ◁ A₈ ◁ A₉ ◁ c ▷ (z ≫ K) ⊗≫
        v₁ ◁ A₈ ◁ M₁ ▷ (y₂ ≫ y₃ ≫ z ≫ K) ⊗≫ v₁ ◁ A₈ ◁ h₁ ◁ M₂ ▷ (y₃ ≫ z ≫ K) ⊗≫
        (P₉ ▷ (A₆ ≫ y₃) ≫ (C₁ ≫ C₂ ≫ A₅) ◁ N₅) ▷ (z ≫ K) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, whisker_exchange]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- The core of the pentagon is the equation of the associahedron followed by naturality in the
last variable. -/
theorem pentagon_core {o₀ o₁ o₂ o₃ o₄ a₁ b₁ b₂ b₃ c₁ c₂ d₁ d₂ f₁ f₂ f₃ k r₁ p₁ : B}
    {u₁ : o₀ ⟶ o₁} {u₂ : o₁ ⟶ o₂} {u₃ : o₂ ⟶ o₃} {A₀ : o₃ ⟶ o₄} {A₁ : o₂ ⟶ a₁} {e₁ : a₁ ⟶ o₄}
    {x₁ : o₄ ⟶ b₁} {y₁ : b₁ ⟶ b₂} {y₂ : b₂ ⟶ b₃} {g₁ : a₁ ⟶ c₁} {g₂ : c₁ ⟶ c₂} {g₃ : c₂ ⟶ b₃}
    {B₁ : o₁ ⟶ d₁} {G : c₁ ⟶ b₂} {B₂ : d₁ ⟶ d₂} {A₃ : d₂ ⟶ c₂}
    {A₂' : d₁ ⟶ c₁} {C₁ : o₀ ⟶ f₁} {w : f₁ ⟶ d₁} {C₂ : f₁ ⟶ f₂} {w₂ : f₂ ⟶ d₂}
    {A₅ : f₂ ⟶ f₃} {A₆ : f₃ ⟶ b₃} {A₅' : f₁ ⟶ k} {A₁₀ : k ⟶ b₂} {h₂ : k ⟶ f₃}
    {v₁ : o₀ ⟶ p₁} {v₂ : p₁ ⟶ o₃} {A₈ : p₁ ⟶ r₁} {A₉ : r₁ ⟶ b₁} {h₁ : r₁ ⟶ k}
    (N₂ : u₃ ≫ A₀ ⟶ A₁ ≫ e₁) (η₀ : e₁ ≫ x₁ ≫ y₁ ⟶ g₁ ≫ G) (η₁ : G ≫ y₂ ⟶ g₂ ≫ g₃)
    (K₀ : u₂ ≫ A₁ ≫ g₁ ⟶ B₁ ≫ A₂') (K₁ : A₂' ≫ g₂ ⟶ B₂ ≫ A₃)
    (F₄ : u₁ ≫ B₁ ⟶ C₁ ≫ w) (I₄ : w ≫ B₂ ⟶ C₂ ≫ w₂) (P₅ : w₂ ≫ A₃ ≫ g₃ ⟶ A₅ ≫ A₆)
    (P₅' : w ≫ A₂' ≫ G ⟶ A₅' ≫ A₁₀) (P₀ : u₁ ≫ u₂ ≫ u₃ ⟶ v₁ ≫ v₂)
    (P₄ : v₂ ≫ A₀ ≫ x₁ ⟶ A₈ ≫ A₉) (M₁ : A₉ ≫ y₁ ⟶ h₁ ≫ A₁₀) (M₂ : A₁₀ ≫ y₂ ⟶ h₂ ≫ A₆)
    (P₉ : v₁ ≫ A₈ ≫ h₁ ⟶ C₁ ≫ A₅') (Q₁ : A₅' ≫ h₂ ⟶ C₂ ≫ A₅)
    (five : 𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ A₀ ≫ x₁ ≫ y₁) ⊗≫ u₁ ◁ u₂ ◁ N₂ ▷ (x₁ ≫ y₁) ⊗≫
        u₁ ◁ u₂ ◁ A₁ ◁ η₀ ⊗≫ u₁ ◁ K₀ ▷ G ⊗≫ F₄ ▷ (A₂' ≫ G) ⊗≫ C₁ ◁ P₅' ⊗≫
        𝟙 (C₁ ≫ A₅' ≫ A₁₀) =
      𝟙 _ ⊗≫ P₀ ▷ (A₀ ≫ x₁ ≫ y₁) ⊗≫ v₁ ◁ P₄ ▷ y₁ ⊗≫ v₁ ◁ A₈ ◁ M₁ ⊗≫ P₉ ▷ A₁₀ ⊗≫ 𝟙 _)
    (nat : 𝟙 (w ≫ A₂' ≫ G ≫ y₂) ⊗≫ w ◁ A₂' ◁ η₁ ⊗≫ w ◁ K₁ ▷ g₃ ⊗≫ I₄ ▷ (A₃ ≫ g₃) ⊗≫
        C₂ ◁ P₅ ⊗≫ 𝟙 (C₂ ≫ A₅ ≫ A₆) =
      𝟙 _ ⊗≫ P₅' ▷ y₂ ⊗≫ A₅' ◁ M₂ ⊗≫ Q₁ ▷ A₆ ⊗≫ 𝟙 _) :
    𝟙 ((u₁ ≫ u₂ ≫ u₃) ≫ A₀ ≫ x₁ ≫ y₁ ≫ y₂) ⊗≫ u₁ ◁ u₂ ◁ N₂ ▷ (x₁ ≫ y₁ ≫ y₂) ⊗≫
        u₁ ◁ u₂ ◁ A₁ ◁ (𝟙 (e₁ ≫ x₁ ≫ y₁ ≫ y₂) ⊗≫ η₀ ▷ y₂ ⊗≫ g₁ ◁ η₁ ⊗≫ 𝟙 (g₁ ≫ g₂ ≫ g₃)) ⊗≫
        u₁ ◁ (𝟙 (u₂ ≫ A₁ ≫ g₁ ≫ g₂) ⊗≫ K₀ ▷ g₂ ⊗≫ B₁ ◁ K₁ ⊗≫ 𝟙 (B₁ ≫ B₂ ≫ A₃)) ▷ g₃ ⊗≫
        F₄ ▷ (B₂ ≫ A₃ ≫ g₃) ⊗≫ C₁ ◁ I₄ ▷ (A₃ ≫ g₃) ⊗≫
        C₁ ◁ C₂ ◁ P₅ ⊗≫ 𝟙 (C₁ ≫ C₂ ≫ A₅ ≫ A₆) =
      𝟙 _ ⊗≫ P₀ ▷ (A₀ ≫ x₁ ≫ y₁ ≫ y₂) ⊗≫ v₁ ◁ P₄ ▷ (y₁ ≫ y₂) ⊗≫
        v₁ ◁ A₈ ◁ M₁ ▷ y₂ ⊗≫ v₁ ◁ A₈ ◁ h₁ ◁ M₂ ⊗≫
        (𝟙 (v₁ ≫ A₈ ≫ h₁ ≫ h₂) ⊗≫ P₉ ▷ h₂ ⊗≫ C₁ ◁ Q₁ ⊗≫ 𝟙 (C₁ ≫ C₂ ≫ A₅)) ▷ A₆ ⊗≫ 𝟙 _ := by
  calc
    _ = 𝟙 _ ⊗≫ u₁ ◁ u₂ ◁ N₂ ▷ (x₁ ≫ y₁ ≫ y₂) ⊗≫ u₁ ◁ u₂ ◁ A₁ ◁ η₀ ▷ y₂ ⊗≫
        u₁ ◁ ((u₂ ≫ A₁ ≫ g₁) ◁ η₁ ≫ K₀ ▷ (g₂ ≫ g₃)) ⊗≫ u₁ ◁ B₁ ◁ K₁ ▷ g₃ ⊗≫
        F₄ ▷ (B₂ ≫ A₃ ≫ g₃) ⊗≫ C₁ ◁ I₄ ▷ (A₃ ≫ g₃) ⊗≫ C₁ ◁ C₂ ◁ P₅ ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ u₁ ◁ u₂ ◁ N₂ ▷ (x₁ ≫ y₁ ≫ y₂) ⊗≫ u₁ ◁ u₂ ◁ A₁ ◁ η₀ ▷ y₂ ⊗≫
        u₁ ◁ K₀ ▷ (G ≫ y₂) ⊗≫
        ((u₁ ≫ B₁) ◁ (A₂' ◁ η₁ ⊗≫ K₁ ▷ g₃ ⊗≫ 𝟙 (B₂ ≫ A₃ ≫ g₃)) ≫ F₄ ▷ (B₂ ≫ A₃ ≫ g₃)) ⊗≫
        C₁ ◁ I₄ ▷ (A₃ ≫ g₃) ⊗≫ C₁ ◁ C₂ ◁ P₅ ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ u₁ ◁ u₂ ◁ N₂ ▷ (x₁ ≫ y₁ ≫ y₂) ⊗≫ u₁ ◁ u₂ ◁ A₁ ◁ η₀ ▷ y₂ ⊗≫
        u₁ ◁ K₀ ▷ (G ≫ y₂) ⊗≫ F₄ ▷ (A₂' ≫ G ≫ y₂) ⊗≫
        C₁ ◁ (𝟙 (w ≫ A₂' ≫ G ≫ y₂) ⊗≫ w ◁ A₂' ◁ η₁ ⊗≫ w ◁ K₁ ▷ g₃ ⊗≫ I₄ ▷ (A₃ ≫ g₃) ⊗≫
          C₂ ◁ P₅ ⊗≫ 𝟙 (C₂ ≫ A₅ ≫ A₆)) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ A₀ ≫ x₁ ≫ y₁) ⊗≫ u₁ ◁ u₂ ◁ N₂ ▷ (x₁ ≫ y₁) ⊗≫
          u₁ ◁ u₂ ◁ A₁ ◁ η₀ ⊗≫ u₁ ◁ K₀ ▷ G ⊗≫ F₄ ▷ (A₂' ≫ G) ⊗≫ C₁ ◁ P₅' ⊗≫
          𝟙 (C₁ ≫ A₅' ≫ A₁₀)) ▷ y₂ ⊗≫ C₁ ◁ A₅' ◁ M₂ ⊗≫ C₁ ◁ Q₁ ▷ A₆ ⊗≫ 𝟙 _ := by
      rw [nat]; bicategory
    _ = 𝟙 _ ⊗≫ P₀ ▷ (A₀ ≫ x₁ ≫ y₁ ≫ y₂) ⊗≫ v₁ ◁ P₄ ▷ (y₁ ≫ y₂) ⊗≫
        v₁ ◁ A₈ ◁ M₁ ▷ y₂ ⊗≫ (P₉ ▷ (A₁₀ ≫ y₂) ≫ (C₁ ≫ A₅') ◁ M₂) ⊗≫ C₁ ◁ Q₁ ▷ A₆ ⊗≫ 𝟙 _ := by
      rw [five]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- The five rebracketings make a pentagon, by the equation of the associahedron, naturality in the
last variable and the associator square at a composite of three. -/
theorem pentagon_rebracket {o₀ o₁ o₂ o₃ o₄ o₅ o₆ a₁ b₁ b₂ b₃ b₄ c₁ c₂ d₁ d₂ f₁ f₂ f₃ k k₁ r₁ p₁ : B}
    {u₁ : o₀ ⟶ o₁} {u₂ : o₁ ⟶ o₂} {u₃ : o₂ ⟶ o₃} {A₀ : o₃ ⟶ o₄} {R' : o₄ ⟶ o₅} {K : o₅ ⟶ o₆}
    {A₁ : o₂ ⟶ a₁} {e₁ : a₁ ⟶ o₄} {R'' : a₁ ⟶ o₅} {x₁ : o₄ ⟶ b₁} {y : b₁ ⟶ b₄} {z : b₄ ⟶ o₅}
    {y₁ : b₁ ⟶ b₂} {y₂ : b₂ ⟶ b₃} {y₃ : b₃ ⟶ b₄} {g₁ : a₁ ⟶ c₁} {g₂ : c₁ ⟶ c₂} {g₃ : c₂ ⟶ b₃}
    {W' : c₂ ⟶ o₅} {B₁ : o₁ ⟶ d₁} {G : c₁ ⟶ b₂} {A₂ : d₁ ⟶ c₁} {B₂ : d₁ ⟶ d₂} {A₃ : d₂ ⟶ c₂}
    {C₁ : o₀ ⟶ f₁} {w : f₁ ⟶ d₁} {C₂ : f₁ ⟶ f₂} {w₂ : f₂ ⟶ d₂} {A₅ : f₂ ⟶ f₃} {A₆ : f₃ ⟶ b₃}
    {A₅' : f₁ ⟶ k} {A₁₀ : k ⟶ b₂} {h₂ : k ⟶ f₃} {h₃ : f₃ ⟶ k₁} {A₇ : k₁ ⟶ b₄}
    {v₁ : o₀ ⟶ p₁} {v₂ : p₁ ⟶ o₃} {A₈ : p₁ ⟶ r₁} {A₉ : r₁ ⟶ b₁} {h₁ : r₁ ⟶ k} {h : r₁ ⟶ k₁}
    (N₂ : u₃ ≫ A₀ ⟶ A₁ ≫ e₁) (D : R' ≅ x₁ ≫ y ≫ z) (c : y ⟶ y₁ ≫ y₂ ≫ y₃)
    (η₀ : e₁ ≫ x₁ ≫ y₁ ⟶ g₁ ≫ G) (η₁ : G ≫ y₂ ⟶ g₂ ≫ g₃) (D' : R'' ≅ g₁ ≫ g₂ ≫ W')
    (V : W' ≅ g₃ ≫ y₃ ≫ z) (X : e₁ ≫ R' ⟶ R'')
    (K₀ : u₂ ≫ A₁ ≫ g₁ ⟶ B₁ ≫ A₂) (K₁ : A₂ ≫ g₂ ⟶ B₂ ≫ A₃)
    (F₄ : u₁ ≫ B₁ ⟶ C₁ ≫ w) (I₄ : w ≫ B₂ ⟶ C₂ ≫ w₂) (P₅ : w₂ ≫ A₃ ≫ g₃ ⟶ A₅ ≫ A₆)
    (P₅' : w ≫ A₂ ≫ G ⟶ A₅' ≫ A₁₀) (N₅ : A₆ ≫ y₃ ⟶ h₃ ≫ A₇)
    (P₀ : u₁ ≫ u₂ ≫ u₃ ⟶ v₁ ≫ v₂) (P₄ : v₂ ≫ A₀ ≫ x₁ ⟶ A₈ ≫ A₉)
    (M₁ : A₉ ≫ y₁ ⟶ h₁ ≫ A₁₀) (M₂ : A₁₀ ≫ y₂ ⟶ h₂ ≫ A₆) (N₈ : A₉ ≫ y ⟶ h ≫ A₇)
    (γ : h ⟶ h₁ ≫ h₂ ≫ h₃) (P₉ : v₁ ≫ A₈ ≫ h₁ ⟶ C₁ ≫ A₅') (Q₁ : A₅' ≫ h₂ ⟶ C₂ ≫ A₅)
    (hX : X = e₁ ◁ D.hom ⊗≫ e₁ ◁ x₁ ◁ c ▷ z ⊗≫
      (𝟙 (e₁ ≫ x₁ ≫ y₁ ≫ y₂) ⊗≫ η₀ ▷ y₂ ⊗≫ g₁ ◁ η₁ ⊗≫ 𝟙 (g₁ ≫ g₂ ≫ g₃)) ▷ (y₃ ≫ z) ⊗≫
      g₁ ◁ g₂ ◁ V.inv ⊗≫ D'.inv)
    (five : 𝟙 (u₁ ≫ u₂ ≫ u₃ ≫ A₀ ≫ x₁ ≫ y₁) ⊗≫ u₁ ◁ u₂ ◁ N₂ ▷ (x₁ ≫ y₁) ⊗≫
        u₁ ◁ u₂ ◁ A₁ ◁ η₀ ⊗≫ u₁ ◁ K₀ ▷ G ⊗≫ F₄ ▷ (A₂ ≫ G) ⊗≫ C₁ ◁ P₅' ⊗≫
        𝟙 (C₁ ≫ A₅' ≫ A₁₀) =
      𝟙 _ ⊗≫ P₀ ▷ (A₀ ≫ x₁ ≫ y₁) ⊗≫ v₁ ◁ P₄ ▷ y₁ ⊗≫ v₁ ◁ A₈ ◁ M₁ ⊗≫ P₉ ▷ A₁₀ ⊗≫ 𝟙 _)
    (nat : 𝟙 (w ≫ A₂ ≫ G ≫ y₂) ⊗≫ w ◁ A₂ ◁ η₁ ⊗≫ w ◁ K₁ ▷ g₃ ⊗≫ I₄ ▷ (A₃ ≫ g₃) ⊗≫
        C₂ ◁ P₅ ⊗≫ 𝟙 (C₂ ≫ A₅ ≫ A₆) =
      𝟙 _ ⊗≫ P₅' ▷ y₂ ⊗≫ A₅' ◁ M₂ ⊗≫ Q₁ ▷ A₆ ⊗≫ 𝟙 _)
    (three : N₈ ≫ γ ▷ A₇ = 𝟙 _ ⊗≫ A₉ ◁ c ⊗≫ M₁ ▷ (y₂ ≫ y₃) ⊗≫ h₁ ◁ M₂ ▷ y₃ ⊗≫
      h₁ ◁ h₂ ◁ N₅ ⊗≫ 𝟙 _) :
    𝟙 ((u₁ ≫ u₂ ≫ u₃) ≫ A₀ ≫ R' ≫ K) ⊗≫ u₁ ◁ u₂ ◁ N₂ ▷ (R' ≫ K) ⊗≫
        u₁ ◁ u₂ ◁ A₁ ◁ X ▷ K ⊗≫
        u₁ ◁ (𝟙 (u₂ ≫ A₁ ≫ R'' ≫ K) ⊗≫ u₂ ◁ A₁ ◁ D'.hom ▷ K ⊗≫ K₀ ▷ (g₂ ≫ W' ≫ K) ⊗≫
          B₁ ◁ K₁ ▷ (W' ≫ K) ⊗≫ 𝟙 (B₁ ≫ B₂ ≫ A₃ ≫ W' ≫ K)) ⊗≫
        F₄ ▷ (B₂ ≫ A₃ ≫ W' ≫ K) ⊗≫ C₁ ◁ I₄ ▷ (A₃ ≫ W' ≫ K) ⊗≫
        C₁ ◁ C₂ ◁ (𝟙 (w₂ ≫ A₃ ≫ W' ≫ K) ⊗≫ w₂ ◁ A₃ ◁ V.hom ▷ K ⊗≫ P₅ ▷ (y₃ ≫ z ≫ K) ⊗≫
          A₅ ◁ N₅ ▷ (z ≫ K) ⊗≫ 𝟙 (A₅ ≫ h₃ ≫ A₇ ≫ z ≫ K)) ⊗≫
        𝟙 (C₁ ≫ C₂ ≫ A₅ ≫ h₃ ≫ A₇ ≫ z ≫ K) =
      𝟙 _ ⊗≫ P₀ ▷ (A₀ ≫ R' ≫ K) ⊗≫
        v₁ ◁ (𝟙 (v₂ ≫ A₀ ≫ R' ≫ K) ⊗≫ v₂ ◁ A₀ ◁ D.hom ▷ K ⊗≫ P₄ ▷ (y ≫ z ≫ K) ⊗≫
          A₈ ◁ N₈ ▷ (z ≫ K) ⊗≫ 𝟙 (A₈ ≫ h ≫ A₇ ≫ z ≫ K)) ⊗≫
        (𝟙 (v₁ ≫ A₈ ≫ h ≫ A₇ ≫ z ≫ K) ⊗≫ v₁ ◁ A₈ ◁ γ ▷ (A₇ ≫ z ≫ K) ⊗≫
          P₉ ▷ (h₂ ≫ h₃ ≫ A₇ ≫ z ≫ K) ⊗≫ C₁ ◁ Q₁ ▷ (h₃ ≫ A₇ ≫ z ≫ K) ⊗≫
          𝟙 (C₁ ≫ C₂ ≫ A₅ ≫ h₃ ≫ A₇ ≫ z ≫ K)) ⊗≫ 𝟙 _ := by
  subst hX
  refine Eq.trans ?_ ((pentagon_pasting N₂ D c _ D' V
    (𝟙 (u₂ ≫ A₁ ≫ g₁ ≫ g₂) ⊗≫ K₀ ▷ g₂ ⊗≫ B₁ ◁ K₁ ⊗≫ 𝟙 (B₁ ≫ B₂ ≫ A₃)) F₄ I₄ P₅ N₅ P₀ P₄
    M₁ M₂ (𝟙 (v₁ ≫ A₈ ≫ h₁ ≫ h₂) ⊗≫ P₉ ▷ h₂ ⊗≫ C₁ ◁ Q₁ ⊗≫ 𝟙 (C₁ ≫ C₂ ≫ A₅)) (K := K)
    (pentagon_core N₂ η₀ η₁ K₀ K₁ F₄ I₄ P₅ P₅' P₀ P₄ M₁ M₂ P₉ Q₁ five nat)).trans ?_)
  · bicategory
  · symm
    calc _ = 𝟙 _ ⊗≫ P₀ ▷ (A₀ ≫ R' ≫ K) ⊗≫ v₁ ◁ v₂ ◁ A₀ ◁ D.hom ▷ K ⊗≫
          v₁ ◁ P₄ ▷ (y ≫ z ≫ K) ⊗≫ v₁ ◁ A₈ ◁ (N₈ ≫ γ ▷ A₇) ▷ (z ≫ K) ⊗≫
          P₉ ▷ (h₂ ≫ h₃ ≫ A₇ ≫ z ≫ K) ⊗≫ C₁ ◁ Q₁ ▷ (h₃ ≫ A₇ ≫ z ≫ K) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [three]; bicategory

variable {C : Type u'} [Bicategory.{w', v'} C] (F : B ⥤ᵖ C)

/-- The image of a rebracketing is made of the images of its steps. -/
theorem map_rebracket {a b c₁ c₂ c d e q' q'' : B} (p₁ : a ⟶ b) (p₂ : b ⟶ c) {y₁ : c ⟶ c₁}
    {y₂ : c₁ ⟶ c₂}
    {y₃ : c₂ ⟶ d} {k : c ⟶ d} (c₀ : k ⟶ y₁ ≫ y₂ ≫ y₃) {q₁ : a ⟶ q'} {q₂ : q' ⟶ q''}
    {q₃ : q'' ⟶ c₂} (η : p₁ ≫ p₂ ≫ y₁ ≫ y₂ ⟶ q₁ ≫ q₂ ≫ q₃) (z : d ⟶ e) :
    (F.mapComp p₁ (p₂ ≫ k ≫ z)).inv ≫ F.map₂
      (p₁ ◁ p₂ ◁ (c₀ ▷ z ≫ (α_ y₁ (y₂ ≫ y₃) z).hom ≫ y₁ ◁ (α_ y₂ y₃ z).hom ≫
          (α_ y₁ y₂ (y₃ ≫ z)).inv) ≫
        p₁ ◁ (α_ p₂ (y₁ ≫ y₂) (y₃ ≫ z)).inv ≫ (α_ p₁ (p₂ ≫ y₁ ≫ y₂) (y₃ ≫ z)).inv ≫
        η ▷ (y₃ ≫ z) ≫ (α_ q₁ (q₂ ≫ q₃) (y₃ ≫ z)).hom ≫ q₁ ◁ (α_ q₂ q₃ (y₃ ≫ z)).hom) =
    F.map p₁ ◁ (map₃Iso F p₂ k z).inv ⊗≫
      F.map p₁ ◁ F.map p₂ ◁ (F.map₂ c₀ ≫ (map₃Iso F y₁ y₂ y₃).inv) ▷ F.map z ⊗≫
      ((F.map p₁ ◁ (map₃Iso F p₂ y₁ y₂).hom ≫ (F.mapComp p₁ (p₂ ≫ y₁ ≫ y₂)).inv) ≫ F.map₂ η ≫
        (map₃Iso F q₁ q₂ q₃).inv) ▷ (F.map y₃ ≫ F.map z) ⊗≫
      F.map q₁ ◁ F.map q₂ ◁ (map₃Iso F q₃ y₃ z).hom ⊗≫
      (map₃Iso F q₁ q₂ (q₃ ≫ y₃ ≫ z)).hom := by
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right]
  simp [Pseudofunctor.map₂_associator, BicatSquare.map₂_associator_inv]
  calc
    _ = F.map p₁ ◁ (map₃Iso F p₂ k z).inv ⊗≫
        F.map p₁ ◁ F.map p₂ ◁ (F.map₂ c₀ ≫ (map₃Iso F y₁ y₂ y₃).inv) ▷ F.map z ⊗≫
        ((F.map p₁ ≫ F.map p₂ ≫ F.map y₁ ≫ F.map y₂) ◁ (F.mapComp y₃ z).inv ≫
          ((F.map p₁ ◁ (map₃Iso F p₂ y₁ y₂).hom ≫ (F.mapComp p₁ (p₂ ≫ y₁ ≫ y₂)).inv) ≫ F.map₂ η ≫
            (map₃Iso F q₁ q₂ q₃).inv) ▷ F.map (y₃ ≫ z)) ⊗≫
        F.map q₁ ◁ F.map q₂ ◁ (F.mapComp q₃ (y₃ ≫ z)).inv ⊗≫
        (map₃Iso F q₁ q₂ (q₃ ≫ y₃ ≫ z)).hom := by
      simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
        whiskerLeftIso_inv]
      bicategory
    _ = _ := by
      rw [whisker_exchange]
      simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
        whiskerLeftIso_inv]
      bicategory

/-- The image of the core of a rebracketing is made of the images of its two steps. -/
theorem map_rebracket_core {a b c d e q' k : B} {p₁ : a ⟶ b} {p₂ : b ⟶ c} {y₁ : c ⟶ d}
    {y₂ : d ⟶ e} {q₁ : a ⟶ q'} {G : q' ⟶ d} {q₂ : q' ⟶ k} {q₃ : k ⟶ e}
    (π : p₁ ≫ p₂ ≫ y₁ ⟶ q₁ ≫ G) (θ : G ≫ y₂ ⟶ q₂ ≫ q₃) :
    (F.map p₁ ◁ (map₃Iso F p₂ y₁ y₂).hom ≫ (F.mapComp p₁ (p₂ ≫ y₁ ≫ y₂)).inv) ≫
        F.map₂ (p₁ ◁ (α_ p₂ y₁ y₂).inv ≫ (α_ p₁ (p₂ ≫ y₁) y₂).inv ≫ π ▷ y₂ ≫
          (α_ q₁ G y₂).hom ≫ q₁ ◁ θ) ≫ (map₃Iso F q₁ q₂ q₃).inv =
      𝟙 (F.map p₁ ≫ F.map p₂ ≫ F.map y₁ ≫ F.map y₂) ⊗≫
        ((map₃Iso F p₁ p₂ y₁).hom ≫ F.map₂ π ≫ (F.mapComp q₁ G).hom) ▷ F.map y₂ ⊗≫
        F.map q₁ ◁ ((F.mapComp G y₂).inv ≫ F.map₂ θ ≫ (F.mapComp q₂ q₃).hom) ⊗≫ 𝟙 _ := by
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right]
  simp [BicatSquare.map₂_associator_inv, Pseudofunctor.map₂_associator]
  bicategory

end Canon

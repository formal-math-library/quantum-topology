import Canon.Lemmas.SSet.NerveSquare
import Canon.Models.NervePullbackSquare
import Canon.Models.NervePushoutSquare

/-!
# Pushout and pullback squares of a nerve, read on `Δ¹ × Δ¹`

The two triangles of the map `Δ¹ × Δ¹ ⟶ N D` of a commutative square form a pushout, or pullback,
square of the nerve exactly when the square is a pushout, or pullback, of `D`.
-/

noncomputable section

namespace SSet.NerveSquare

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite NervePushout NerveFiberLegs

universe u

variable {D : Type u} [SmallCategory D] {X U V Y : D} {t : X ⟶ U} {l : X ⟶ V} {r : U ⟶ Y}
  {b : V ⟶ Y} (w : t ≫ r = l ≫ b)

/-- The triangle of `squareMap` through the lower left corner. -/
theorem simplex_lower_squareMap :
    ((unitSquareTriangle 0 1).map (squareMap t l r b w)).simplex =
      ComposableArrows.mk₂ l b := by
  refine nerve_eq_of_δ ?_ ?_
  · rw [nerve.δ₂_mk₂_eq, Edge.CompStruct.d₂]
    exact ComposableArrows.ext₁ rfl rfl (by
      show 𝟙 X ≫ l = 𝟙 X ≫ l ≫ 𝟙 V
      simp)
  · rw [nerve.δ₀_mk₂_eq, Edge.CompStruct.d₀]
    exact ComposableArrows.ext₁ rfl rfl (by
      show b ≫ 𝟙 Y = 𝟙 V ≫ b ≫ 𝟙 Y
      simp)

/-- The triangle of `squareMap` through the upper right corner. -/
theorem simplex_upper_squareMap :
    ((unitSquareTriangle 1 0).map (squareMap t l r b w)).simplex =
      ComposableArrows.mk₂ t r := by
  refine nerve_eq_of_δ ?_ ?_
  · rw [nerve.δ₂_mk₂_eq, Edge.CompStruct.d₂]
    exact ComposableArrows.ext₁ rfl rfl (by
      show t ≫ 𝟙 U = 𝟙 X ≫ t ≫ 𝟙 U
      simp)
  · rw [nerve.δ₀_mk₂_eq, Edge.CompStruct.d₀]
    exact ComposableArrows.ext₁ rfl rfl (by
      show 𝟙 U ≫ r = 𝟙 U ≫ r ≫ 𝟙 Y
      simp)

/-- The triangles of the square of a commutative square form a pushout square of the nerve
exactly when the square is a pushout. -/
theorem isPushoutSquare_squareMap_iff :
    IsPushoutSquare ((unitSquareTriangle 0 1).map (squareMap t l r b w))
        ((unitSquareTriangle 1 0).map (squareMap t l r b w)) ↔ IsPushout t l r b := by
  rw [(isPushoutSquare_congr (σ₁ := sqτ₁ (PushoutCocone.mk r b w))
    (σ₂ := sqτ₂ (PushoutCocone.mk r b w)) (simplex_lower_squareMap w)
    (simplex_upper_squareMap w)).2.2, isPushoutSquare_nerve_iff]
  exact ⟨fun ⟨h⟩ ↦ IsPushout.of_isColimit h, fun h ↦ ⟨h.isColimit⟩⟩

/-- The triangles of the square of a commutative square form a pullback square of the nerve
exactly when the square is a pullback. -/
theorem isPullbackSquare_squareMap_iff :
    IsPullbackSquare ((unitSquareTriangle 0 1).map (squareMap t l r b w))
        ((unitSquareTriangle 1 0).map (squareMap t l r b w)) ↔ IsPullback t l r b := by
  rw [isPullbackSquare_congr (σ₁ := pbτ₁ (PullbackCone.mk t l w))
    (σ₂ := pbτ₂ (PullbackCone.mk t l w)) (simplex_lower_squareMap w)
    (simplex_upper_squareMap w), isPullbackSquare_nerve_iff]

end SSet.NerveSquare

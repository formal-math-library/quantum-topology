/-
Bands along vector fields.
-/
import Mathlib.Tactic

/-!
# Bands along vector fields
-/

universe v u

open CategoryTheory MonoidalCategory Set
open scoped Topology

noncomputable section

namespace RibbonGraphB

variable {C : Type u}

/-- The band over the set `S` along the vector field `v`, framed by the first coordinate
direction and coloured by `X`: each point with the positive multiples of `v` there and the
positive multiples of the first coordinate direction up to adding multiples of `v`. -/
def bandFigure (S : Set (ℝ × ℝ × ℝ)) (v : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (X : C) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ p ∈ S, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = (p, a • v p, b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • v p, X)}

theorem image_fst_bandFigure (S : Set (ℝ × ℝ × ℝ)) (v : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (X : C) :
    Prod.fst '' bandFigure S v X = S := by
  ext p
  constructor
  · rintro ⟨_, ⟨q, hq, a, -, b, -, c, rfl⟩, rfl⟩
    exact hq
  · exact fun hp => ⟨_, ⟨p, hp, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩

/-- The coloured points of a curve with velocities positive multiples of a field, framed by the
first coordinate direction, form a band. -/
theorem curve_eq_bandFigure {γ τ : ℝ → ℝ × ℝ × ℝ} {J : Set ℝ}
    {v : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {X : C} (h : ∀ s ∈ J, ∃ k > (0 : ℝ), τ s = k • v (γ s)) :
    {z | ∃ s ∈ J, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      z = (γ s, a • τ s, b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • τ s, X)} =
      bandFigure (γ '' J) v X := by
  ext z
  constructor
  · rintro ⟨s, hs, a, ha, b, hb, c, rfl⟩
    obtain ⟨k, hk, hτ⟩ := h s hs
    refine ⟨γ s, mem_image_of_mem γ hs, a * k, mul_pos ha hk, b, hb, c * k, ?_⟩
    simp only [hτ, smul_smul]
  · rintro ⟨_, ⟨s, hs, rfl⟩, a, ha, b, hb, c, rfl⟩
    obtain ⟨k, hk, hτ⟩ := h s hs
    refine ⟨s, hs, a / k, div_pos ha hk, b, hb, c / k, ?_⟩
    simp only [hτ, smul_smul, div_mul_cancel₀ _ hk.ne']

end RibbonGraphB

/-
Linearised equations along curves that can be solved up to finitely many values.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Solvable

/-!
# Equations that can nearly be solved

The linearised equation of a holomorphic curve can be solved on small parts of it, up to an error
that comes from cutting off the solutions. The errors lie in a compact set, so they are near
finitely many conormal spinors.

## Main definition

* `SeibergWitten.VortexSurface.IsNearlySolvable`: solutions up to a finite set.
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} [MeasurableSpace Y]
  [BorelSpace Y]

/-- Conormal spinors `w` of norm at most one with support in `Ω` are values of the linearised
equation of the curve, up to an element of `S` and an error of norm `δ`, on normal fields of norm
`K` with support in `Ω'`. -/
def IsNearlySolvable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (σ P B : ℝ → Y → ℍ[ℝ]) (d : ℝ)
    (foot : ℝ × Y → ℝ × Y) (Ω Ω' : Set (ℝ × Y)) (K δ : ℝ) (S : Set (ℝ → Y → ℍ[ℝ])) : Prop :=
  ∀ w : ℝ → Y → ℍ[ℝ], IsTestField univ w → IsTestField Ω (spread σ d foot w) →
    IsConormal he u v σ w → curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2) ≤ 1 →
      ∃ s ∈ S, ∃ η w' : ℝ → Y → ℍ[ℝ], IsTestField univ η ∧ IsTestField Ω' (spread σ d foot η) ∧
        (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) ∧ IsTestField univ w' ∧
        (∀ t y, σ t y = 0 →
          w' t y = curveOperator he u P B σ (normalField he u v σ d foot η) t y) ∧
        curveIntegral e σ foot (fun t y => ‖η t y‖ ^ 2) ≤ K ^ 2 ∧
        curveIntegral e σ foot (fun t y => ‖w' t y - w t y - s t y‖ ^ 2) ≤ δ ^ 2

/-- Nearly solvable equations stay so for larger bounds and more errors. -/
theorem IsNearlySolvable.mono {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ}
    {foot : ℝ × Y → ℝ × Y} {Ω Ω' : Set (ℝ × Y)} {K K' δ δ' : ℝ} {S S' : Set (ℝ → Y → ℍ[ℝ])}
    (h : IsNearlySolvable he u v σ P B d foot Ω Ω' K δ S) (hK : 0 ≤ K) (hK' : K ≤ K') (hδ : 0 ≤ δ)
    (hδ' : δ ≤ δ') (hS : S ⊆ S') : IsNearlySolvable he u v σ P B d foot Ω Ω' K' δ' S' := by
  intro w h1 h2 h3 h4
  obtain ⟨s, hs, η, w', h5, h6, h7, h8, h9, h10, h11⟩ := h w h1 h2 h3 h4
  exact ⟨s, hS hs, η, w', h5, h6, h7, h8, h9, h10.trans (pow_le_pow_left₀ hK hK' 2),
    h11.trans (pow_le_pow_left₀ hδ hδ' 2)⟩

end SeibergWitten.VortexSurface

/-
Adjoints of linearised equations along curves that can be solved up to finitely many values.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Solvable

/-!
# Adjoint equations that can nearly be solved

The adjoint of the linearised equation of a holomorphic curve takes conormal spinors to normal
fields. It can be solved on small parts of the curve, up to an error that comes from cutting off the
solutions. The errors lie in a compact set, so they are near finitely many normal fields.

## Main definitions

* `SeibergWitten.VortexSurface.IsDualValue`: values of the adjoint, up to a small error.
* `SeibergWitten.VortexSurface.IsNearlyDualSolvable`: solutions up to a finite set.
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} [MeasurableSpace Y]
  [BorelSpace Y]

/-- The spinor `g` is the value of the adjoint of the linearised equation of the curve at `w`, up to
an error of norm `δ`. The adjoint is taken on normal fields `η` with support in `Ω`. -/
def IsDualValue (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (σ P B : ℝ → Y → ℍ[ℝ]) (d : ℝ)
    (foot : ℝ × Y → ℝ × Y) (Ω : Set (ℝ × Y)) (w g : ℝ → Y → ℍ[ℝ]) (δ : ℝ) : Prop :=
  ∀ η w' : ℝ → Y → ℍ[ℝ], IsTestField univ η → IsTestField Ω (spread σ d foot η) →
    (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) → IsTestField univ w' →
    (∀ t y, σ t y = 0 →
      w' t y = curveOperator he u P B σ (normalField he u v σ d foot η) t y) →
    |curveIntegral e σ foot fun t y => ⟪g t y, η t y⟫ - ⟪w t y, w' t y⟫| ≤
      δ * √(curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2)

/-- Normal fields `g` of norm at most one with support in `Ω` are values of the adjoint of the
linearised equation of the curve, up to an element of `S` and an error of norm `δ`, on conormal
spinors of norm `K` with support in `Ω'`. The adjoint is taken on normal fields with support in
`Ω₀`. -/
def IsNearlyDualSolvable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (σ P B : ℝ → Y → ℍ[ℝ]) (d : ℝ)
    (foot : ℝ × Y → ℝ × Y) (Ω₀ Ω Ω' : Set (ℝ × Y)) (K δ : ℝ) (S : Set (ℝ → Y → ℍ[ℝ])) : Prop :=
  ∀ g : ℝ → Y → ℍ[ℝ], IsTestField univ g → IsTestField Ω (spread σ d foot g) →
    (∀ t y, imQ (v t y) * g t y = g t y * imQ (direction he u y)) →
    curveIntegral e σ foot (fun t y => ‖g t y‖ ^ 2) ≤ 1 →
      ∃ s ∈ S, ∃ w : ℝ → Y → ℍ[ℝ], IsTestField univ w ∧ IsTestField Ω' (spread σ d foot w) ∧
        IsConormal he u v σ w ∧ curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2) ≤ K ^ 2 ∧
        IsDualValue he u v σ P B d foot Ω₀ w (fun t y => g t y + s t y) δ

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ}
  {foot : ℝ × Y → ℝ × Y} {Ω₀ Ω Ω' : Set (ℝ × Y)} {K K' δ δ' : ℝ}

/-- Nearly solvable adjoint equations stay so for larger bounds and more errors. -/
theorem IsNearlyDualSolvable.mono {S S' : Set (ℝ → Y → ℍ[ℝ])}
    (h : IsNearlyDualSolvable he u v σ P B d foot Ω₀ Ω Ω' K δ S) (hK : 0 ≤ K) (hK' : K ≤ K')
    (hδ : δ ≤ δ') (hS : S ⊆ S') : IsNearlyDualSolvable he u v σ P B d foot Ω₀ Ω Ω' K' δ' S' := by
  intro g h1 h2 h3 h4
  obtain ⟨s, hs, w, h5, h6, h7, h8, h9⟩ := h g h1 h2 h3 h4
  exact ⟨s, hS hs, w, h5, h6, h7, h8.trans (pow_le_pow_left₀ hK hK' 2), fun η w' h1 h2 h3 h4 h5 =>
    (h9 η w' h1 h2 h3 h4 h5).trans (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))⟩

end SeibergWitten.VortexSurface

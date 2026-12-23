/-
Curves on which the adjoint of the linearised equation can be solved.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Solvable

/-!
# The adjoint of the linearised equation

The linearised equation along a holomorphic curve may have a kernel of finite dimension. We say that
its adjoint can be solved on a part of the curve, up to a combination of given normal fields and a
small error. Then the products with these normal fields control the kernel.

## Main definition

* `SeibergWitten.VortexSurface.IsDualSolvable`: the adjoint equation can be solved.
-/

open MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} [MeasurableSpace Y]
  [BorelSpace Y]

/-- Normal fields `g` with support in `Ω` are values of the adjoint of the linearised equation on
conormal spinors `w` with support in `Ω'`, up to a combination of the normal fields `q i` and an
error with the factor `δ`. The spinor and the coefficients are bounded by `K g`. The adjoint is
taken on normal fields `η` with support in `Ω₀`. -/
def IsDualSolvable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (σ P B : ℝ → Y → ℍ[ℝ]) (d : ℝ)
    (foot : ℝ × Y → ℝ × Y) {m : ℕ} (q : Fin m → ℝ → Y → ℍ[ℝ]) (Ω₀ Ω Ω' : Set (ℝ × Y)) (K δ : ℝ) :
    Prop :=
  ∀ g : ℝ → Y → ℍ[ℝ], IsTestField Set.univ g → IsTestField Ω (spread σ d foot g) →
    (∀ t y, imQ (v t y) * g t y = g t y * imQ (direction he u y)) →
      ∃ (w : ℝ → Y → ℍ[ℝ]) (c : Fin m → ℝ), IsTestField Set.univ w ∧
        IsTestField Ω' (spread σ d foot w) ∧ IsConormal he u v σ w ∧
        ∑ i, c i ^ 2 + curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2) ≤
          K ^ 2 * curveIntegral e σ foot (fun t y => ‖g t y‖ ^ 2) ∧
        ∀ η w' : ℝ → Y → ℍ[ℝ], IsTestField Set.univ η → IsTestField Ω₀ (spread σ d foot η) →
          (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) →
          IsTestField Set.univ w' → (∀ t y, σ t y = 0 →
            w' t y = curveOperator he u P B σ (normalField he u v σ d foot η) t y) →
          curveIntegral e σ foot
              (fun t y => ⟪g t y - ∑ i, c i • q i t y, η t y⟫ - ⟪w t y, w' t y⟫) ^ 2 ≤
            δ ^ 2 * curveIntegral e σ foot (fun t y => ‖g t y‖ ^ 2) *
              curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2

end SeibergWitten.VortexSurface

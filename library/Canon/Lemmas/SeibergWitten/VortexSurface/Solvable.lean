/-
Curves whose linearised equation can be solved on parts of them.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Mode

/-!
# Solvable equations along curves

The zeros of a normal section `σ` are a holomorphic curve. We say that its linearised equation can
be solved on a part of the curve, up to a small error, by normal fields with support in a larger
part. The norms are those in mean square on the curve.

## Main definitions

* `SeibergWitten.VortexSurface.curveIntegral`: the integral over the curve.
* `SeibergWitten.VortexSurface.curveRegion`: the normal discs of a part of the curve, and all points
  that are not on normal discs.
* `SeibergWitten.VortexSurface.IsSolvable`: the linearised equation can be solved.
-/

open Filter Manifold MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.LargeField Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The points that are not on the normal disc of a zero of `σ` outside the set `Z`. -/
def curveRegion (σ : ℝ → Y → ℍ[ℝ]) (d : ℝ) (foot : ℝ × Y → ℝ × Y) (Z : Set (ℝ × Y)) :
    Set (ℝ × Y) :=
  {p | ‖σ p.1 p.2‖ < d → foot p ∈ Z}

variable [MeasurableSpace Y] [BorelSpace Y]

/-- The integral of `f` over the zeros of the normal section `σ`. It is the limit of means over
small normal discs. -/
def curveIntegral (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (σ : ℝ → Y → ℍ[ℝ])
    (foot : ℝ × Y → ℝ × Y) (f : ℝ → Y → ℝ) : ℝ :=
  limUnder (𝓝[>] 0) fun r : ℝ => (Real.pi * r ^ 2)⁻¹ *
    ∫ p in {p : ℝ × Y | ‖σ p.1 p.2‖ < r}, f (foot p).1 (foot p).2 ∂(volume.prod (frameVolume e))

/-- Conormal spinors `w` with support in `Ω` are values of the linearised equation of the curve, up
to an error with the factor `δ`, on normal fields with support in `Ω'` that are bounded by `K w`. -/
def IsSolvable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (σ P B : ℝ → Y → ℍ[ℝ]) (d : ℝ)
    (foot : ℝ × Y → ℝ × Y) (Ω Ω' : Set (ℝ × Y)) (K δ : ℝ) : Prop :=
  ∀ w : ℝ → Y → ℍ[ℝ], IsTestField Set.univ w → IsTestField Ω (spread σ d foot w) →
    IsConormal he u v σ w → ∃ η w' : ℝ → Y → ℍ[ℝ], IsTestField Set.univ η ∧
      IsTestField Ω' (spread σ d foot η) ∧
      (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) ∧ IsTestField Set.univ w' ∧
      (∀ t y, σ t y = 0 →
        w' t y = curveOperator he u P B σ (normalField he u v σ d foot η) t y) ∧
      curveIntegral e σ foot (fun t y => ‖η t y‖ ^ 2) ≤
        K ^ 2 * curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2) ∧
      curveIntegral e σ foot (fun t y => ‖w' t y - w t y‖ ^ 2) ≤
        δ ^ 2 * curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2

end SeibergWitten.VortexSurface

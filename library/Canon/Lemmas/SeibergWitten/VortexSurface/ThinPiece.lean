/-
Pieces of the product where spinors are small on thin sets only.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.LocalMeans
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowField

/-!
# Thin pieces

The linearised Seiberg-Witten equations have mass where the spinor is large, so variations that
nearly solve the equations are small there in square mean. Near the zeros of the spinor this fails,
but they have small volume. We state the resulting estimate on pieces of any size.

## Main definitions

* `SeibergWitten.VortexSurface.HasLocalMeans`: the estimate on a piece.
* `SeibergWitten.VortexSurface.IsThinPiece`: pieces where the spinor is small on thin sets only.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (y : Y) → TangentSpace (𝓡 3) y)

/-- The estimate `HasSmallMeans` near the support of the function `ξ`, where everything but `(A, φ)`
changes on the length `l`. -/
def HasLocalMeans (K l : ℝ) (ξ Λ : ℝ → Y → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) : Prop :=
  let T := tsupport fun p : ℝ × Y => ξ p.1 p.2
  ∀ (b : ℝ → ℝ) (V : ℝ → Y → SpinorPair) (δ R s : ℝ), ContDiff ℝ ∞ b → HasCompactSupport b →
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => V p.1 p.2) → 0 ≤ δ →
    K * δ ≤ 1 → 1 ≤ s → (∀ t y, ‖V t y‖ ≤ δ * Λ t y) →
    meanOn e T (fun t y => b t • V t y) ≤ l * R → meanOn e T (fun t y => deriv b t • V t y) ≤ R →
    meanOn e T (fun t y => b t • (pathHessian he u 1 A φ V t y +
      pathQuadratic (direction he u y) (V t y) (V t y))) ≤ R →
    pathMean e (fun t y => (ξ t y * b t) • V t y) ≤
      K * (s * δ * √(l * ∫ t, (b t ^ 2 + deriv b t ^ 2)) + l * R / s)

/-- Near the support of the function `ξ` the field differs by at most `K` from a field whose spinor
is large where a weight is, up to a change of gauge, and the weight is small on thin sets only. -/
def IsThinPiece (K ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (ξ : ℝ → Y → ℝ) : Prop :=
  ∃ (θ w : ℝ → Y → ℝ) (Ω : Set (ℝ × Y)) (A' φ' : ℝ → Y → ℍ[ℝ]),
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => ξ p.1 p.2) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => θ p.1 p.2) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => w p.1 p.2) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A' p.1 p.2) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ' p.1 p.2) ∧
    tsupport (fun p : ℝ × Y => ξ p.1 p.2) ⊆ Ω ∧
    (∀ t y j, |ξ t y| ≤ 1 ∧ |pathDeriv e ξ t y (unit j)| ≤ K) ∧
    IsMassiveWeight he u Ω K ρ A' φ' w ∧
    (∀ t s, 1 ≤ s → (volume.prod (frameVolume e)).real
      {p | p ∈ Ω ∧ p.1 ∈ Icc t (t + 1) ∧ ρ * |w p.1 p.2| ≤ s} ≤ K * (s / ρ) ^ 2) ∧
    ∀ t y, (t, y) ∈ Ω → ‖A' t y‖ ≤ K * ρ ∧ ‖φ' t y‖ ≤ K * ρ ∧
      ‖A t y - 2 * pathGradient e θ t y - A' t y‖ ≤ K ∧
      ‖spinorSMul (direction he u y) (exp (θ t y * I)) (φ t y) - φ' t y‖ ≤ K

end SeibergWitten.VortexSurface

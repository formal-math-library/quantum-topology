/-
Uniform estimates for the linearised Seiberg-Witten equations at vortices along surfaces.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Parity

/-!
# Uniform estimates with slow directions

Vortices of width `ρ⁻¹` along a surface move easily, so the linearised Seiberg-Witten equations have
no right inverse with small norm. But slow and fast parts of fields are of different size. Up to
small powers `ρ ^ τ` the estimates of this file hold, and they suffice to correct approximate
solutions.

## Main definitions

* `SeibergWitten.VortexSurface.pathError`: the error of a connection and a spinor in the equations.
* `SeibergWitten.VortexSurface.IsSlowlySmall`: small variations of the vortices.
* `SeibergWitten.VortexSurface.IsUniformlyOnto`: the estimates.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
  (u : (y : Y) → TangentSpace (𝓡 3) y) (v m w : ℝ → Y → Fin 3 → ℝ) (τ ρ : ℝ) (χ : ℝ → Y → ℝ)
  (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair)

/-- The error of the connection with the one-form `A` and the spinor `φ` in the Seiberg-Witten
equations on the product with the perturbation `w`. -/
def pathError (t : ℝ) (y : Y) : SpinorPair :=
  WithLp.toLp 2 ((1 / 2 : ℝ) • (pathCurvature he u A t y -
    φ t y * imQ (direction he u y) * star (φ t y) + imQ (w t y)), pathDirac he u A φ t y)

/-- The fast part of a variation near vortices along a surface with the tangent planes `m`. The
function `χ` is one near the surface. -/
def fastVariation (t : ℝ) (y : Y) : SpinorPair :=
  V t y - χ t y • slowPart (v t y) (m t y) (direction he u y) (V t y)

variable [MeasurableSpace Y] [BorelSpace Y]

/-- A variation of vortices of width `ρ⁻¹` that moves them by less than their width, with a small
fast part. -/
def IsSlowlySmall : Prop :=
  ∀ s, windowFour e V s ≤ ρ ^ (τ - 1 / 2) ∧
    windowFour e (fastVariation he u v m χ V) s ≤ ρ ^ (τ - 1)

/-- The equations that are linearised at the connection with the one-form `A` and the spinor `φ` are
onto, with bounds for vortices of width `ρ⁻¹` up to the factor `ρ ^ τ`. -/
structure IsUniformlyOnto : Prop where
  continuous_cutoff : Continuous fun p : ℝ × Y => χ p.1 p.2
  continuous_plane : Continuous fun p : ℝ × Y => m p.1 p.2
  cutoff_mem (t : ℝ) (y : Y) : χ t y ∈ Set.Icc 0 1
  dotProduct_plane_le (t : ℝ) (y : Y) : m t y ⬝ᵥ m t y ≤ 1
  abs_inner_le (F U : ℝ → Y → SpinorPair) (hF : IsTestField Set.univ F)
    (hU : IsTestField Set.univ U) :
    |∫ p : ℝ × Y, ⟪F p.1 p.2, U p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
      ρ ^ τ * (pathMean e (fun t y =>
        χ t y • slowValue (v t y) (m t y) (direction he u y) (F t y)) +
          ρ ^ (-1 / 4 : ℝ) * pathMean e F) * pathMean e (pathHessian he u (-1) A φ U)
  pathFour_sq_le (V : ℝ → Y → SpinorPair) (hV : IsTestField Set.univ V) :
    pathFour e V ^ 2 ≤ ρ ^ τ * (ρ * pathMean e V *
      (pathMean e V + pathMean e (pathHessian he u 1 A φ V)) +
        pathMean e (pathHessian he u 1 A φ V) ^ 2)
  pathFour_fastVariation_le (V : ℝ → Y → SpinorPair) (hV : IsTestField Set.univ V) :
    pathFour e (fastVariation he u v m χ V) ≤
      ρ ^ τ * (pathMean e V + pathMean e (pathHessian he u 1 A φ V))

end SeibergWitten.VortexSurface

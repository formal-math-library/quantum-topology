/-
The variation of the clock when the zeros of a solution move.
-/
import Canon.Lemmas.SeibergWitten.LargeField.LineCurvature
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine

/-!
# The clock and the zeros

The clock of a solution of the Seiberg-Witten equations is a mean of its curvature, which is
concentrated near the zeros. We describe how it changes when these move.

## Main definitions

* `SeibergWitten.MovingPath.clockVariation`: this change.
-/

open Complex Manifold MeasureTheory Metric Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

/-- The product of two two-forms on `ℂ × ℂ`, as a multiple of the volume. -/
def formProduct (θ τ : ℂ × ℂ → ℂ × ℂ → ℝ) : ℝ :=
  θ (1, 0) (I, 0) * τ (0, 1) (0, I) - θ (1, 0) (0, 1) * τ (I, 0) (0, I) +
    θ (1, 0) (0, I) * τ (I, 0) (0, 1) + θ (I, 0) (0, 1) * τ (1, 0) (0, I) -
      θ (I, 0) (0, I) * τ (1, 0) (0, 1) + θ (0, 1) (0, I) * τ (1, 0) (I, 0)

/-- The volume of the vectors `W`, `V`, `h` and `v h`. -/
def lineVolume (v : Fin 3 → ℝ) (W V h : ℍ[ℝ]) : ℝ :=
  ⟪imQ v * W, V⟫ * ‖h‖ ^ 2 - ⟪W, h⟫ * ⟪V, imQ v * h⟫ + ⟪W, imQ v * h⟫ * ⟪V, h⟫

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The variation of the clock `b`, `η` when a surface is moved by `V`, in the coordinates `Ψ` along
the surface. -/
def clockVariation (v : ℝ → Y → Fin 3 → ℝ) (b : ℝ → ℝ) (η : Y → Fin 3 → ℝ) (Ψ : ℂ × ℂ → ℝ × Y)
    (V : ℝ × Y → ℍ[ℝ]) : ℝ :=
  ∫ ζ in ball (0 : ℂ) 1, let p := Ψ (ζ, 0)
    lineVolume (v p.1 p.2) (clockField he b η p.1 p.2).fst (V p) (boxQuaternion he Ψ (ζ, 0) (1, 0))

end SeibergWitten.MovingPath

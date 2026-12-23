/-
Functions that measure the time of a field near a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.PathIntegral

/-!
# Clocks

Translations in the time act on the fields on the product of the line with a three-manifold. A field
that is near a given one is determined up to a small translation; a function against which `|φ|²` is
integrated fixes this translation.

## Main definition

* `SeibergWitten.VortexSurface.IsClock`
-/

open Manifold MeasureTheory
open scoped ContDiff Manifold Quaternion

namespace SeibergWitten.VortexSurface

/-- The function `b` measures the time of fields near `φ`: its integral against `|φ|²` changes by at
least `ρ⁴ / K` under translations of the time. -/
structure IsClock {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (K ρ : ℝ) (φ : ℝ → Y → ℍ[ℝ]) (b : ℝ → Y → ℝ) :
    Prop where
  isTestField : IsTestField Set.univ b
  pathMean_le : pathMean e b ≤ K * ρ ^ 2
  pathMean_deriv_le : pathMean e (fun t y => deriv (fun s => b s y) t) ≤ K * ρ ^ 3
  integral_abs_le : ∫ p : ℝ × Y, |b p.1 p.2| ∂(volume.prod (frameVolume e)) ≤ K * ρ
  integral_abs_deriv_le :
    ∫ p : ℝ × Y, |deriv (fun s => b s p.2) p.1| ∂(volume.prod (frameVolume e)) ≤ K * ρ ^ 2
  le_integral : ρ ^ 4 ≤ K * -∫ p : ℝ × Y, deriv (fun s => b s p.2) p.1 * ‖φ p.1 p.2‖ ^ 2
    ∂(volume.prod (frameVolume e))

end SeibergWitten.VortexSurface

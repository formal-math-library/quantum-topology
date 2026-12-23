/-
The error of smooth fields in the Seiberg-Witten equations is continuous.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Estimates
import Canon.Lemmas.SeibergWitten.VortexSurface.PathCalculus

/-!
# Continuity of the error

The error of a smooth connection and a smooth spinor in the Seiberg-Witten equations on the product
of the line with a three-manifold is continuous if the perturbation is.

## Main results

* `SeibergWitten.VortexSurface.continuous_pathError`: the error is continuous.
-/

open Manifold MonopoleFloer SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **The error of smooth fields is continuous.** -/
theorem continuous_pathError (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {w : ℝ → Y → Fin 3 → ℝ} (hw : Continuous fun p : ℝ × Y => w p.1 p.2) {A φ : ℝ → Y → ℍ[ℝ]}
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2) :
    Continuous fun p : ℝ × Y => pathError he u w A φ p.1 p.2 := by
  have h1 : Continuous fun p : ℝ × Y => imQ (direction he u p.2) :=
    imQCLM.continuous.comp (hn.continuous.comp continuous_snd)
  have h2 : Continuous fun p : ℝ × Y => pathCurvature he u A p.1 p.2 -
      φ p.1 p.2 * imQ (direction he u p.2) * star (φ p.1 p.2) + imQ (w p.1 p.2) :=
    ((contMDiff_pathCurvature hn hA).continuous.sub
      ((hφ.continuous.mul h1).mul hφ.continuous.star)).add (imQCLM.continuous.comp hw)
  exact (WithLp.prod_continuous_toLp 2 _ _).comp
    ((h2.const_smul (1 / 2 : ℝ)).prodMk (contMDiff_pathDirac hn hA hφ).continuous)

end SeibergWitten.VortexSurface

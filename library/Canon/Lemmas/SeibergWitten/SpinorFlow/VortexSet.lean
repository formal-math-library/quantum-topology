/-
Vortices along a set of closed orbits with multiplicities.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Vacuum
import Canon.Lemmas.SeibergWitten.VortexLine.Approximate
import Canon.Lemmas.SeibergWitten.VortexSurface.Basic

/-!
# Vortices along a set of closed orbits

## Main definitions

* `SeibergWitten.VortexLine.LinearTube.orbit`: the closed orbit of a tube.
* `SeibergWitten.SpinorFlow.IsVortexSet`: radial vortices along the orbits of tubes, and a vacuum
  with their phases.
-/

open Manifold SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The closed orbit of a tube. -/
def VortexLine.LinearTube.orbit (T : LinearTube e) : Set Y := T '' {p | p.2 = 0}

/-- Radial vortices of the degrees `d i` along the orbits of the tubes `T i`, with their
corrections, and a vacuum with the phases of these vortices. The orbits with a degree greater than
one are elliptic. -/
structure SpinorFlow.IsVortexSet (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (X : (y : Y) → TangentSpace (𝓡 3) y) (v : Y → Fin 3 → ℝ) {ι : Type*} (T : ι → LinearTube e)
    (κ : ℝ) (d : ι → ℕ) (g : ι → ℂ → ℝ) (η : ι → ℝ → ℂ → EuclideanSpace ℂ (Fin 2))
    (x : MonopoleFloer.Field Y) : Prop where
  isAdapted (i : ι) : (T i).IsAdapted he X v 0
  contDiff (i : ι) : ContDiff ℝ ∞ (g i)
  eq_of_norm_eq (i : ι) (z w : ℂ) : ‖z‖ = ‖w‖ → g i z = g i w
  isVortex (i : ι) : IsVortex κ (realConnection (g i)) fun z => z ^ d i * Real.exp (g i z)
  isCorrection (i : ι) : IsCorrection (T i) κ (realConnection (g i))
    (fun z => z ^ d i * Real.exp (g i z)) (η i)
  le_one_or (i : ι) : d i ≤ 1 ∨ (T i).shear = 0 ∧ ∃ ν, ∀ t, (T i).rotation t = ν
  isVacuum : LargeField.IsVacuum he X v (⋃ i, (T i).orbit) x
  eq_orbitSpinor (i : ι) (p : ℝ × ℂ) : p.2 ≠ 0 → ‖p.2‖ < (T i).radius →
    x.2 (T i p) = VortexSurface.orbitSpinor ((p.2 / ‖p.2‖) ^ d i)

end SeibergWitten

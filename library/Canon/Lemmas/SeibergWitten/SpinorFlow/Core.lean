/-
Spinors without zeros near a vortex.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Tube

/-!
# Spinors without zeros near a vortex

The spinor of a vortex has a zero on the plane. A second section that is holomorphic for the same
connection and has no zero there makes it a spinor without zeros. At such a pair, and at all large
multiples of it, the extended Hessian of the functional of Chern, Simons and Dirac has no kernel.

## Main definitions

* `SeibergWitten.PlaneVortex.IsHolomorphicPair`: such pairs of sections.
* `SeibergWitten.VortexLine.LinearTube.core`: the second section along a closed orbit.
-/

open Complex StableMappingClass.Moduli
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten

/-- Two bounded sections on the plane that are holomorphic for the connection `q` and have no zero
in common, not even in the limit at infinity. -/
structure PlaneVortex.IsHolomorphicPair (q α β : ℂ → ℂ) : Prop where
  contDiff_connection : ContDiff ℝ ∞ q
  contDiff_fst : ContDiff ℝ ∞ α
  contDiff_snd : ContDiff ℝ ∞ β
  dbar_fst (z : ℂ) : dbar q α z = 0
  dbar_snd (z : ℂ) : dbar q β z = 0
  exists_le : ∃ m : ℝ, 0 < m ∧ ∀ z, m ≤ ‖α z‖ ^ 2 + ‖β z‖ ^ 2
  exists_norm_le : ∃ C : ℝ, ∀ z, ‖q z‖ ≤ C ∧ ‖α z‖ ≤ C ∧ ‖β z‖ ≤ C ∧
    ‖β z * del q α z - α z * del q β z‖ ≤ C ∧ |(wirtinger q z).im| ≤ C

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The second part which is added to the spinor near the orbit to remove its zeros. -/
def VortexLine.LinearTube.core (T : LinearTube e) (κ : ℝ) (g : ℂ → ℝ) (ρ : ℝ) (p : ℝ × ℂ) : ℍ[ℝ] :=
  ((ρ * √(2 * κ) * T.cutoff p.2 * Real.exp (g (ρ * p.2)) : ℝ) : ℍ[ℝ])

end SeibergWitten

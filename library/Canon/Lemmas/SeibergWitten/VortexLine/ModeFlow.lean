/-
The linearised equation on the zero modes of a vortex along a closed orbit.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.ZeroModes
import Canon.Lemmas.SeibergWitten.VortexLine.IsDecaying
import Canon.Lemmas.SeibergWitten.VortexLine.Tube

/-!
# The flow on the zero modes along a closed orbit

Along a closed orbit the linearised equations at a vortex with its correction are a linear
differential equation `s' = A s` on the zero modes of the vortex, up to terms of higher order.

## Main definition

* `SeibergWitten.VortexLine.IsModeFlow`: this equation, without periodic solutions.
-/

open Complex SeibergWitten.PlaneVortex
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The linearised equation on the zero modes `m` of the vortex along the orbit is `s' = A s`, with
the second parts `N s`, and it has no periodic solution but zero. -/
structure IsModeFlow (T : LinearTube e) (κ : ℝ) (q α : ℂ → ℂ)
    (η : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)) {n : ℕ} (m : Module.Basis (Fin n) ℂ (zeroModes κ q α))
    (A : ℝ → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ))
    (N : ℝ × ℂ → (Fin n → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin 2)) : Prop where
  contDiff : ContDiff ℝ ∞ A
  hasDecay : HasDecay N
  periodic (t : ℝ) (z : ℂ) : A (t + T.period) = A t ∧ N (t + T.period, z) = N (t, z)
  equation (t : ℝ) (z : ℂ) (s : Fin n → ℂ) : adjointLinearised κ q α (fun w => N (t, w) s) z +
    bracketFirst κ ((∑ j, s j • m j : zeroModes κ q α).1 z) (η t z) +
    I • (transport q (T.rotation t) (T.shear t) (∑ j, s j • m j : zeroModes κ q α).1 z +
      (∑ j, A t s j • m j : zeroModes κ q α).1 z) = 0
  eq_zero (s : ℝ → Fin n → ℂ) (hs : ∀ t, HasDerivAt s (A t (s t)) t)
    (hp : ∀ t, s (t + T.period) = s t) : s = 0

end SeibergWitten.VortexLine

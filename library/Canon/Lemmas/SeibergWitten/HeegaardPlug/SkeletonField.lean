/-
Fields along the lines of a skeleton.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Skeleton
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# Fields along the lines of a skeleton

The lines of a skeleton are the trajectories of fields along which the time increases.

## Main definition

* `SeibergWitten.HeegaardPlug.Skeleton.IsField`: these fields.
-/

open HeegaardFloer Manifold Set
open scoped ContDiff Manifold

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}

/-- The time increases along the field `w`, whose trajectories through the surface are the lines. -/
structure Skeleton.IsField (L : Skeleton o ι a b) (w : (x : M) → TangentSpace (𝓡 3) x) : Prop where
  mfderiv_time_pos (x : M) (hx : w x ≠ 0) :
    0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) L.time x (w x))
  exists_trajectory (p : S) : ∃ γ : ℝ → M, IsMIntegralCurve γ w ∧ γ 0 = ι p ∧
    range γ = L.line '' {q ∈ L.line.source | q.1 = p}

end SeibergWitten.HeegaardPlug

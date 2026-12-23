/-
Densities which bound the distance of a pair from the vacua.
-/
import Canon.Lemmas.Manifold.FrameStokes
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.Rotation
import Canon.MonopoleFloer.Configuration

/-!
# The distance from the vacua

For a large perturbation `r v` along a unit field, the spinor of a solution has a length near `√r`
and is nearly parallel, off small neighbourhoods of curves.  A density with an integral of order
`1 / r` bounds the difference.

## Main definition

* `SeibergWitten.FlowAsymptotics.IsVacuumDensity`: these densities.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MonopoleFloer

namespace SeibergWitten.FlowAsymptotics

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- Where the function `f` is small, the spinor of the pair `x` has a length near `√r`, and it is
nearly parallel at the scale `1 / √r`. -/
structure IsVacuumDensity (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (K r : ℝ) (x : MonopoleFloer.Field Y) (f : Y → ℝ) :
    Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f
  nonneg (y : Y) : 0 ≤ f y
  le (y : Y) : f y ≤ K
  abs_frameDeriv_le (k : Fin 3) (y : Y) : |frameDeriv e k f y| ≤ K * √r
  abs_frameCurl_le (k : Fin 3) (y : Y) :
    |frameCurl he (fun k y => x.1 y k) k y| ≤ K * (r * f y + 1)
  abs_sub_norm_sq_le (y : Y) : |r - ‖x.2 y‖ ^ 2| ≤ r * f y
  norm_twistedDeriv_sq_le (k : Fin 3) (y : Y) : ‖twistedDeriv e (fun y => imQ (direction he u y))
    (fun k y => x.1 y k / 2) k x.2 y‖ ^ 2 ≤ K * r * (r * f y + 1)

end SeibergWitten.FlowAsymptotics

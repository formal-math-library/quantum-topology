import Canon.Lemmas.Port.Manifold.Disc.Morse
import Canon.Lemmas.Port.Manifold.Unknot.Tube

/-!
# Flat discs spanning translated unit circles, and a linked pair of circles

The closed unit disc placed in a horizontal plane of `ℝ³` is a smoothly embedded compact surface
whose boundary is the translated unit circle. A meridian of the unit circle gives with it the
simplest linked pair.
-/

noncomputable section

open Module Topology
open scoped Manifold ContDiff

namespace Port.UnknotTube

open Port.Manifold (CollaredDisc)

/-- The horizontal plane, as a linear map. -/
def planeMap : ℂ →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => !₂[z.re, z.im, 0]
      map_add' := fun z w => by ext i; fin_cases i <;> simp
      map_smul' := fun c z => by ext i; fin_cases i <;> simp }

/-- The flat unit disc about `b`. -/
def flatDisc (b : V) (z : CollaredDisc) : V := b + planeMap (CollaredDisc.val z)

theorem connectedSpace_collaredDisc : ConnectedSpace CollaredDisc := by
  have hball : IsConnected {z : ℂ | ‖z‖ ≤ 1} := by
    rw [show {z : ℂ | ‖z‖ ≤ 1} = Metric.closedBall (0 : ℂ) 1 by ext; simp]
    exact (convex_closedBall (0 : ℂ) 1).isConnected ⟨0, by simp⟩
  exact isConnected_iff_connectedSpace.1 hball

end Port.UnknotTube

end

/-
Interpolating data outside the interval of interpolation.
-/
import Canon.InstantonFloer.Closed.Continuation
import Canon.Lemmas.SeibergWitten.Reduction.Main

/-!
# The flow equation of interpolating data at the two ends

Before the time `0` the time dependent flow equation of interpolating data is the flow equation of
the first choice of metric and perturbation, and after the time `1` that of the second, in the
frame of the second.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

/-- The matrix of one oriented frame in another has positive determinant. -/
theorem det_transition_pos (e e' : OrientedFrame o) (x : M) : 0 < (e.transition e' x).det :=
  SeibergWitten.det_frameMatrix_pos_of_orientation_eq e.isFrame e'.isFrame _ x
    ((e.positive x).trans (e'.positive x).symm)

end FarTopology.InstantonClosed

end

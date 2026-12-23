/-
The part of order zero of an extended Hessian is symmetric.
-/
import Canon.Lemmas.MonopoleFloer.Levels.SpinorLimits

/-!
# The parts of order zero are symmetric

The extended Hessian at a pair is the symmetric operator of the slice and a part of order zero,
which is symmetric as well.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.adjoint_limitTerm`
-/

open MonopoleFloer UniformSpace
open ContinuousLinearMap (adjoint)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- **The part of order zero** of an extended Hessian is symmetric. -/
theorem SliceDatum.adjoint_limitTerm (D : SliceDatum) {x : MonopoleFloer.Field D.Slice}
    (hx : IsSmoothField x) : adjoint (D.limitTerm hx) = D.limitTerm hx := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun v w => ?_).symm
  refine Completion.induction_on₂ v w (isClosed_eq ?_ ?_) fun v w => ?_
  · exact ((D.limitTerm hx).continuous.comp continuous_fst).inner continuous_snd
  · exact continuous_fst.inner ((D.limitTerm hx).continuous.comp continuous_snd)
  · rw [D.limitTerm_coe hx, D.limitTerm_coe hx, Completion.inner_coe, Completion.inner_coe]
    exact (isSymmetric_hessian hx).sub
      (D.isParallelSymbol_slicePairSymbol.isSymmetric_operator inner_slicePairSymbol) v w

end FurtherProofs.MonopoleKnot

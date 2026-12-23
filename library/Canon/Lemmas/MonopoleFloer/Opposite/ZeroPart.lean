/-
The linear part at a nondegenerate monopole.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.OppositeFrame
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Flow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Kernel

/-!
# The linear part at a nondegenerate monopole

The perturbed operator of a nondegenerate monopole is injective.
-/

open FarTopology.InstantonClosed

namespace FurtherProofs.MonopoleKnot

namespace SliceDatum

variable {D : SliceDatum} {x : MonopoleFloer.Field D.Slice}

/-- Non-degenerate monopoles: the extended Hessian has no kernel. -/
theorem injective_perturbed_zeroPart
    (hx : IsMonopole D.isLocalFrameOn D.field D.perturbation x)
    (hN : MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field D.perturbation
      (blowUp D.frame x)) : Function.Injective
      (perturbed (SeibergWitten.jetValue D.isLocalFrameOn SpinorPair)
        (diracL D.isLocalFrameOn sliceSymbol _ isFrameChange_one) (D.zeroPart x)) := by
  obtain ⟨L, hL⟩ := exists_isGradientOf_gradient (he := D.isLocalFrameOn) D.contMDiff_field
    D.field_ne_zero D.isTame
  exact (isZeroPart_zeroPart hx.smooth).injective_perturbed isCliffordSystem_sliceSymbol
    (isSymmetric_sliceOperator _ _ hx.smooth hL)
      ((hx.isNondegenerate_blowUp_iff D.contMDiff_field D.field_ne_zero D.isTame).1 hN).2

end SliceDatum

end FurtherProofs.MonopoleKnot

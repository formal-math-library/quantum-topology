/-
Spectral flows for constant perturbations.
-/
import Canon.Lemmas.MonopoleFloer.Levels.NearValues

/-!
# Constant perturbations

The extended Hessians are the same for all constant perturbations, and so are the degrees and the
flow between them.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.hasDegree_iff_of_const`: the degrees.
* `FurtherProofs.MonopoleKnot.SliceDatum.flow_eq_of_const`: the flow.
-/

open Manifold MonopoleFloer
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {c c' : MonopoleFloer.Field D.Slice} (hc : D.perturbation = fun _ => c)
  (hc' : IsTame D.isLocalFrameOn D.field fun _ => c') {x y : MonopoleFloer.Field D.Slice}
include hc

/-- The parts of order zero of the extended Hessians are the same for all constant perturbations. -/
theorem zeroPart_eq_of_const (hx : IsSmoothField x) :
    zeroPart { D with perturbation := fun _ => c', isTame := hc' } x = D.zeroPart x := by
  have h1 := norm_zeroPart_perturb_sub_le hc' hx le_rfl fun h _ => by
    rw [hc]
    simp [fieldNorm, derivNormSq, fieldDerivative]
  rw [mul_zero] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

/-- **The degrees** are the same for all constant perturbations. -/
theorem hasDegree_iff_of_const (hx : IsSmoothField x) {k : ℤ} :
    HasDegree { D with perturbation := fun _ => c', isTame := hc' } x k ↔ D.HasDegree x k :=
  iff_of_eq (congrArg (D.HasFlow · k) (zeroPart_eq_of_const hc hc' hx))

/-- **The flow** is the same for all constant perturbations. -/
theorem flow_eq_of_const (hx : IsSmoothField x) (hy : IsSmoothField y) :
    flow { D with perturbation := fun _ => c', isTame := hc' } x y = D.flow x y :=
  congrArg₂ (FarTopology.InstantonClosed.boundedFlow _ _) (zeroPart_eq_of_const hc hc' hx)
    (zeroPart_eq_of_const hc hc' hy)

end FurtherProofs.MonopoleKnot.SliceDatum

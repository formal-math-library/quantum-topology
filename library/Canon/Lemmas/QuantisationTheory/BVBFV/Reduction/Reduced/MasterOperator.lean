/-
The operator `ħ² Δ + Ω` of a reduced space of residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.LeafShift.MasterForms
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Reduced.State

/-!
# The operator of a reduced space

## Main results

* `QuantisationTheory.BVBFV.masterOperator_reducedCoordinates`
* `QuantisationTheory.BVBFV.masterOperator_reducedSpace`: the shift of the propagator does not change
  the operator.
-/

open scoped Manifold ContDiff Classical
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] {W W' : ResidualSpace P}
  {M : Bool → W'.Res → W.Res → ℝ} {K : W.Res → W.Res → ℝ}
  (hM : IsResidualReduction W W' M) (hK : IsReducedKernel W W' M K) {V : Interaction n P.M ι}

/-- The operator of the larger propagator sees only the coordinates of the reduced space. -/
theorem masterOperator_reducedCoordinates (F : List (W'.gaugeData.variables ι).Point → StateRing) :
    masterOperator V { (reducedSpace hM hK).gaugeData with eta := W.propagator }
        P.boundaryOrientation F =
      masterOperator V { W'.gaugeData with eta := W.propagator } P.boundaryOrientation F :=
  masterOperator_withForms_eq (G := W'.gaugeData) W.propagator (reducedSpace hM hK).gaugeData.chi
    (reducedSpace hM hK).gaugeData.chiDual P.boundaryOrientation F

/-- **The shift does not change `ħ² Δ + Ω`.** -/
theorem masterOperator_reducedSpace (F : List (W'.gaugeData.variables ι).Point → StateRing) :
    masterOperator V (reducedSpace hM hK).gaugeData P.boundaryOrientation F =
      masterOperator V { (reducedSpace hM hK).gaugeData with eta := W.propagator }
        P.boundaryOrientation F :=
  masterOperator_withEta_of_negligible (G := (reducedSpace hM hK).gaugeData) rfl
    W.smooth_propagator (reducedSpace hM hK).smooth_propagator
    (fun y => (add_sub_cancel_left W.propagator (kernelShift W K)).symm ▸
      isNegligibleAt_of_boundaryConditions (isSmoothForm_kernelShift W K) (kernelShift_aPart W K)
        (kernelShift_bPart W K) y)
    P.boundaryOrientation F

end QuantisationTheory.BVBFV

end

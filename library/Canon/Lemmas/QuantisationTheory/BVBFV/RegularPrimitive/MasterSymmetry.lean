/-
The operator `ħ² Δ + Ω` on functionals symmetric in the letters.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.Lifted
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualFormalPreservation

/-!
# The operator of the master equation and the symmetry of functionals

## Main results

* `QuantisationTheory.BVBFV.RegularPrimitive.isSymmetricFunctional_master`
-/

open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.RegularPrimitive

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {P : PolarisedManifold n}
  {V : Interaction n P.M ι} (W : ResidualSpace P) (hn : n ≠ 0) (hcme : V.SatisfiesCME)
  (hV : V.IsUnimodular) (hhidden : HiddenFacesVanish V W.gaugeData)

include hn hcme hV hhidden

/-- **`ħ² Δ + Ω` keeps the formal functionals symmetric in the letters.** -/
theorem isSymmetricFunctional_master {f : List (W.gaugeData.variables ι).Point → StateRing}
    (hf : IsSymmetricFunctional f) : IsSymmetricFunctional (G := W.gaugeData) (W.master V f) := by
  refine IsSymmetricFunctional.add (hf.residualLaplacian.smul (constantCoefficient 1 2)) ?_
  refine isSymmetricFunctional_of_relations fun m r hr => PowerSeries.ext fun j => ?_
  rw [map_zero]
  have hκ : ∀ g, IsSymmetricFunctional g → IsSymmetricFunctional fun S => listKernelValue
      (operatorKernel V W.gaugeData P.boundaryOrientation j S) g := fun g hg => by
    have e : (fun S => listKernelValue
        (operatorKernel V W.gaugeData P.boundaryOrientation j S) g) = fun S => listKernelValue
          (liftKernel W.gaugeData
            (operatorKernel V (boundaryFieldData W) P.boundaryOrientation j) S) g :=
      funext fun S => by
        by_cases h : ∃ x ∈ S, CompositeIndex.block? x.1 = none
        · rw [operatorKernel_eq_nil_of_mem V W.gaugeData _ j h, liftKernel_eq_nil_of_mem _ h]
        · obtain ⟨S', rfl⟩ :=
            exists_map_boundaryInclusion W.gaugeData S fun x hx hb => h ⟨x, hx, hb⟩
          rw [listKernelValue_operatorKernel_inclusion, listKernelValue_liftKernel]
    rw [e]
    exact isSymmetricFunctional_liftKernel
      (fun g hg => isSymmetricFunctional_operatorKernel W hn hcme hV hhidden j hg) hg
  refine (AgreeUpTo.list_sum r (fun e _ =>
    (agreeUpTo_boundaryOperator W.gaugeData P.isClopen_aPart V hn P.boundaryOrientation j f
      e.2).mul_left e.1) j le_rfl).trans ?_
  exact (congrArg (PowerSeries.coeff j) (hr.2 _
    (((isSymmetricFunctional_derivation_boundaryMap P.isClopen_aPart hf).smul
      (constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1)).add
        (isSymmetricFunctional_collapseField hκ hf)))).trans (map_zero _)

end QuantisationTheory.BVBFV.RegularPrimitive

end

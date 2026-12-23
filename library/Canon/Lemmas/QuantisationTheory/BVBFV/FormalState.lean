/-
The state of an interaction is a formal functional.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Quadratic
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleGaugeData
import Canon.Lemmas.FieldTheoryResults.BVBFV.StateFormal

/-!
# The state as a formal functional

The state is the exponential of the residual action times the Feynman series, and both factors are
formal functionals.

## Main results

* `QuantisationTheory.BVBFV.state_mem_formalFunctionals`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The state is a formal functional. -/
theorem state_mem_formalFunctionals (V' : Interaction n P.M ι) (W : ResidualSpace P) :
    W.state V' ∈ formalFunctionals (W.gaugeData.variables ι) StateRing :=
  mul_mem (exp_mem (residualAction_mem W))
    (feynmanState_mem_formalFunctionals W.deg_le (feynmanStateConverges W V'))

end QuantisationTheory.BVBFV

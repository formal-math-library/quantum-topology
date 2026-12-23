/-
States are functionals on which the boundary operator acts.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.States
import Canon.Lemmas.FieldTheoryResults.BVBFV.State
import Canon.FieldTheoryResults.BVBFV.ChangeOfData

/-!
# States as functionals of boundary fields

A state of a BF-like theory is a formal function of the residual and composite boundary fields that
is symmetric in the letters of composite fields, as boundary operators require.

## Main results

* `Supplements.BVBFV.mem_boundaryFunctionals_of_isState`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {W : ResidualSpace P} {ι : Type} [Fintype ι]
  [DecidableEq ι] {V : BFLikeTheory n P.M (1 : ι → ℤ)}

/-- **A state is symmetric in the letters of composite fields.** -/
theorem mem_boundaryFunctionals_of_isState {Ψ : List (W.fields ι).Point → StateRing}
    (h : W.IsState V Ψ) : Ψ ∈ boundaryFunctionals n P.N ι W.Res P.aPart W.deg StateRing := by
  obtain ⟨z, e, -, rfl⟩ := isState_iff.1 h
  have hw := isWordSymmetric_mul_exp W (isWordSymmetric_feynmanState V.toInteraction W.gaugeData
    W.deg_le P.orientation P.boundaryOrientation)
  exact Submodule.smul_mem _ _ ⟨mul_mem (exp_mem (residualAction_mem _))
    (feynmanState_mem_formalFunctionals W.deg_le (feynmanStateConverges W V.toInteraction)),
    fun pre post inA u v i j q α => hw pre post inA u v i j q α⟩

end Supplements.BVBFV

/-
The operator of the master equation does not see the representatives.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Variation.SameVariables
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.NegligibleShift

/-!
# The master operator and the representatives

The Laplacian sees only the residual coordinates and the boundary operator only the propagator.

## Main results

* `QuantisationTheory.BVBFV.masterOperator_withForms_eq`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3
-- the fields and points of insertions agree for two gauge data only by unfolding their matchers
set_option smartUnfolding false

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N}

/-- **The master operator does not see the representatives.** -/
theorem masterOperator_withForms_eq [Fintype ι] (η : P.PairForm n) (χ χ')
    (oN : Manifold.Orientation (𝓡 n) P.N) (F : List (G.variables ι).Point → StateRing) :
    masterOperator V (G.withForms η χ χ') oN F = masterOperator V { G with eta := η } oN F := by
  have h0 : ∀ (l pre : List (G.variables ι).Point),
      boundaryDeRhamAux (G.withForms η χ χ') F pre l =
        boundaryDeRhamAux { G with eta := η } F pre l := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons x l ih => exact fun pre => congrArg₂ (· + ·) rfl (ih _)
  refine congrArg₂ (· + ·) rfl (funext fun l => congrArg₂ (· + ·) (congrArg (_ * ·) (h0 l [])) ?_)
  unfold perturbativeBoundaryOperator
  refine congrArg PowerSeries.mk (funext fun K => Finset.sum_congr rfl fun k' _ => congrArg _ ?_)
  classical
  unfold collapseTerm
  refine Finset.sum_congr rfl fun inA _ => Finset.sum_congr rfl fun A _ =>
    Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun Pj _ => ?_
  exact congrArg (fun σ => _ * collapsedValue G oN inA _ _ σ F _) rfl

end QuantisationTheory.BVBFV

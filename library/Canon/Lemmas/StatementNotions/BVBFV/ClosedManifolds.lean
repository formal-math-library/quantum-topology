/-
States of closed manifolds.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.EmptyBoundary
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.MarkedOperator
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.StateChange
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.LeafShift.MasterForms
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Reduced.Space

/-!
# States of closed manifolds

On a closed manifold no constants come from the boundary, and no operator sees the propagator.  So
the exact functionals of a reduced space are those of the smaller space.

## Main results

* `StatementNotions.BVBFV.markedVacuum_eq_zero_of_isEmpty`: no constants come from the boundary.
* `StatementNotions.BVBFV.isExactState_of_reducedSpace`: exact functionals of reduced spaces.
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} [IsEmpty P.N] {ι : Type} [Fintype ι]
  {V : Interaction n P.M ι}

omit [Fintype ι] in
/-- On closed manifolds no constants come from the boundary. -/
theorem markedVacuum_eq_zero_of_isEmpty {G : GaugeData n P.M P.N} {q : ℕ} (lam : P.PairForm q)
    (k' : ℕ) : markedVacuum V G lam P.boundaryOrientation k' = 0 := by
  refine Finset.sum_eq_zero fun inA _ => Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero
    fun Q _ => Finset.sum_eq_zero fun h _ => ?_
  split_ifs
  · refine (congrArg (fun r : ℝ => HahnSeries.single (_ : ℤ) (_ * (r : ℂ)))
      (integral_eq_zero_of_isEmpty _ _)).trans ?_
    rw [Complex.ofReal_zero, mul_zero, map_zero]
  · rfl

variable {W U : ResidualSpace P} {M : Bool → W.Res → U.Res → ℝ} {K : U.Res → U.Res → ℝ}

/-- On closed manifolds the operator of a reduced space is that of the smaller one. -/
theorem masterOperator_reducedSpace_of_isEmpty (hM : IsResidualReduction U W M)
    (hK : IsReducedKernel U W M K) (F : List (W.gaugeData.variables ι).Point → StateRing) :
    masterOperator V (reducedSpace hM hK).gaugeData P.boundaryOrientation F =
      masterOperator V W.gaugeData P.boundaryOrientation F := by
  have e₁ := masterOperator_eta_eq_of_isEmpty (V := V) (W := W) (reducedSpace hM hK).propagator F
  have e₂ := masterOperator_withForms_eq (V := V) (G := W.gaugeData)
    (reducedSpace hM hK).propagator (reducedSpace hM hK).gaugeData.chi
    (reducedSpace hM hK).gaugeData.chiDual P.boundaryOrientation F
  exact e₂.trans e₁

/-- On closed manifolds exact functionals of a reduced space are exact for the smaller one. -/
theorem isExactState_of_reducedSpace {hM : IsResidualReduction U W M} {hK : IsReducedKernel U W M K}
    {y : List (W.gaugeData.variables ι).Point → LaurentSeries ℂ}
    (h : IsExactState V (reducedSpace hM hK) y) : IsExactState V W y := by
  obtain ⟨ξ, hξ, hd, he⟩ := h
  exact ⟨ξ, hξ, hd, (BoundaryGerm.isFormalImage_congr
    (masterOperator_reducedSpace_of_isEmpty hM hK) ξ y).1 he⟩

end StatementNotions.BVBFV

end

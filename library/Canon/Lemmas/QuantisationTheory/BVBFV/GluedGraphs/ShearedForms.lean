/-
Two families with a propagator are forms on the complex of their sheared space.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.ComplexForms
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.ShearedSpace

/-!
# The families as forms on the complex of their sheared space

Two families with the differential of a complex and a propagator for their kernel are forms on the
complex of their sheared space: the propagators differ by a smooth form with the conditions.

## Main results

* `QuantisationTheory.BVBFV.IsPropagatedComplex.isComplexForms`.
-/

open Set
open scoped Manifold ContDiff
open Manifold FieldTheoryResults.BV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {R : Type} [Fintype R] {deg : R → ℕ}
  {χ : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (deg r)}
  {ψ : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n + 1 - deg r)}
  {D : R → R → ℝ} {η : P.PairForm n}

/-- The change of the propagator is smooth with the conditions. -/
theorem IsPropagatedComplex.isRegular_propagatorShift (h : IsPropagatedComplex χ ψ D η) :
    IsRegular P univ h.propagatorShift := by
  obtain ⟨hγ, -, hA, hB⟩ := h.exists_propagatorShift.choose_spec
  refine ⟨hγ.isSmoothFormOn _, ⟨fun z hz y _ _ => ?_, fun z hz y _ _ => ?_⟩⟩
  · ext v
    rw [pullback_apply, mfderiv_prodMap (P.smooth_incl.mdifferentiableAt (by simp))
      mdifferentiableAt_id, mfderiv_id]
    exact hA z hz y (fun i => (v i).1) fun i => (v i).2
  · ext v
    rw [pullback_apply, mfderiv_prodMap mdifferentiableAt_id
      (P.smooth_incl.mdifferentiableAt (by simp)), mfderiv_id]
    exact hB z hz y (fun i => (v i).2) fun i => (v i).1

/-- **The families are forms on the complex of their sheared space.** -/
theorem IsPropagatedComplex.isComplexForms (h : IsPropagatedComplex χ ψ D η) :
    IsComplexForms h.shearedSpace η (fun r => (χ r).1) (fun r => (ψ r).1) where
  isRegular_sub := by
    rw [show η - h.shearedSpace.propagator = h.propagatorShift from sub_sub_cancel _ _]
    exact h.isRegular_propagatorShift
  chi_mem r := (χ r).2
  chiDual_mem r := (ψ r).2
  extDeriv_chi := h.extDeriv_fst
  extDeriv_chiDual := h.extDeriv_snd
  extDeriv_eta := h.extDeriv_propagator

end QuantisationTheory.BVBFV

end

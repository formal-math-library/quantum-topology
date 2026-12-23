/-
The coordinates of a reduced space as those of the smaller space.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.Proofs.Admissible
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Reduced.Proofs.Class

/-!
# Coordinates of reduced spaces

A reduced space has the residual coordinates, degrees and differential of the smaller space.  So
the operators of the master equation agree, and the torsion factor is that of the smaller space.

## Main results

* `QuantisationTheory.BVBFV.masterOperator_exactSpace_relabel`: the operator.
* `QuantisationTheory.BVBFV.isTorsionFactor_eq_of_reducedSpace`: the torsion factor.
-/

open scoped Manifold ContDiff Classical
open Manifold BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {W W' : ResidualSpace P}
  {M : Bool → W'.Res → W.Res → ℝ} {K : W.Res → W.Res → ℝ}
  {hM : IsResidualReduction W W' M} {hK : IsReducedKernel W W' M K}
  (D : SpaceChange (reducedSpace hM hK) W' (Equiv.refl _)) {ι : Type} [Fintype ι]

/-- The operator at the end of the exact segment, on the smaller space. -/
theorem masterOperator_exactSpace_relabel (V : Interaction (m + 1) P.M ι)
    (F : List (W'.gaugeData.variables ι).Point → StateRing) :
    masterOperator V (D.exactSpace 1).gaugeData P.boundaryOrientation F =
      masterOperator V { W'.gaugeData with eta := (D.exactSpace 1).propagator }
        P.boundaryOrientation F :=
  masterOperator_withForms_eq (G := W'.gaugeData) (D.exactSpace 1).propagator
    (D.exactSpace 1).gaugeData.chi (D.exactSpace 1).gaugeData.chiDual P.boundaryOrientation F

/-- **A reduced space has the torsion factor of the smaller space.** -/
theorem isTorsionFactor_eq_of_reducedSpace {V : Interaction (m + 1) P.M ι}
    (htorsion : ∀ (k : ℕ → ℕ) (h : ∀ p, Module.Basis (Fin (k p)) ℝ (P.cohomologyA p)),
      ∃ t, IsRelativeTorsion P h t)
    (h3 : ∀ t, 3 ≤ V.arity t) (hM : IsResidualReduction W W' M)
    (hK : IsReducedKernel W W' M K) {κ₁ κ₂ : LaurentSeries ℂ}
    (h₁ : (reducedSpace hM hK).IsTorsionFactor ι κ₁) (h₂ : W'.IsTorsionFactor ι κ₂) : κ₁ = κ₂ := by
  obtain ⟨φ, κ, κ₀, Ψ₀, f, -, hκ, hΨ, -, -⟩ := exists_isPushforwardState htorsion V h3 hM
  rw [← isTorsionFactor_unique (isTorsionFactor_mul_fibreConstant hM hκ hΨ) h₂]
  exact (isTorsionFactor_unique (isTorsionFactor_mul_fibreConstant
    (isResidualReduction_reducedSpace hM hK) hκ hΨ) h₁).symm

end QuantisationTheory.BVBFV

end

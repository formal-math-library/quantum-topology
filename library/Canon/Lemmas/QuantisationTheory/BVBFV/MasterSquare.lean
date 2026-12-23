/-
Without interaction the operator of the master equation squares to zero.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphStates
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.OperatorSquare
import Canon.Lemmas.FieldTheoryResults.BVBFV.FreeTheory
import Canon.Lemmas.FieldTheoryResults.BVBFV.ResidualAnticommute

/-!
# The operator `ħ² Δ + Ω` of abelian BF theory

For an interaction without monomials `Ω` is a multiple of the derivation by the differential of
the boundary fields.  It anticommutes with the BV Laplacian of the residual fields, and both
square to zero, so `ħ² Δ + Ω` squares to zero.

## Main results

* `QuantisationTheory.BVBFV.MasterSquare.master_eq`: the two parts of the operator.
* `QuantisationTheory.BVBFV.MasterSquare.master_master`: `(ħ² Δ + Ω)² = 0`.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.MasterSquare

variable {n : ℕ} {ι : Type} [Fintype ι] {P : PolarisedManifold n}
  (V : Interaction n P.M ι) [IsEmpty V.Monomial] (W : ResidualSpace P)

/-- The linear field of the differential of the boundary fields, beside the residual ones. -/
def differentialField :
    GradedMap (W.gaugeData.variables ι) (W.gaugeData.variables ι) (-1) :=
  boundaryMap (ι := ι) W.gaugeData P.isClopen_aPart

/-- **Without interaction `ħ² Δ + Ω` is `ħ²` times the Laplacian and `(-1)^d i ħ` times the
derivation by the differential.** -/
theorem master_eq (F : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → StateRing) :
    W.master V F = constantCoefficient 1 2 • residualLaplacian W.gaugeData F +
      constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 •
        derivation (differentialField W) F := by
  funext l
  have h1 : perturbativeBoundaryOperator V W.gaugeData P.boundaryOrientation F l = 0 :=
    FreeModel.perturbative_eq_zero (n := n) (M := P.M) (N := P.N) (ι := ι) V W.gaugeData
      P.boundaryOrientation F l
  have h2 := congrFun (boundaryDeRhamOperator_eq (ι := ι) W.gaugeData P.isClopen_aPart F) l
  show constantCoefficient 1 2 * residualLaplacian W.gaugeData F l +
    (boundaryDeRhamOperator W.gaugeData F l +
      perturbativeBoundaryOperator V W.gaugeData P.boundaryOrientation F l) = _
  rw [h1, add_zero, h2]
  rfl

/-- The Laplacian anticommutes with the derivation by the differential. -/
theorem residualLaplacian_differentialField
    (F : List (W.gaugeData.variables ι).Point → StateRing) :
    residualLaplacian W.gaugeData (derivation (differentialField W) F) +
      derivation (differentialField W) (residualLaplacian W.gaugeData F) = 0 := by
  funext l
  refine residualLaplacian_derivation _ (fun i r m => ⟨fun y hy => ?_, fun y hy => ?_⟩) l
  · exact absurd hy List.not_mem_nil
  · exact absurd hy List.not_mem_nil

/-- **`(ħ² Δ + Ω)² = 0`** on formal functions, for abelian BF theory on any space of residual
fields. -/
theorem master_master
    {F : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → StateRing}
    (hF : F ∈ formalFunctionals _ StateRing) : W.master V (W.master V F) = 0 := by
  have hΔ : residualLaplacian W.gaugeData (residualLaplacian W.gaugeData F) = 0 :=
    residualLaplacian_residualLaplacian (G := W.gaugeData) hF
  have hD : derivation (differentialField W) (derivation (differentialField W) F) = 0 :=
    derivation_boundaryMap_boundaryMap W.gaugeData P.isClopen_aPart hF
  have h := residualLaplacian_differentialField W F
  rw [master_eq, master_eq]
  simp only [residualLaplacian_add, residualLaplacian_smul, derivation_add, derivation_smul, hΔ,
    hD, smul_zero, zero_add, add_zero]
  rw [smul_smul, smul_smul, mul_comm, ← smul_add, h, smul_zero]

end QuantisationTheory.BVBFV.MasterSquare

end

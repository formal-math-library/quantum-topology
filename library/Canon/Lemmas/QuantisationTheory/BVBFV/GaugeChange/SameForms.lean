/-
The states of gauge data with equal forms.
-/
import Canon.FieldTheory.BVBFV.GaugeFixing
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Variation.SameVariables

/-!
# States of equal forms

On one set of variables the state depends only on the propagator and the representatives.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type}

/-- States of one set of variables with equal forms are equal. -/
theorem feynmanState_withForms_congr {G : GaugeData n P.M P.N} (V : Interaction n P.M ι)
    {η η' : P.PairForm n} {χ χ' : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x
      [⋀^Fin (G.deg r)]→L[ℝ] ℝ}
    {ψ ψ' : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - G.deg r)]→L[ℝ] ℝ}
    (h₁ : η = η') (h₂ : χ = χ') (h₃ : ψ = ψ') (l : List (G.variables ι).Point) :
    feynmanState V (G.withForms η χ ψ) P.orientation P.boundaryOrientation l =
      feynmanState V (G.withForms η' χ' ψ') P.orientation P.boundaryOrientation l := by
  subst h₁ h₂ h₃
  rfl

end QuantisationTheory.BVBFV

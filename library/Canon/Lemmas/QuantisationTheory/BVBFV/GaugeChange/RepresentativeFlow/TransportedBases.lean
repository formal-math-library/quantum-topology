/-
The rest of a change of gauge fixings.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.GaugeFixings
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.GaugeFixings

/-!
# The rest of a change of gauge fixings

For two gauge fixings the state of the second in the transported bases differs from that of the
first at the end of the exact part by a value of the operator of the master equation of the
second propagator.

## Main results

* `QuantisationTheory.BVBFV.exists_primitive_transportedBases`
-/

open scoped Manifold ContDiff
open Manifold FieldTheoryResults.BV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {gf : GaugeFixing P} (c : ResidualBases gf)
  (gf' : GaugeFixing P)

open Classical in
/-- **The rest of a change of gauge fixings is exact.** -/
theorem exists_primitive_transportedBases
    (D : SpaceChange (ResidualSpace.ofBases c)
      (ResidualSpace.ofBases (transportedBases c gf')) (Equiv.refl _))
    {ι : Type} [Fintype ι] [DecidableEq ι] {V : Interaction (m + 1) P.M ι}
    (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (hhidden : ∀ (μ : P.PairForm (m + 1)),
      Manifold.IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) μ → ∀ χ χd,
      HiddenFacesVanish V ((D.exactSpace 1).gaugeData.withForms
        ((D.exactSpace 1).propagator + μ) χ χd)) :
    ∃ ζ ∈ formalFunctionals (c.gaugeData.variables ι) StateRing,
      IsWordSymmetric c.gaugeData ζ ∧ HasDegree (-1) ζ ∧
        masterOperator V { c.gaugeData with eta := gf'.propagator } P.boundaryOrientation ζ =
          (show List (c.gaugeData.variables ι).Point → StateRing from
            feynmanState V (transportedBases c gf').gaugeData P.orientation P.boundaryOrientation) -
            feynmanState V { c.gaugeData with eta := (D.exactSpace 1).propagator } P.orientation
              P.boundaryOrientation := by
  obtain ⟨ζ, h₁, h₂, h₃, h₄⟩ := D.exists_primitive_of_differential_eq_zero
    (isSameComplex_transportedBases c gf') (fun _ _ => rfl) hcme hV
    (fun s => hhidden _ ((isSmoothForm_productSum _ _ _ _).const_smul s) _ _)
    (fun s => by
      rw [add_assoc]
      exact hhidden _ (isSmoothForm_of_mem_pairForms (Submodule.add_mem _ (productSum_mem _ _ _ _)
        (Submodule.smul_mem _ s (productSum_mem _ _ _ _)))) _ _)
  refine ⟨ζ, h₁, h₂, h₃, h₄.trans (congrArg (· - _) (funext fun l => ?_))⟩
  exact feynmanState_withForms_congr (G := (transportedBases c gf').gaugeData) V rfl
    (funext fun r => degreeCast_self _) (funext fun r => degreeCast_self _) l

end QuantisationTheory.BVBFV

end

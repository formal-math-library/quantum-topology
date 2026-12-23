/-
The rest of a change between spaces with zero differential.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.Space
import Canon.Lemmas.QuantisationTheory.BVBFV.MasterEquationFree

/-!
# Changes between spaces with zero differential

On spaces with zero differential, such as those of gauge fixings, the rest of a change moves the
state by a value of the operator of the master equation of the second propagator: the propagators
of the space of the exact part and of the second space differ by a negligible form.

## Main results

* `QuantisationTheory.BVBFV.SpaceChange.masterOperator_exactSpace_one`
* `QuantisationTheory.BVBFV.SpaceChange.exists_primitive_of_differential_eq_zero`
-/

open Set
open scoped Manifold ContDiff
open Manifold FieldTheoryResults.BV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {W W' : ResidualSpace P} {e : W.Res ≃ W'.Res}
  (D : SpaceChange W W' e) {ι : Type} [Fintype ι] {V : Interaction (m + 1) P.M ι}

/-- **The operator at the end of the exact part is that of the second propagator.** -/
theorem SpaceChange.masterOperator_exactSpace_one
    (F : List (W.gaugeData.variables ι).Point → StateRing) :
    masterOperator V { W.gaugeData with eta := W'.propagator } P.boundaryOrientation F =
      masterOperator V (D.exactSpace 1).gaugeData P.boundaryOrientation F := by
  have hmem : firstSum W D.a W.chiDual + secondSum W (fun r => W.chi r + changeFormA D.a r) D.b ∈
      pairForms P (m + 1) := Submodule.add_mem _ (productSum_mem _ _ _ _) (productSum_mem _ _ _ _)
  refine masterOperator_withEta_of_negligible (G := (D.exactSpace 1).gaugeData) rfl
    (D.exactSpace 1).smooth_propagator W'.smooth_propagator (fun y => ?_) P.boundaryOrientation F
  have hs := (isRegular_of_mem_pairForms hmem).mem_pairForms
  have hb := fun z => Manifold.mfderiv_apply_zero_eq_zero
    (P.smooth_incl.mdifferentiableAt (x := z) (by simp)) BoundarylessManifold.isInteriorPoint
    (isBoundaryPoint_incl P z)
  obtain ⟨γ, h₁, h₂, h₃⟩ := isNegligibleAt_of_boundaryConditions
    (isSmoothForm_of_mem_pairForms hmem)
    (fun z hz x u w => (hs (P.incl z, x) (mem_univ _)).2.1 ⟨z, hz, rfl⟩ _ fun i => hb z (u i))
    (fun z hz x u w => (hs (x, P.incl z) (mem_univ _)).2.2 ⟨z, hz, rfl⟩ _ fun i => hb z (u i)) y
  exact ⟨γ, h₁, h₂, h₃.mono fun z hz hne => (D.propagator_sub_exactSpace hne).trans (hz hne)⟩

variable [DecidableEq ι]

open Classical in
/-- **With zero differential the rest of a change is exact** for the operator of the second
propagator. -/
theorem SpaceChange.exists_primitive_of_differential_eq_zero (h : IsSameComplex W W' e)
    (h0 : ∀ r s, W.differential r s = 0) (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (hhiddenA : ∀ s : ℝ, HiddenFacesVanish V ((D.exactSpace 1).gaugeData.withForms
      ((D.exactSpace 1).propagator + s • firstSum (D.exactSpace 1) D.a (D.exactSpace 1).chiDual)
      (fun r => ((D.exactSpace 1).chi r + s • changeFormA (W := D.exactSpace 1) D.a r).1)
      (fun r => ((D.exactSpace 1).chiDual r).1)))
    (hhiddenB : ∀ s : ℝ, HiddenFacesVanish V ((D.exactSpace 1).gaugeData.withForms
      ((D.exactSpace 1).propagator + firstSum (D.exactSpace 1) D.a (D.exactSpace 1).chiDual +
        s • secondSum (D.exactSpace 1)
          (fun r => (D.exactSpace 1).chi r + changeFormA (W := D.exactSpace 1) D.a r) D.b)
      (fun r => ((D.exactSpace 1).chi r + changeFormA (W := D.exactSpace 1) D.a r).1)
      (fun r => ((D.exactSpace 1).chiDual r + s • changeFormB (W := D.exactSpace 1) D.b r).1))) :
    ∃ ζ ∈ formalFunctionals (W.gaugeData.variables ι) StateRing,
      IsWordSymmetric W.gaugeData ζ ∧ HasDegree (-1) ζ ∧
        masterOperator V { W.gaugeData with eta := W'.propagator } P.boundaryOrientation ζ =
          feynmanState V (W.gaugeData.withForms W'.propagator
              (fun r => degreeCast (W.deg r) (W'.chi (e r)).1)
              (fun r => degreeCast (m + 1 + 1 - W.deg r) (W'.chiDual (e r)).1))
              P.orientation P.boundaryOrientation -
            feynmanState V (W.gaugeData.withForms (D.exactSpace 1).propagator W.gaugeData.chi
              W.gaugeData.chiDual) P.orientation P.boundaryOrientation := by
  obtain ⟨ζ, w, h₁, h₂, h₃, -, h₅⟩ := D.exists_primitive_exactSpace h hcme hV hhiddenA hhiddenB
  refine ⟨ζ, h₁, h₂, h₃, funext fun l => ?_⟩
  rw [D.masterOperator_exactSpace_one]
  have hD : derivation (residualDifferential (D.exactSpace 1) ι) ζ l = 0 :=
    congrFun (MasterEquationFree.derivation_eq_zero_of_apply _
      (apply_residualDifferential_eq_zero (D.exactSpace 1) h0) h₁) l
  exact (by rw [hD, mul_zero, add_zero] :
    masterOperator V (D.exactSpace 1).gaugeData P.boundaryOrientation ζ l =
      masterOperator V (D.exactSpace 1).gaugeData P.boundaryOrientation ζ l +
        constantCoefficient ((-1) ^ (m + 1 + 1) * Complex.I) 1 *
          derivation (residualDifferential (D.exactSpace 1) ι) ζ l).trans (h₅ l)

end QuantisationTheory.BVBFV

end

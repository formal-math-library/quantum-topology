/-
The states of two spaces on one complex differ by an exact term beyond the exact part.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.OffDiagonal
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.Primitives
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.ExactSpace

/-!
# From the space of the exact part to the second space

A change of a space into another on the same complex is the change of the propagator by an exact
form followed by a change of the representatives.  The second step changes the state by a value
of the operator of the master equation with the derivation by the differential: it needs no
conjugation.

## Main results

* `QuantisationTheory.BVBFV.SpaceChange.exists_primitive_exactSpace`
-/

open Set
open scoped Manifold ContDiff
open Manifold Manifold.LocalCohomology FieldTheoryResults.BV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {W W' : ResidualSpace P} {e : W.Res ≃ W'.Res}
  (D : SpaceChange W W' e) {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Interaction (m + 1) P.M ι}

open Classical in
/-- **The rest of a change is exact**: the state at the forms of the second space, in the
coordinates of the first, differs from that of the space of the exact part by a value of the
operator of the master equation with the derivation by the differential. -/
theorem SpaceChange.exists_primitive_exactSpace (h : IsSameComplex W W' e)
    (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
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
    ∃ (ζ : List ((D.exactSpace 1).gaugeData.variables ι).Point → StateRing)
      (w : List ((D.exactSpace 1).gaugeData.variables ι).Point → ℕ → Finset ℤ),
      ζ ∈ formalFunctionals ((D.exactSpace 1).gaugeData.variables ι) StateRing ∧
        IsWordSymmetric (D.exactSpace 1).gaugeData ζ ∧ HasDegree (-1) ζ ∧ HasWindow w ζ ∧
        ∀ l, masterOperator V (D.exactSpace 1).gaugeData P.boundaryOrientation ζ l +
            constantCoefficient ((-1) ^ (m + 1 + 1) * Complex.I) 1 *
              derivation (residualDifferential (D.exactSpace 1) ι) ζ l =
          feynmanState V ((D.exactSpace 1).gaugeData.withForms W'.propagator
              (fun r => degreeCast (W.deg r) (W'.chi (e r)).1)
              (fun r => degreeCast (m + 1 + 1 - W.deg r) (W'.chiDual (e r)).1))
              P.orientation P.boundaryOrientation l -
            feynmanState V (D.exactSpace 1).gaugeData P.orientation P.boundaryOrientation l := by
  obtain ⟨ζ, w, h₁, h₂, h₃, h₄, h₅⟩ := exists_primitive_changeForms (D.exactSpace 1) D.a D.b
    (Nat.succ_ne_zero m) hcme hV (extDeriv_changeFormB h D.chiDual_eq) hhiddenA hhiddenB
  refine ⟨ζ, w, h₁, h₂, h₃, h₄, fun l => (h₅ l).trans (congrArg (· - _) ?_)⟩
  have hz : ∀ z : P.M × P.M, z.1 ≠ z.2 →
      ((D.exactSpace 1).propagator + firstSum (D.exactSpace 1) D.a (D.exactSpace 1).chiDual +
        secondSum (D.exactSpace 1)
          (fun r => (D.exactSpace 1).chi r + changeFormA (W := D.exactSpace 1) D.a r) D.b) z =
        W'.propagator z := fun z hne =>
    (add_assoc _ _ _).trans (eq_add_of_sub_eq' (D.propagator_sub_exactSpace hne)).symm
  have hA : (fun r => ((D.exactSpace 1).chi r + changeFormA (W := D.exactSpace 1) D.a r).1) =
      fun r => degreeCast (W.deg r) (W'.chi (e r)).1 := funext fun r => (D.chi_eq r).symm
  have hB : (fun r => ((D.exactSpace 1).chiDual r + changeFormB (W := D.exactSpace 1) D.b r).1) =
      fun r => degreeCast (m + 1 + 1 - W.deg r) (W'.chiDual (e r)).1 :=
    funext fun r => (D.chiDual_eq r).symm
  exact (feynmanState_withForms_congr (G := (D.exactSpace 1).gaugeData) V rfl hA hB l).trans
    (feynmanState_withForms_offDiagonal (G := (D.exactSpace 1).gaugeData) rfl _ _ _ _ hz l)

end QuantisationTheory.BVBFV

end

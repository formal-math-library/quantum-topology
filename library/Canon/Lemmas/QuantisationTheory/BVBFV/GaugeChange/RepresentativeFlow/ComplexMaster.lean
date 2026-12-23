/-
The master equation for forms on the complex of a space of residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.ComplexForms
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.WickSeries

/-!
# The master equation for forms on a complex

The proof of the master equation does not use that the representatives are dual.  So the state of
any forms on the complex of a space of residual fields is killed by the operator of the Feynman
series of that space.

## Main results

* `QuantisationTheory.BVBFV.IsComplexForms.feynmanMaster_feynmanState_eq_zero`
-/

open Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {W : ResidualSpace P} {η : P.PairForm n}
  {χ : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W.deg r)]→L[ℝ] ℝ}
  {χd : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W.deg r)]→L[ℝ] ℝ}

namespace IsComplexForms

variable (h : IsComplexForms W η χ χd)

include h

/-- The forms have what Stokes' theorem uses. -/
theorem isStokesGaugeData : IsStokesGaugeData P (W.gaugeData.withForms η χ χd) where
  incl_eq := rfl
  isClopen_aPart := P.isClopen_aPart
  smooth_eta := h.smooth_eta
  smooth_chi r := (h.chi_mem r).1
  smooth_chiDual r := (h.chiDual_mem r).1
  deg_le := W.deg_le
  extDeriv_eta := h.extDeriv_eta

/-- They vanish on their parts of the boundary. -/
theorem isBoundaryAdapted : IsBoundaryAdapted P (W.gaugeData.withForms η χ χd) where
  eta_fst z hz x hx u w := by
    have hsub : (η - W.propagator) (P.incl z, x)
        (fun i => (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i), w i)) = 0 :=
      (vanishesOnParts_iff.1 h.isRegular_sub.vanishes).1 z hz x hx (mem_univ _) _ fun i =>
        Manifold.mfderiv_apply_zero_eq_zero (P.smooth_incl.mdifferentiableAt (by simp))
          BoundarylessManifold.isInteriorPoint (isBoundaryPoint_incl P z) (u i)
    exact (sub_eq_zero.1 hsub).trans (W.propagator_aPart z hz x hx u w)
  eta_snd z hz x hx u w := by
    have hsub : (η - W.propagator) (x, P.incl z)
        (fun i => (w i, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i))) = 0 :=
      (vanishesOnParts_iff.1 h.isRegular_sub.vanishes).2 z hz x hx (mem_univ _) _ fun i =>
        Manifold.mfderiv_apply_zero_eq_zero (P.smooth_incl.mdifferentiableAt (by simp))
          BoundarylessManifold.isInteriorPoint (isBoundaryPoint_incl P z) (u i)
    exact (sub_eq_zero.1 hsub).trans (W.propagator_bPart z hz x hx u w)
  chi_eq_zero r z hz v := DFunLike.congr_fun ((h.chi_mem r).2 z hz) v
  chiDual_eq_zero r z hz v := DFunLike.congr_fun ((h.chiDual_mem r).2 z hz) v

/-- The images of a coordinate share out the differential of its form. -/
theorem carriesDifferentialSum {ι : Type} (l : List (W.gaugeData.variables ι).Point)
    (a : Fin l.length) :
    CarriesDifferentialSum (G := W.gaugeData.withForms η χ χd) a
      ((residualDifferential W ι).apply (l.get a)) := by
  obtain ⟨x₀, hl⟩ : ∃ x₀, l.get a = x₀ := ⟨_, rfl⟩
  rcases x₀ with ⟨⟨b, j, s⟩ | c, v⟩
  swap
  · refine ⟨fun _ => by rw [hl]; rfl, fun hb => ?_⟩
    rw [hl] at hb
    exact absurd hb (Option.some_ne_none _)
  have hb : CompositeIndex.block? (l.get a).1 = none := by rw [hl]; rfl
  refine ⟨fun h' => absurd hb h', fun _ => ⟨fun z hz => ?_, fun x w => ?_⟩⟩
  · rw [hl] at hz
    obtain ⟨⟨r, hr⟩, hf, hD⟩ := shifted_of_mem_residualDifferential W hz
    refine ⟨⟨b, j, s, r, by rw [hl], hr⟩, ?_, by rw [hl]; exact hD⟩
    rw [hl, hr]
    rw [hr] at hf
    cases b <;> exact hf
  · rw [← wedgeValue_singleton_apply _ w]
    revert w
    suffices key : ∀ (q : ℕ) (u : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
        (((residualDifferential W ι).apply (l.get a)).map fun z =>
          wedgeValue [residualForm (G := W.gaugeData.withForms η χ χd) (l := [z]) 0 x] u).sum =
        ((((W.gaugeData.variables ι).degree (l.get a).1).negOnePow : ℤ) : ℝ) *
          wedgeValue [(⟨variableFormDegree (W.gaugeData.withForms η χ χd) (l.get a).1 + 1,
            (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin
                (variableFormDegree (W.gaugeData.withForms η χ χd) (l.get a).1 + 1)]→L[ℝ] ℝ from
              Manifold.extDeriv (𝓡∂ (n + 1))
                (residualFieldForm (G := W.gaugeData.withForms η χ χd) a) x)⟩ :
            HomForm (EuclideanSpace ℝ (Fin (n + 1))))] u from fun w => key _ w
    intro q u
    cases b
    · rw [sigma_extDeriv_residualFieldForm (G := W.gaugeData.withForms η χ χd) hb
        (q := n + 1 - W.deg s) (by rw [hl]; rfl)
        (fun y => (show ℝ from v) • χd s y)
        (fun y => by unfold residualForm; rw [hl]; rfl) x, hl]
      exact h.sum_wedgeValue_residualDifferential false j s v x u
    · rw [sigma_extDeriv_residualFieldForm (G := W.gaugeData.withForms η χ χd) hb
        (q := W.deg s) (by rw [hl]; rfl)
        (fun y => (show ℝ from v) • χ s y)
        (fun y => by unfold residualForm; rw [hl]; rfl) x, hl]
      exact h.sum_wedgeValue_residualDifferential true j s v x u

/-- The master operator is that of the space. -/
theorem masterOperator_withForms {ι : Type} [Fintype ι] (V : Interaction n P.M ι)
    (F : List (W.gaugeData.variables ι).Point → StateRing) :
    masterOperator V (W.gaugeData.withForms η χ χd) P.boundaryOrientation F =
      masterOperator V W.gaugeData P.boundaryOrientation F := by
  refine (masterOperator_withForms_eq (G := W.gaugeData) η χ χd P.boundaryOrientation F).trans ?_
  refine masterOperator_withEta_of_negligible (G := W.gaugeData) (η := W.propagator) (η' := η) rfl
    W.smooth_propagator h.smooth_eta (fun y => ?_) P.boundaryOrientation F
  have hs := h.isRegular_sub.mem_pairForms
  have hb := fun z => Manifold.mfderiv_apply_zero_eq_zero
    (P.smooth_incl.mdifferentiableAt (x := z) (by simp)) BoundarylessManifold.isInteriorPoint
    (isBoundaryPoint_incl P z)
  exact isNegligibleAt_of_boundaryConditions h.isRegular_sub.smooth.isSmoothForm
    (fun z hz x u w => (hs (P.incl z, x) (mem_univ _)).2.1 ⟨z, hz, rfl⟩ _ fun i => hb z (u i))
    (fun z hz x u w => (hs (x, P.incl z) (mem_univ _)).2.2 ⟨z, hz, rfl⟩ _ fun i => hb z (u i)) y

/-- **The state of forms on the complex is killed by the operator of the Feynman series.** -/
theorem feynmanMaster_feynmanState_eq_zero {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : Interaction n P.M ι} (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (hhidden : HiddenFacesVanish V (W.gaugeData.withForms η χ χd)) :
    feynmanMaster V W (feynmanState V (W.gaugeData.withForms η χ χd) P.orientation
      P.boundaryOrientation) = 0 := by
  set F : List (W.gaugeData.variables ι).Point → StateRing :=
    feynmanState V (W.gaugeData.withForms η χ χd) P.orientation P.boundaryOrientation
  have hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing :=
    feynmanState_mem_formalFunctionals (G := W.gaugeData.withForms η χ χd) W.deg_le
      (h.isStokesGaugeData.feynmanStateConverges V)
  funext l
  refine PowerSeries.ext fun K => ?_
  rw [feynmanMaster, ← residualLaplacian_eq_secondOrder hF]
  have hk := coeff_masterOperator_add_derivation_eq_zero h.isStokesGaugeData h.isBoundaryAdapted
    hcme hV hhidden (residualDifferential W ι) h.carriesDifferentialSum K l
  rw [show masterOperator V (W.gaugeData.withForms η χ χd) P.boundaryOrientation F =
    masterOperator V W.gaugeData P.boundaryOrientation F from h.masterOperator_withForms V F] at hk
  exact hk.trans (map_zero _).symm

end IsComplexForms

end QuantisationTheory.BVBFV

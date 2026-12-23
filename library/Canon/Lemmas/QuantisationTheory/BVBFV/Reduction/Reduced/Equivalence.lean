/-
Pushforwards change into the state of the reduced space.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.StateChange
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.LeafShift.MasterForms
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Composition
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Lagrangian.Value
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Reduced.MasterOperator
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Reduced.State

/-!
# Pushforwards and the reduced space

The state of the reduced space and every fibre integral of the state along the reduction are the
exponentials of two homotopy contractions, so they differ by an exact term.  The shift of the
propagator meets both boundary conditions, so it changes neither `Ω` nor `ħ² Δ + Ω`: every
pushforward changes into the state of the reduced space, by an exact term.

## Main results

* `QuantisationTheory.BVBFV.isStateChange_reducedSpace`: **pushforwards change into its state.**
-/

open scoped Manifold ContDiff Classical
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] {W W' : ResidualSpace P}
  {M : Bool → W'.Res → W.Res → ℝ} {K : W.Res → W.Res → ℝ}
  (hM : IsResidualReduction W W' M) (hK : IsReducedKernel W W' M K) {V : Interaction n P.M ι}

/-- Propagators with one `ħ² Δ + Ω` have one `Ω`. -/
theorem boundaryOperator_eq_of_masterOperator_eq {G : GaugeData n P.M P.N}
    {η η' : P.PairForm n} {oN : Manifold.Orientation (𝓡 n) P.N}
    {F : List (G.variables ι).Point → StateRing}
    (h : masterOperator V { G with eta := η' } oN F = masterOperator V { G with eta := η } oN F) :
    boundaryOperator V { G with eta := η' } oN F = boundaryOperator V { G with eta := η } oN F :=
  funext fun l => add_left_cancel (congrFun h l)

/-- **Every pushforward of the state along a reduction changes into the state of the reduced
space** of each kernel of it, by an exact term. -/
theorem isStateChange_reducedSpace [hd : DecidableEq ι] (hn : n ≠ 0) (h3 : ∀ t, 3 ≤ V.arity t)
    (hwords : HasBoundedWords V { W'.gaugeData with eta := W.propagator })
    (hcme : V.SatisfiesCME) (hV : V.IsUnimodular) (hhidden : HiddenFacesVanish V W.gaugeData)
    (hW : ∀ f, IsValueAtOne (W.state V) f →
      f ∈ stateSpace ι P.aPart W.Res W.deg P.boundaryOrientation)
    {Ω : Module.End (LaurentSeries ℂ)
      (boundedOrderStates ι W'.Res P.aPart W'.deg P.boundaryOrientation)}
    (hΩ : IsBoundaryEndomorphism V (reducedSpace hM hK) (reducedSpace hM hK).propagator Ω)
    {φ ψ : List (W'.gaugeData.variables ι).Point → LaurentSeries ℂ}
    (hφ : IsPushforwardState V W W' M φ) (hψ : IsNormalisedState V (reducedSpace hM hK) ψ)
    (hψm : ψ ∈ boundedOrderStates ι W'.Res P.aPart W'.deg P.boundaryOrientation)
    (hψc : IsFormalImage (masterOperator V (reducedSpace hM hK).gaugeData P.boundaryOrientation)
      ψ 0) :
    IsExactState V (reducedSpace hM hK) (ψ - φ) ∧
      IsStateChange V (reducedSpace hM hK) W.propagator (reducedSpace hM hK).propagator φ ψ := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have hmem := mem_boundedOrderStates_pushforwardState h3 hW hφ
  obtain ⟨κ, κ₀, Ψ₀, f₀, -, hκ, hΨ, hf₀, rfl⟩ := hφ
  obtain ⟨κ₁, f₁, hκ₁, hf₁, rfl⟩ := hψ
  obtain ⟨c₀, hc₀, he₀⟩ := exists_homotopyTensor_eventually hM hΨ
  obtain rfl : κ * κ₀ = κ₁ := isTorsionFactor_unique
    (isTorsionFactor_mul_fibreConstant (isResidualReduction_reducedSpace hM hK) hκ hΨ) hκ₁
  obtain ⟨ξ, hξ, hdeg, himage⟩ := exists_exact_sub_valueAtOne hn h3 hwords hcme hV hhidden hW hM
    hc₀ (hK.isHomotopyTensor hM) he₀ (eventually_coeff_state_reducedSpace hM hK hV) hf₀ hf₁
  have hclosed := isFormalImage_masterOperator_smul_zero P.boundaryOrientation hn P.isClopen_aPart
    h3 hwords (mem_of_isFibreIntegral hΨ)
    (hasWeightBound_of_isFibreIntegral (hasWeightBound_state V h3 W) hΨ) hf₀
    (masterOperator_eq_zero_of_isFibreIntegral V hn hcme hV hhidden hM hΨ) (κ * κ₀)
  have hexact := isFormalImage_masterOperator_series_smul W' W.propagator hn h3
    hwords hξ himage (κ * κ₀)
  rw [smul_sub] at hexact
  -- the operators of the three propagators agree
  have hmaster : ∀ F, masterOperator V (reducedSpace hM hK).gaugeData P.boundaryOrientation F =
      masterOperator V { W'.gaugeData with eta := W.propagator } P.boundaryOrientation F := fun F =>
    (masterOperator_reducedSpace hM hK F).trans (masterOperator_reducedCoordinates hM hK F)
  replace hexact := (BoundaryGerm.isFormalImage_congr hmaster _ _).2 hexact
  replace hξ := Submodule.smul_mem _ (κ * κ₀) hξ
  replace hdeg : HasDegree (-1) ((κ * κ₀) • ξ) := fun l hl => by
    rw [Pi.smul_apply, hdeg l hl, smul_zero]
  exact ⟨⟨_, hξ, hdeg, hexact⟩, (isStateChange_congr V (reducedSpace hM hK)
    (η := (reducedSpace hM hK).propagator) (η₁ := W.propagator)
    (η' := (reducedSpace hM hK).propagator) (η₂ := (reducedSpace hM hK).propagator)
    (fun F => boundaryOperator_eq_of_masterOperator_eq (G := (reducedSpace hM hK).gaugeData)
      (masterOperator_reducedSpace hM hK F)) fun _ => rfl).1 (isStateChange_of_exact hn h3 hΩ hmem
      ((BoundaryGerm.isFormalImage_congr hmaster _ 0).2 hclosed) hψm hψc hξ hdeg hexact)⟩

end QuantisationTheory.BVBFV

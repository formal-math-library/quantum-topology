/-
Existence of glued states from contractibility along the seam and the cancelled contraction.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.CancelledBounds
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.Pushforward
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Closed
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.FactorDifference

/-!
# Existence of glued states

Every space of residual fields reduces to cohomological ones and its Feynman series has a fibre
integral there.  If these two series can be contracted along the seam and their contraction, with
the pairs of the seam cancelled, vanishes at order zero on two residual coordinates and at every
order on long lists of them, the pairing along the seam has a fibre integral and a value at one:
the glued state exists.

## Main results

* `QuantisationTheory.BVBFV.GluedState.exists_isGluedNormalisedState_of_contraction`: from given
  fibre integrals.
* `QuantisationTheory.BVBFV.GluedState.exists_isGluedNormalisedState`: the glued state exists.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedState

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) {ι : Type}

variable [Fintype ι]

variable [hd : DecidableEq ι]

/-- **The glued state of given fibre integrals exists**, if their contraction along the seam has
bounded cancelled values. -/
theorem exists_isGluedNormalisedState_of_contraction
    {V : ∀ P : PolarisedManifold n, Interaction n P.M ι}
    {W₁ : ResidualSpace P₁} {W₂ : ResidualSpace P₂}
    {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁)
    (c₂ : ResidualBases gf₂) {gf : GaugeFixing P} (c : ResidualBases gf)
    (hV₁ : ∀ t, 3 ≤ (V P₁).arity t) (hV₂ : ∀ t, 3 ≤ (V P₂).arity t)
    {κ₁ κ₂ ε₁ ε₂ : LaurentSeries ℂ} (hκ₁ : W₁.IsTorsionFactor ι κ₁)
    (hκ₂ : W₂.IsTorsionFactor ι κ₂)
    {M₁ : Bool → c₁.gaugeData.Res → W₁.Res → ℝ} {M₂ : Bool → c₂.gaugeData.Res → W₂.Res → ℝ}
    (hM₁ : IsResidualReduction W₁ (ResidualSpace.ofBases c₁) M₁)
    (hM₂ : IsResidualReduction W₂ (ResidualSpace.ofBases c₂) M₂)
    {Ψ₁ : List (c₁.gaugeData.variables ι).Point → StateRing}
    {Ψ₂ : List (c₂.gaugeData.variables ι).Point → StateRing}
    (hΨ₁ : ∃ L, IsFibreIntegral n P₁.aPart W₁.deg c₁.gaugeData.deg (componentMatrix ι M₁) L
      (W₁.state (V P₁)) Ψ₁ ε₁)
    (hΨ₂ : ∃ L, IsFibreIntegral n P₂.aPart W₂.deg c₂.gaugeData.deg (componentMatrix ι M₂) L
      (W₂.state (V P₂)) Ψ₂ ε₂)
    (hc : SeamContractible G Ψ₁ Ψ₂)
    {w : List (c₁.gaugeData.variables ι).Point → List (c₂.gaugeData.variables ι).Point → StateRing}
    (hw : IsBiformal w) (hwc : ∀ a b, IsCompositeSeamContraction G Ψ₁ Ψ₂ a b (w a b))
    (htwo : ∀ y y', PowerSeries.coeff 0 (strippedAll (seamCross G c₁ c₂)
      ([residualEntry G c₁ c₂ y, residualEntry G c₁ c₂ y'].map (residualSide G c₁ c₂))
        w [] []) = 0)
    (hlong : ∀ a b (K : ℕ), ∃ N : ℕ,
      ∀ res : List ((Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) × ℝ), N < res.length →
        PowerSeries.coeff K (strippedAll (seamCross G c₁ c₂)
          ((res.map (residualEntry G c₁ c₂)).map (residualSide G c₁ c₂)) w a b) = 0) :
    ∃ φ, IsGluedNormalisedState V G W₁ W₂ c φ := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain ⟨F, hF⟩ := exists_isCompositeSeamPairing_of_contraction G w hw hwc
  obtain ⟨b₁, b₂, b, Φ, hb₁, hb₂, hb, hΦ, Ψ₀, κ₀, hΨ₀⟩ :=
    exists_isFibreIntegral_of_stripped G c₁ c₂ c hw hwc htwo hlong hF
  obtain ⟨f, hf⟩ := exists_isValueAtOne (hasWeightBound_of_isFibreIntegral
    (hasWeightBound_of_isCompositeSeamPairing G hc
      (hasWeightBound_of_isFibreIntegral (hasWeightBound_state (V P₁) hV₁ W₁) hΨ₁)
      (hasWeightBound_of_isFibreIntegral (hasWeightBound_state (V P₂) hV₂ W₂) hΨ₂) hF) hΨ₀)
  exact ⟨_, gf₁, gf₂, c₁, c₂, M₁, M₂, hM₁, hM₂, b₁, b₂, b, Φ, hb₁, hb₂, hb, hΦ, κ₁, κ₂, ε₁, ε₂,
    κ₀, Ψ₁, Ψ₂, F, Ψ₀, f, hκ₁, hκ₂, hΨ₁, hΨ₂, hF, hΨ₀, hf, rfl⟩

/-- **The glued state exists**, if the torsions exist in all bases, the interactions are at least
cubic and the pushforwards of both states to cohomological residual fields can be contracted along
the seam with bounded cancelled contraction. -/
theorem exists_isGluedNormalisedState
    (htorsion₁ : ∀ (k : ℕ → ℕ) (h : ∀ p, Basis (Fin (k p)) ℝ (P₁.cohomologyA p)),
      ∃ t, IsRelativeTorsion P₁ h t)
    (htorsion₂ : ∀ (k : ℕ → ℕ) (h : ∀ p, Basis (Fin (k p)) ℝ (P₂.cohomologyA p)),
      ∃ t, IsRelativeTorsion P₂ h t)
    (V : ∀ P : PolarisedManifold n, Interaction n P.M ι)
    (hV₁ : ∀ t, 3 ≤ (V P₁).arity t) (hV₂ : ∀ t, 3 ≤ (V P₂).arity t)
    (W₁ : ResidualSpace P₁) (W₂ : ResidualSpace P₂)
    {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁)
    (c₂ : ResidualBases gf₂)
    {gf : GaugeFixing P} (c : ResidualBases gf)
    (hcon : ∀ M₁ M₂ (Ψ₁ : List (c₁.gaugeData.variables ι).Point → StateRing)
        (Ψ₂ : List (c₂.gaugeData.variables ι).Point → StateRing) ε₁ ε₂,
      IsResidualReduction W₁ (ResidualSpace.ofBases c₁) M₁ →
      IsResidualReduction W₂ (ResidualSpace.ofBases c₂) M₂ →
      (∃ L, IsFibreIntegral n P₁.aPart W₁.deg c₁.gaugeData.deg (componentMatrix ι M₁) L
        (W₁.state (V P₁)) Ψ₁ ε₁) →
      (∃ L, IsFibreIntegral n P₂.aPart W₂.deg c₂.gaugeData.deg (componentMatrix ι M₂) L
        (W₂.state (V P₂)) Ψ₂ ε₂) →
      SeamContractible G Ψ₁ Ψ₂ ∧ ∀ w, IsBiformal w →
        (∀ a b, IsCompositeSeamContraction G Ψ₁ Ψ₂ a b (w a b)) →
          HasCancelledBounds G c₁ c₂ w) :
    ∃ φ, IsGluedNormalisedState V G W₁ W₂ c φ := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain ⟨M₁, hM₁⟩ := exists_isResidualReduction_ofBases W₁ c₁
  obtain ⟨M₂, hM₂⟩ := exists_isResidualReduction_ofBases W₂ c₂
  obtain ⟨κ₁, hκ₁⟩ := exists_isTorsionFactor htorsion₁ W₁ gf₁ ι
  obtain ⟨κ₂, hκ₂⟩ := exists_isTorsionFactor htorsion₂ W₂ gf₂ ι
  obtain ⟨Ψ₁, ε₁, hΨ₁⟩ := exists_isFibreIntegral_state (ι := ι) (V P₁) hM₁
    (feynmanState_mem_formalFunctionals W₁.deg_le (feynmanStateConverges W₁ (V P₁)))
  obtain ⟨Ψ₂, ε₂, hΨ₂⟩ := exists_isFibreIntegral_state (ι := ι) (V P₂) hM₂
    (feynmanState_mem_formalFunctionals W₂.deg_le (feynmanStateConverges W₂ (V P₂)))
  obtain ⟨hc, hbounds⟩ := hcon M₁ M₂ Ψ₁ Ψ₂ ε₁ ε₂ hM₁ hM₂ hΨ₁ hΨ₂
  have hm₁ := mem_of_isFibreIntegral hΨ₁
  have hm₂ := mem_of_isFibreIntegral hΨ₂
  obtain ⟨w, hw, hwc⟩ := exists_isBiformal_contraction G hc hm₁ hm₂
  exact exists_isGluedNormalisedState_of_contraction G c₁ c₂ c hV₁ hV₂ hκ₁ hκ₂ hM₁ hM₂ hΨ₁ hΨ₂ hc
    hw hwc (hbounds w hw hwc).1 (hbounds w hw hwc).2

end QuantisationTheory.BVBFV.GluedState

end

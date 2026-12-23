/-
Glued states through the Feynman series of cohomological residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.Existence

/-!
# Glued states through Feynman series

The glued state of two spaces of residual fields represented by bases exists as soon as cancelling
the pairs of the seam at a residual coordinate stays in the family of the contractions of their
sums over graphs with marked variables.

## Main results

* `QuantisationTheory.BVBFV.GluedState.exists_isGluedNormalisedState_of_represented`
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedState

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {ι : Type}

variable [Fintype ι] [hd : DecidableEq ι] (G : BoundaryGluing P₁ P₂ P)

/-- **The glued state exists** for spaces represented by bases for which cancelling the pairs of
the seam stays in the family of contractions. -/
theorem exists_isGluedNormalisedState_of_represented
    (htorsion₁ : ∀ (k : ℕ → ℕ) (h : ∀ p, Basis (Fin (k p)) ℝ (P₁.cohomologyA p)),
      ∃ t, IsRelativeTorsion P₁ h t)
    (htorsion₂ : ∀ (k : ℕ → ℕ) (h : ∀ p, Basis (Fin (k p)) ℝ (P₂.cohomologyA p)),
      ∃ t, IsRelativeTorsion P₂ h t)
    (V : ∀ P : PolarisedManifold n, Interaction n P.M ι)
    (hV₁ : ∀ t, 3 ≤ (V P₁).arity t) (hV₂ : ∀ t, 3 ≤ (V P₂).arity t)
    (W₁ : ResidualSpace P₁) (W₂ : ResidualSpace P₂)
    {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁}
    {c₂ : ResidualBases gf₂}
    (hW₁ : IsRepresentedBy (V P₁) W₁ c₁) (hW₂ : IsRepresentedBy (V P₂) W₂ c₂)
    (hrules : StaysInFamily G c₁ c₂ (V P₁) (V P₂))
    {gf : GaugeFixing P} (c : ResidualBases gf) :
    ∃ φ, IsGluedNormalisedState V G W₁ W₂ c φ := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain ⟨M₁, ε₁, hM₁, hΨ₁⟩ := hW₁
  obtain ⟨M₂, ε₂, hM₂, hΨ₂⟩ := hW₂
  obtain ⟨κ₁, hκ₁⟩ := exists_isTorsionFactor htorsion₁ W₁ gf₁ ι
  obtain ⟨κ₂, hκ₂⟩ := exists_isTorsionFactor htorsion₂ W₂ gf₂ ι
  set Ψ₁ := feynmanState (V P₁) c₁.gaugeData P₁.orientation P₁.boundaryOrientation with hΨ₁def
  set Ψ₂ := feynmanState (V P₂) c₂.gaugeData P₂.orientation P₂.boundaryOrientation with hΨ₂def
  have hc : SeamContractible G Ψ₁ Ψ₂ := by
    have h := markedContractible G c₁ c₂ (V P₁) (V P₂) [] []
    rwa [markedSum_nil_eq_feynmanState, markedSum_nil_eq_feynmanState] at h
  obtain ⟨w, hw, hwc⟩ :=
    exists_isBiformal_contraction G hc (mem_of_isFibreIntegral hΨ₁) (mem_of_isFibreIntegral hΨ₂)
  obtain ⟨htwo, hlong⟩ := hasCancelledBounds_of_staysInFamily hrules hwc
  exact exists_isGluedNormalisedState_of_contraction G c₁ c₂ c hV₁ hV₂ hκ₁ hκ₂ hM₁ hM₂ hΨ₁ hΨ₂ hc
    hw hwc htwo hlong

end QuantisationTheory.BVBFV.GluedState

end

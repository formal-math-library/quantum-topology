/-
Every space of residual fields is represented by cohomological bases.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Existence
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.Representation
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.States
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Existence
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Reduced.SplittingKernel
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Existence

/-!
# Representations of spaces of residual fields

Every space of residual fields is represented by cohomological bases in some gauge fixing, those
of a reduced space.  As cancelling the pairs of the seam stays in the family of contractions of
any bases, the glued state exists.

## Main results

* `QuantisationTheory.BVBFV.GluedState.exists_isRepresentedBy`: the representation.
* `QuantisationTheory.BVBFV.GluedState.exists_isGluedNormalisedState_of_unimodular`: the glued
  state.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedState

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Every space of residual fields is represented by bases.** -/
theorem exists_isRepresentedBy {V : Interaction n P.M ι} (hV : V.IsUnimodular)
    (W : ResidualSpace P) :
    ∃ (gf : GaugeFixing P) (c : ResidualBases gf), IsRepresentedBy V W c := by
  obtain ⟨gf⟩ := nonempty_gaugeFixing P
  obtain ⟨c⟩ := nonempty_residualBases gf
  obtain ⟨M, hM⟩ := exists_isResidualReduction_ofBases W c
  obtain ⟨K, hK, κ, h⟩ := exists_isFibreIntegral_state_reducedSpace (ι := ι) hV hM
  exact ⟨_, _, isRepresentedBy_reducedBases hM hK V h⟩

/-- **The glued state exists** for any two spaces of residual fields of unimodular interactions
whose vertices have at least three half-edges. -/
theorem exists_isGluedNormalisedState_of_unimodular (G : BoundaryGluing P₁ P₂ P)
    (htorsion₁ : ∀ (k : ℕ → ℕ) (h : ∀ p, Basis (Fin (k p)) ℝ (P₁.cohomologyA p)),
      ∃ t, IsRelativeTorsion P₁ h t)
    (htorsion₂ : ∀ (k : ℕ → ℕ) (h : ∀ p, Basis (Fin (k p)) ℝ (P₂.cohomologyA p)),
      ∃ t, IsRelativeTorsion P₂ h t)
    (V : ∀ P : PolarisedManifold n, Interaction n P.M ι)
    (hV₁ : ∀ t, 3 ≤ (V P₁).arity t) (hV₂ : ∀ t, 3 ≤ (V P₂).arity t)
    (hu₁ : (V P₁).IsUnimodular) (hu₂ : (V P₂).IsUnimodular)
    (hn : n ≠ 0)
    (W₁ : ResidualSpace P₁) (W₂ : ResidualSpace P₂)
    {gf : GaugeFixing P} (c : ResidualBases gf) :
    ∃ φ, IsGluedNormalisedState V G W₁ W₂ c φ := by
  obtain ⟨gf₁, c₁, h₁⟩ := exists_isRepresentedBy hu₁ W₁
  obtain ⟨gf₂, c₂, h₂⟩ := exists_isRepresentedBy hu₂ W₂
  exact exists_isGluedNormalisedState_of_represented G htorsion₁ htorsion₂ V hV₁ hV₂ W₁ W₂ h₁ h₂
    (staysInFamily hn G c₁ c₂ (V P₁) (V P₂)) c

end QuantisationTheory.BVBFV.GluedState

end

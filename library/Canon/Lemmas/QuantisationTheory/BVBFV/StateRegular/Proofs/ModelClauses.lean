/-
The state of the two models exists and is closed.
-/
import Canon.FieldTheory.BVBFV.Proofs.AdaptedTriangulation
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Pushforward
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualStateImage
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleGaugeData
import Canon.Lemmas.QuantisationTheory.BVBFV.StateRegular.Derivation
import Canon.Lemmas.QuantisationTheory.BVBFV.StateRegular.StateSpace
import Canon.Lemmas.QuantisationTheory.BVBFV.UnionAdditive

/-!
# The boundary operator and the closed state of the two models

For gauge-fixing data with vanishing hidden faces every normalised state of non-abelian BF and
split Chern–Simons theory is a state and solves the modified quantum master equation, and such a
state exists.

## Main results

* `QuantisationTheory.BVBFV.exists_isNormalisedState_model`: **the state exists.**
* `QuantisationTheory.BVBFV.isClosedState_of_isNormalisedState`: **every normalised state is closed.**
* `QuantisationTheory.BVBFV.omega_and_state_model`: **clauses (1) and (2)** of the theory.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] [DecidableEq ι]
  {Vs : ∀ Q : PolarisedManifold n, Interaction n Q.M ι}
  {S : ∀ Q : PolarisedManifold n, Set (ResidualSpace Q)} {Z : Set (LaurentSeries ℂ)}
  (W : ResidualSpace P)

/-- **Every normalised state of the two models is closed.** -/
theorem isClosedState_of_isNormalisedState (h : IsBFOrSplitChernSimons Vs S Z)
    (hhidden : HiddenFacesVanish (Vs P) W.gaugeData)
    {ψ : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}
    (hψ : IsNormalisedState (Vs P) W ψ) : IsClosedState (Vs P) W ψ :=
  isClosedState_normalisedState h hhidden hψ
    (mem_stateSpace_normalisedState
      (Nat.one_le_iff_ne_zero.2 (ne_zero_of_isBFOrSplitChernSimons h))
      (three_le_arity_of_isBFOrSplitChernSimons h P)
      (fun _ hf hreg => isLogSum_orderCoefficient_fieldDerivation_state h W hhidden
        hf hreg)
      hψ)

/-- **The two models have a normalised state.** -/
theorem exists_isNormalisedState_model (h : IsBFOrSplitChernSimons Vs S Z) :
    ∃ ψ, IsNormalisedState (Vs P) W ψ :=
  exists_isNormalisedState (fun _ b => exists_isRelativeTorsion_of_bases b) (Vs P)
    (three_le_arity_of_isBFOrSplitChernSimons h P) W

/-- **The boundary operator and the state of the two models**: the first two clauses of their
theory. -/
theorem omega_and_state_model (h : IsBFOrSplitChernSimons Vs S Z)
    (hhidden : HiddenFacesVanish (Vs P) W.gaugeData) :
    BoundaryFacesAreSmooth (Vs P) W.gaugeData P.boundaryOrientation ∧
      IsCoboundaryOperator (W.omega (Vs P))
        (stateSpace ι P.aPart Empty Empty.elim P.boundaryOrientation) ∧
      (let H := supportedStates ι Empty P.aPart Empty.elim P.boundaryOrientation
      ∀ s, IsClopen s → ∃ (T₁ : Module.End _ (H s)) (T₂ : Module.End _ (H sᶜ)),
        IsTensorProductDifferential (W.omega (Vs P)) T₁ T₂) ∧
      FeynmanStateConverges (Vs P) W.gaugeData P.orientation P.boundaryOrientation ∧
      Exists (IsNormalisedState (Vs P) W) ∧
      ∀ ψ, IsNormalisedState (Vs P) W ψ → IsClosedState (Vs P) W ψ := by
  have hΩ := isCoboundaryOperator_omega (V := Vs P) W
    (ne_zero_of_isBFOrSplitChernSimons h) (satisfiesCME_of_isBFOrSplitChernSimons h P)
    (isUnimodular_of_isBFOrSplitChernSimons h P) hhidden
    (three_le_arity_of_isBFOrSplitChernSimons h P)
    (hasBoundedWords_of_isBFOrSplitChernSimons h P _)
  exact ⟨boundaryFacesAreSmooth W (Vs P), hΩ, Union.isTensorProductDifferential_omega h W hΩ,
    feynmanStateConverges W (Vs P), exists_isNormalisedState_model W h,
    fun _ hψ => isClosedState_of_isNormalisedState W h hhidden hψ⟩

end QuantisationTheory.BVBFV

end

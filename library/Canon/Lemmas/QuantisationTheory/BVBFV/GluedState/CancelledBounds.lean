/-
Bounds on the cancelled contraction of two series along a seam.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.FibreIntegral.Existence
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Family
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.Contractible
import Canon.FieldTheoryResults.BVBFV.FibreIntegral

/-!
# Bounds on cancelled contractions

The Feynman series of two sets of bases have bounded cancelled contraction as soon as cancelling
the pairs of the seam at a residual coordinate stays in the family of the contractions of their
sums over graphs with marked variables.

## Main definitions

* `QuantisationTheory.BVBFV.GluedState.HasCancelledBounds`: the condition on the contraction.
* `QuantisationTheory.BVBFV.GluedState.StaysInFamily`: the property of cancelling.
* `QuantisationTheory.BVBFV.GluedState.IsRepresentedBy`: bases represent a space if the Feynman
  series of the bases is a fibre integral of its state.

## Main results

* `QuantisationTheory.BVBFV.GluedState.hasCancelledBounds_of_staysInFamily`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedState

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {ι : Type}

/-- The Feynman series in the bases `c` is a fibre integral of the state of `W` along a
reduction. -/
def IsRepresentedBy [Fintype ι] [DecidableEq ι] (V : Interaction n P.M ι) (W : ResidualSpace P)
    {gf : GaugeFixing P} (c : ResidualBases gf) : Prop :=
  ∃ (M : Bool → c.gaugeData.Res → W.Res → ℝ) (ε : LaurentSeries ℂ),
    IsResidualReduction W (ResidualSpace.ofBases c) M ∧
    ∃ L, IsFibreIntegral n P.aPart W.deg c.gaugeData.deg (componentMatrix ι M) L (W.state V)
      (feynmanState V c.gaugeData P.orientation P.boundaryOrientation) ε

variable (G : BoundaryGluing P₁ P₂ P)

/-- With the pairs of the seam cancelled, the function `w` of the lists of both pieces vanishes
at order zero on two residual coordinates and at every order on long lists of them. -/
def HasCancelledBounds {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁)
    (c₂ : ResidualBases gf₂)
    (w : List (c₁.gaugeData.variables ι).Point → List (c₂.gaugeData.variables ι).Point →
      StateRing) : Prop :=
  (∀ y y', PowerSeries.coeff 0 (strippedAll (seamCross G c₁ c₂)
    ([residualEntry G c₁ c₂ y, residualEntry G c₁ c₂ y'].map (residualSide G c₁ c₂))
      w [] []) = 0) ∧
  ∀ a b (K : ℕ), ∃ N : ℕ,
    ∀ res : List ((Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) × ℝ), N < res.length →
      PowerSeries.coeff K (strippedAll (seamCross G c₁ c₂)
        ((res.map (residualEntry G c₁ c₂)).map (residualSide G c₁ c₂)) w a b) = 0

/-- The contraction of two series along the seam is a biformal function. -/
theorem exists_isBiformal_contraction [Fintype ι] {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂}
    {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}
    {f₁ : List (c₁.gaugeData.variables ι).Point → StateRing}
    {f₂ : List (c₂.gaugeData.variables ι).Point → StateRing}
    (hcon : SeamContractible G f₁ f₂)
    (hf₁ : f₁ ∈ formalFunctionals (c₁.gaugeData.variables ι) StateRing)
    (hf₂ : f₂ ∈ formalFunctionals (c₂.gaugeData.variables ι) StateRing) :
    ∃ w, IsBiformal w ∧ ∀ a c, IsCompositeSeamContraction G f₁ f₂ a c (w a c) := by
  choose w hw using exists_isCompositeSeamContraction hcon
  exact ⟨w, ⟨fun c => mem_formalFunctionals_of_combination hf₁ fun a a' as r r' hd hd' h =>
      contraction_combination_left hcon (hw a c) (hw a' c) (hw as c) hd hd' h,
    fun a => mem_formalFunctionals_of_combination hf₂ fun b b' bs r r' _ _ h =>
      contraction_combination_right hcon (hw a b) (hw a b') (hw a bs) h⟩, hw⟩

variable {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂}
  (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂) (V₁ : Interaction n P₁.M ι)
  (V₂ : Interaction n P₂.M ι) [Fintype ι]

/-- Cancelling the pairs of the seam at a residual coordinate of either piece stays in the family
of contractions, up to products with functionals of one entry. -/
def StaysInFamily : Prop :=
  (∀ Y₁ Y₂ y, (∀ x ∈ Y₁, isMarkedVariable false x) → (∀ x ∈ Y₂, isMarkedVariable true x) →
    isResidualVariable y = true →
    IsReached (isMarkedVariable false) (isMarkedVariable true)
      (fun x => isResidualVariable x = true) (fun x => isResidualVariable x = true)
      (contractionFamily G c₁ c₂ V₁ V₂) (Y₁.length + Y₂.length + 1)
      (strippedLeft (seamCross G c₁ c₂) y (contractionFamily G c₁ c₂ V₁ V₂ Y₁ Y₂))) ∧
  ∀ Y₁ Y₂ z, (∀ x ∈ Y₁, isMarkedVariable false x) → (∀ x ∈ Y₂, isMarkedVariable true x) →
    isResidualVariable z = true →
    IsReached (isMarkedVariable false) (isMarkedVariable true)
      (fun x => isResidualVariable x = true) (fun x => isResidualVariable x = true)
      (contractionFamily G c₁ c₂ V₁ V₂) (Y₁.length + Y₂.length + 1)
      (strippedRight (seamCross G c₁ c₂) z (contractionFamily G c₁ c₂ V₁ V₂ Y₁ Y₂))

variable {G c₁ c₂ V₁ V₂}

/-- **The cancelled contraction of two Feynman series is bounded.** -/
theorem hasCancelledBounds_of_staysInFamily
    (hrules : StaysInFamily G c₁ c₂ V₁ V₂)
    {w : List (c₁.gaugeData.variables ι).Point → List (c₂.gaugeData.variables ι).Point → StateRing}
    (hw : ∀ a b, IsCompositeSeamContraction G
      (feynmanState V₁ c₁.gaugeData P₁.orientation P₁.boundaryOrientation)
      (feynmanState V₂ c₂.gaugeData P₂.orientation P₂.boundaryOrientation) a b (w a b)) :
    HasCancelledBounds G c₁ c₂ w := by
  have hcon := markedContractible G c₁ c₂ V₁ V₂
  have hfam : w = contractionFamily G c₁ c₂ V₁ V₂ [] [] := by
    funext a b
    refine PowerSeries.ext fun K => AddMonoidAlgebra.ext (Finsupp.ext fun e => ?_)
    obtain ⟨m, hm⟩ := (hcon [] []).vanish a K
    have hf := isCompositeSeamContraction_contractionFamily hcon [] [] a b
    have h' := hw a b
    rw [← markedSum_nil_eq_feynmanState, ← markedSum_nil_eq_feynmanState] at h'
    rw [coeff_eq_contractionCoeff (hcon [] []) h' hm e,
      coeff_eq_contractionCoeff (hcon [] []) hf hm e]
  subst hfam
  exact cancelledBounds_of_rules hcon hrules.1 hrules.2

end QuantisationTheory.BVBFV.GluedState

end

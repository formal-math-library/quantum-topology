/-
The master equation of the state of forms that are limits of forms with a width.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.StateLimit
import Canon.Lemmas.QuantisationTheory.BVBFV.ExactLimit.FeynmanMaster
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.ComplexMaster
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.WitnessState

/-!
# The master equation in the limit of the widths

Forms on a space of residual fields which depend on a width and whose states are killed by the
operator of the Feynman series of that space keep this property in the limit, as soon as the
weight of each graph tends to its weight for the limiting forms.  When only the graphs of a class
tend and the states are invertible constants times the sums over the class, as when closed
components split off, the limiting sum over the class keeps this property.

## Main results

* `QuantisationTheory.BVBFV.feynmanMaster_feynmanState_eq_zero_of_widths`
* `QuantisationTheory.BVBFV.feynmanMaster_feynmanState_eq_zero_of_complexWidths`
* `QuantisationTheory.BVBFV.feynmanMaster_comap_pairCoordinates_eq_zero`: for the joined forms.
* `QuantisationTheory.BVBFV.feynmanMaster_graphClassState_eq_zero_of_complexWidths`: **for a class
  of graphs, up to constants.**
-/

open Filter
open scoped Manifold ContDiff Topology
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open ClusterLimit in
/-- **The master equation passes to the limit of the widths.** -/
theorem feynmanMaster_feynmanState_eq_zero_of_widths {n : ℕ} {P : PolarisedManifold (n + 1)}
    {ι : Type} [Fintype ι] (V : Interaction (n + 1) P.M ι) (U : ResidualSpace P)
    {η : P.PairForm (n + 1)}
    {χ : (r : U.Res) → (x : P.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (U.deg r)]→L[ℝ] ℝ}
    {χ' : (r : U.Res) →
      (x : P.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (n + 1 + 1 - U.deg r)]→L[ℝ] ℝ}
    (D : GaugeWidth (U.gaugeData.withForms η χ χ'))
    (hX : ∀ᶠ h in 𝓝[>] (0 : ℝ), feynmanMaster V U
      (feynmanState V (D.data h) P.orientation P.boundaryOrientation) = 0)
    (hweight : ∀ (k : ℕ) (τ : Fin k → V.Monomial)
      (l : List ((U.gaugeData.withForms η χ χ').variables ι).Point) Γ,
      IsGraph V (U.gaugeData.withForms η χ χ') τ l Γ → ∀ d : ℤ,
        Tendsto
          (fun h => (graphWeight V (D.data h) P.orientation P.boundaryOrientation τ l Γ).coeff d)
          (𝓝[>] 0) (𝓝 ((graphWeight V (U.gaugeData.withForms η χ χ') P.orientation
            P.boundaryOrientation τ l Γ).coeff d))) :
    feynmanMaster V U (feynmanState V (U.gaugeData.withForms η χ χ') P.orientation
      P.boundaryOrientation) = 0 :=
  feynmanMaster_eq_zero_of_tendsto V U (Nat.succ_ne_zero n)
    (X := fun h => feynmanState V (D.data h) P.orientation P.boundaryOrientation) hX
    fun l K e => tendsto_seriesCoefficient_feynmanState D K e fun τ Γ hΓ d =>
      hweight K τ l Γ hΓ d

open ClusterLimit in
/-- **So it does for forms on the complex of the space at small widths**, whose states are killed
without any duality of the representatives. -/
theorem feynmanMaster_feynmanState_eq_zero_of_complexWidths {n : ℕ}
    {P : PolarisedManifold (n + 1)} {ι : Type} [Fintype ι] [DecidableEq ι]
    (V : Interaction (n + 1) P.M ι) (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (U : ResidualSpace P) {η : P.PairForm (n + 1)}
    {χ : (r : U.Res) → (x : P.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (U.deg r)]→L[ℝ] ℝ}
    {χ' : (r : U.Res) →
      (x : P.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (n + 1 + 1 - U.deg r)]→L[ℝ] ℝ}
    (D : GaugeWidth (U.gaugeData.withForms η χ χ'))
    (hD : ∀ᶠ h in 𝓝[>] (0 : ℝ), IsComplexForms U (D.eta h) (D.chi h) (D.chiDual h) ∧
      HiddenFacesVanish V (U.gaugeData.withForms (D.eta h) (D.chi h) (D.chiDual h)))
    (hweight : ∀ (k : ℕ) (τ : Fin k → V.Monomial)
      (l : List ((U.gaugeData.withForms η χ χ').variables ι).Point) Γ,
      IsGraph V (U.gaugeData.withForms η χ χ') τ l Γ → ∀ d : ℤ,
        Tendsto
          (fun h => (graphWeight V (D.data h) P.orientation P.boundaryOrientation τ l Γ).coeff d)
          (𝓝[>] 0) (𝓝 ((graphWeight V (U.gaugeData.withForms η χ χ') P.orientation
            P.boundaryOrientation τ l Γ).coeff d))) :
    feynmanMaster V U (feynmanState V (U.gaugeData.withForms η χ χ') P.orientation
      P.boundaryOrientation) = 0 :=
  feynmanMaster_feynmanState_eq_zero_of_widths V U D
    (hD.mono fun _ h => h.1.feynmanMaster_feynmanState_eq_zero hcme hV h.2) hweight

open ClusterLimit in
/-- **The operator of the Feynman series of the space kills the state of the joined forms read in
it**, if these forms are limits of forms on its complex. -/
theorem feynmanMaster_comap_pairCoordinates_eq_zero {n : ℕ}
    {P₁ P₂ P : PolarisedManifold (n + 1)} {G : BoundaryGluing P₁ P₂ P}
    {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁}
    {c₂ : ResidualBases gf₂} {ι : Type} [Fintype ι] [DecidableEq ι] {U : ResidualSpace P}
    {σ : U.Res ≃ c₁.gaugeData.Res ⊕ c₂.gaugeData.Res}
    {hσ : ∀ r, U.deg r = joinedDegree c₁ c₂ (σ r)}
    (V : Interaction (n + 1) P.M ι) (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
      TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
    {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
      TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (n + 1 + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
    {η : P.PairForm (n + 1)}
    {χ : (r : U.Res) → (x : P.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (U.deg r)]→L[ℝ] ℝ}
    {χ' : (r : U.Res) →
      (x : P.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (n + 1 + 1 - U.deg r)]→L[ℝ] ℝ}
    (hχ : ∀ r x (v : Fin (U.deg r) → EuclideanSpace ℝ (Fin (n + 2))),
      χ r x v = chi (σ r) x (v ∘ Fin.cast (hσ r).symm))
    (hχ' : ∀ r x (v : Fin (n + 1 + 1 - U.deg r) → EuclideanSpace ℝ (Fin (n + 2))),
      χ' r x v = chiDual (σ r) x (v ∘ Fin.cast (by rw [hσ r])))
    (D : GaugeWidth (U.gaugeData.withForms η χ χ'))
    (hD : ∀ᶠ h in 𝓝[>] (0 : ℝ), IsComplexForms U (D.eta h) (D.chi h) (D.chiDual h) ∧
      HiddenFacesVanish V (U.gaugeData.withForms (D.eta h) (D.chi h) (D.chiDual h)))
    (hweight : ∀ (k : ℕ) (τ : Fin k → V.Monomial)
      (l : List ((U.gaugeData.withForms η χ χ').variables ι).Point) Γ,
      IsGraph V (U.gaugeData.withForms η χ χ') τ l Γ → ∀ d : ℤ,
        Tendsto
          (fun h => (graphWeight V (D.data h) P.orientation P.boundaryOrientation τ l Γ).coeff d)
          (𝓝[>] 0) (𝓝 ((graphWeight V (U.gaugeData.withForms η χ χ') P.orientation
            P.boundaryOrientation τ l Γ).coeff d))) :
    feynmanMaster V U (comap (pairCoordinates G c₁ c₂ U σ hσ)
      (feynmanState V (joinedData c₁ c₂ G chi chiDual η) P.orientation
        P.boundaryOrientation)) = 0 :=
  (congrArg (feynmanMaster V U) (comap_pairCoordinates_feynmanState hχ hχ').1).trans
    (feynmanMaster_feynmanState_eq_zero_of_complexWidths V hcme hV U D hD hweight)

open ClusterLimit in
/-- **For the sum over a class of graphs**: if at small widths the states of forms on the complex
are invertible constants times the sums over the class and the weights of the class tend, then the
limiting sum over the class is killed, whether or not the constants converge. -/
theorem feynmanMaster_graphClassState_eq_zero_of_complexWidths {n : ℕ}
    {P : PolarisedManifold (n + 1)} {ι : Type} [Fintype ι] [DecidableEq ι]
    (V : Interaction (n + 1) P.M ι) (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (U : ResidualSpace P) {η : P.PairForm (n + 1)}
    {χ : (r : U.Res) → (x : P.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (U.deg r)]→L[ℝ] ℝ}
    {χ' : (r : U.Res) →
      (x : P.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (n + 1 + 1 - U.deg r)]→L[ℝ] ℝ}
    (D : GaugeWidth (U.gaugeData.withForms η χ χ'))
    (C : ∀ (k : ℕ) (τ : Fin k → V.Monomial)
      (l : List ((U.gaugeData.withForms η χ χ').variables ι).Point),
      (HalfEdge V (U.gaugeData.withForms η χ χ') τ l →
        HalfEdge V (U.gaugeData.withForms η χ χ') τ l ⊕ Fin l.length) → Prop)
    (hD : ∀ᶠ h in 𝓝[>] (0 : ℝ), IsComplexForms U (D.eta h) (D.chi h) (D.chiDual h) ∧
      HiddenFacesVanish V (U.gaugeData.withForms (D.eta h) (D.chi h) (D.chiDual h)) ∧
      ∃ u : StateRing, IsUnit u ∧
        feynmanState V (D.data h) P.orientation P.boundaryOrientation =
          u • graphClassState V (D.data h) C)
    (hweight : ∀ (k : ℕ) (τ : Fin k → V.Monomial)
      (l : List ((U.gaugeData.withForms η χ χ').variables ι).Point) Γ,
      IsGraph V (U.gaugeData.withForms η χ χ') τ l Γ → C k τ l Γ → ∀ d : ℤ,
        Tendsto
          (fun h => (graphWeight V (D.data h) P.orientation P.boundaryOrientation τ l Γ).coeff d)
          (𝓝[>] 0) (𝓝 ((graphWeight V (U.gaugeData.withForms η χ χ') P.orientation
            P.boundaryOrientation τ l Γ).coeff d))) :
    feynmanMaster V U (graphClassState V (U.gaugeData.withForms η χ χ') C) = 0 := by
  refine feynmanMaster_eq_zero_of_tendsto V U (Nat.succ_ne_zero n)
    (X := fun h => graphClassState V (D.data h) C) (hD.mono fun h hh => ?_)
    fun l K e => tendsto_seriesCoefficient_graphClassState D C K e fun τ Γ hΓ hC d =>
      hweight K τ l Γ hΓ hC d
  obtain ⟨hcomplex, hhidden, u, hu, hfac⟩ := hh
  have h0 := (congrArg (feynmanMaster V U) hfac).symm.trans
    (hcomplex.feynmanMaster_feynmanState_eq_zero hcme hV hhidden)
  rw [feynmanMaster_smul] at h0
  exact funext fun l => hu.mul_right_eq_zero.1 (congrFun h0 l)

end QuantisationTheory.BVBFV

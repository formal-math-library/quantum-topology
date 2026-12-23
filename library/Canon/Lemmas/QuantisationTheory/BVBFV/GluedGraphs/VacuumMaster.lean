/-
The master equation in the limit of the widths from the graphs without closed clusters alone.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.VacuumFactor
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedMaster
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.WickSeries
import Canon.Lemmas.FieldTheoryResults.BVBFV.EmptyGraph

/-!
# The master equation in the limit, vacuum graphs apart

The series on no variables is a unit which multiplies the graphs without closed clusters, and the
operator of the Feynman series is linear over series.  So the master equation passes to the limit
of the widths as soon as the coefficients of the sums over the graphs without closed clusters
tend; the closed clusters need no limit.

## Main results

* `QuantisationTheory.BVBFV.feynmanState_data_eq_smul_openGraphs`
* `QuantisationTheory.BVBFV.feynmanMaster_feynmanState_eq_zero_of_widthFamilies`: three fields per
  monomial at a seam surface.
-/

open Filter
open scoped Manifold ContDiff Topology
open _root_.BVBFV FieldTheoryResults.BVBFV
open QuantisationTheory.BVBFV.ClusterLimit QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- The series on no variables is a unit. -/
theorem isUnit_feynmanState_nil {n : ℕ} {P : PolarisedManifold n} {ι : Type}
    (V : Interaction n P.M ι) (G : GaugeData n P.M P.N) :
    IsUnit (feynmanState V G P.orientation P.boundaryOrientation []) :=
  PowerSeries.isUnit_iff_constantCoeff.2 (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_feynmanState_empty]
    exact isUnit_one)

/-- Equivalent classes of graphs give the same series. -/
theorem graphClassState_congr {n : ℕ} {P : PolarisedManifold (n + 1)} {ι : Type}
    {V : Interaction (n + 1) P.M ι} {G : GaugeData (n + 1) P.M P.N}
    {C C' : ∀ (k : ℕ) (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point),
      (HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) → Prop}
    (h : ∀ k τ l Γ, C k τ l Γ ↔ C' k τ l Γ) : graphClassState V G C = graphClassState V G C' :=
  congrArg (graphClassState V G)
    (funext fun k => funext fun τ => funext fun l => funext fun Γ => propext (h k τ l Γ))

/-- **The state at a width is its value on no variables times the graphs without closed
clusters**, the latter read at the limiting data. -/
theorem feynmanState_data_eq_smul_openGraphs {n : ℕ} {P : PolarisedManifold (n + 1)} {ι : Type}
    {V : Interaction (n + 1) P.M ι} {G : GaugeData (n + 1) P.M P.N}
    (hdeg : ∀ r, G.deg r ≤ n + 1 + 1) (D : GaugeWidth G) (h : ℝ)
    (hint : FeynmanStateConverges V (D.data h) P.orientation P.boundaryOrientation) :
    feynmanState V (D.data h) P.orientation P.boundaryOrientation =
      feynmanState V (D.data h) P.orientation P.boundaryOrientation [] •
        graphClassState V (D.data h) (IsOpenGraph (G := G)) := by
  funext l
  have h1 := feynmanState_eq_mul_openGraphs (V := V) (G := D.data h) hdeg hint l
  have hC : graphClassState V (D.data h) (IsOpenGraph (G := D.data h)) =
      graphClassState V (D.data h) (IsOpenGraph (G := G)) :=
    graphClassState_congr (C := IsOpenGraph (G := D.data h))
      (C' := fun k τ l Γ => IsOpenGraph (G := G) k τ l Γ) fun k τ l Γ => isOpenGraph_data D h Γ
  rw [h1, hC]
  rfl

variable {n : ℕ} {P : PolarisedManifold (n + 1)} {ι : Type} [Fintype ι]
  (V : Interaction (n + 1) P.M ι) (U : ResidualSpace P)
  {η : P.PairForm (n + 1)}
  {χ : (r : U.Res) → (x : P.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (U.deg r)]→L[ℝ] ℝ}
  {χ' : (r : U.Res) →
    (x : P.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (n + 1 + 1 - U.deg r)]→L[ℝ] ℝ}

/-- **The master equation of the limit at a seam surface**, three fields per monomial: from the
seam families of the propagator and the representatives. -/
theorem feynmanMaster_feynmanState_eq_zero_of_widthFamilies [DecidableEq ι] {N : ℕ}
    {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N} {seam W : Set P.M} {t : P.M → ℝ}
    {es : P.M → ClusterLimit.Coord N} {ν : ClusterLimit.Coord N}
    (hW : IsSeamHeight P seam W t) (hfr : IsSeamFrame A es t ν W)
    (heW : ∀ x ∈ W, A.e x = es x + t x • ν)
    (hn : n = 1) (harity : ∀ t, V.arity t = 3) (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (D : GaugeWidth (U.gaugeData.withForms η χ χ')) (hlimit : D.IsLimit seam)
    (hfam : D.HasWidthFamilies seam W t es ν)
    (hD : ∀ᶠ h in 𝓝[>] (0 : ℝ), IsComplexForms U (D.eta h) (D.chi h) (D.chiDual h) ∧
      HiddenFacesVanish V (U.gaugeData.withForms (D.eta h) (D.chi h) (D.chiDual h)))
    (hint : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      FeynmanStateConverges V (D.data h) P.orientation P.boundaryOrientation)
    (hint₀ : FeynmanStateConverges V (U.gaugeData.withForms η χ χ') P.orientation
      P.boundaryOrientation) :
    feynmanMaster V U (feynmanState V (U.gaugeData.withForms η χ χ') P.orientation
      P.boundaryOrientation) = 0 := by
  have hopen : feynmanMaster V U (graphClassState V (U.gaugeData.withForms η χ χ')
      (IsOpenGraph (G := U.gaugeData.withForms η χ χ'))) = 0 :=
    feynmanMaster_graphClassState_eq_zero_of_complexWidths V hcme hV U D _
      ((hD.and hint).mono fun h hh =>
        ⟨hh.1.1, hh.1.2, _, isUnit_feynmanState_nil _ _,
          feynmanState_data_eq_smul_openGraphs U.deg_le D h hh.2⟩)
      fun k τ l Γ hΓ ho d => tendsto_coeff_graphWeight_of_widthFamilies hW hfr heW rfl hlimit
        hfam hint hΓ (fun v₀ β hβ => hasLowLoops_of_not_isClosedCluster D hΓ hn harity v₀ (ho β hβ))
        d
  exact (congrArg (feynmanMaster V U) (funext fun l =>
      feynmanState_eq_mul_openGraphs U.deg_le hint₀ l : _ = (_ : StateRing) • _)).trans
    ((feynmanMaster_smul _ _).trans (by rw [hopen, smul_zero]))

end QuantisationTheory.BVBFV

end

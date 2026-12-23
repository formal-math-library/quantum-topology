/-
The cluster limit of states of theories with few loops.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.FixedReadings
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.GraphLoops
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.StateLimit

/-!
# The cluster limit of the models

Let propagators and representatives with a width tend off the seam to those of gauge data, and
near every configuration have seam families in coordinates at the seam.  If the monomials have
one field `B` each, the coefficients of the states at small widths tend to those of the state of
the gauge data.  With three fields per monomial at a seam surface the same holds for the sums over
the graphs without closed clusters.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.GaugeWidth.HasWidthFamilies`: the seam families.
* `QuantisationTheory.BVBFV.ClusterLimit.IsOpenGraph`: no closed cluster.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.tendsto_seriesCoefficient_feynmanState_of_single_target`
* `QuantisationTheory.BVBFV.ClusterLimit.tendsto_seriesCoefficient_openGraphs`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function BVBFV
open scoped Manifold ContDiff Topology
open QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n N : ℕ} {P : PolarisedManifold (n + 1)} {ι : Type} {V : Interaction (n + 1) P.M ι}
  {G : GaugeData (n + 1) P.M P.N} {seam W : Set P.M} {t : P.M → ℝ}

/-- **Seam families of the propagator and the representatives** near every configuration. -/
def GaugeWidth.HasWidthFamilies (D : GaugeWidth G) (seam W : Set P.M) (t : P.M → ℝ)
    (es : P.M → Coord N) (ν : Coord N) : Prop :=
  ∀ (k m : ℕ) (c : Fin k → P.M) (e : Fin m → P.N) u₀,
    (∀ v, u₀.1 v ∈ (extChartAt (𝓡∂ (n + 2)) (c v)).target) →
    (∀ b, u₀.2 b ∈ (extChartAt (𝓡 (n + 1)) (e b)).target) →
    ∃ s : Set (ConfigurationVector (n + 1) k m), IsCompact s ∧ u₀ ∈ s ∧
    s ∈ 𝓝[{u | ∀ v, u.1 v ∈ range (𝓡∂ (n + 2))}] u₀ ∧ ∃ K : SeamCentring P seam W t c e s,
    (∀ v₀ p p', p ≠ p' → K.HasSeamFamily es ν (SeamFactor.pair p p' (n + 1) D.eta)
      (seamEnds v₀ (SeamFactor.pair p p' (n + 1) D.eta : SeamFactor P k m))) ∧
    (∀ v₀ r p, K.HasSeamFamily es ν
      (SeamFactor.point p (G.deg r) fun h => D.chi h r) (v₀, v₀)) ∧
    ∀ v₀ r p, K.HasSeamFamily es ν
      (SeamFactor.point p (n + 1 + 1 - G.deg r) fun h => D.chiDual h r) (v₀, v₀)

/-- No nonempty set of bulk points is a closed cluster. -/
def IsOpenGraph (k : ℕ) (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point)
    (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) : Prop :=
  ∀ β : Finset (Fin k), β.Nonempty → ¬ IsClosedCluster Γ β

/-- The width does not enter the notion of an open graph. -/
theorem isOpenGraph_data (D : GaugeWidth G) (h : ℝ) {k : ℕ} {τ : Fin k → V.Monomial}
    {l : List (G.variables ι).Point}
    (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    IsOpenGraph (G := D.data h) k τ l Γ ↔ IsOpenGraph (G := G) k τ l Γ := by
  refine forall_congr' fun β => imp_congr_right fun _ => not_congr (forall_congr' fun g => ?_)
  rcases g with g | g <;> exact imp_congr Iff.rfl (exists_congr fun g' => by
    rcases g' with g' | g' <;> rfl)

variable {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N} {es : P.M → Coord N} {ν : Coord N}

/-- The limit of a weight from the families and the loop bound. -/
theorem tendsto_coeff_graphWeight_of_widthFamilies (hW : IsSeamHeight P seam W t)
    (hfr : IsSeamFrame A es t ν W) (heW : ∀ x ∈ W, A.e x = es x + t x • ν)
    (hincl : G.incl = P.incl) {D : GaugeWidth G} (hD : D.IsLimit seam)
    (hfam : D.HasWidthFamilies seam W t es ν)
    (hint : ∀ᶠ h in 𝓝[>] 0,
      FeynmanStateConverges V (D.data h) P.orientation P.boundaryOrientation)
    {k : ℕ} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}
    {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hΓ : IsGraph V G τ l Γ)
    (hloops : ∀ (v₀ : Fin k) (β : Finset (Fin k)), β.Nonempty →
      HasLowLoops (List.finRange (graphSeamFactors D Γ).length)
        (fun i => seamEnds v₀ (graphSeamFactors D Γ)[i]) n β) (d : ℤ) :
    Tendsto (fun h => (graphWeight V (D.data h) P.orientation P.boundaryOrientation τ l Γ).coeff d)
      (𝓝[>] 0) (𝓝 ((graphWeight V G P.orientation P.boundaryOrientation τ l Γ).coeff d)) := by
  refine tendsto_coeff_graphWeight hW hfr heW hincl hD hΓ
    (hint.mono fun h hh => hh k τ l Γ ((isGraph_withForms _ _ _).2 hΓ)) hloops
    (fun c e u₀ hb he => ?_) d
  obtain ⟨s, hs, hu₀, hsA, K, heta, hchi, hchiDual⟩ := hfam k _ c e u₀ hb he
  exact ⟨s, hs, hu₀, hsA, K, fun v₀ => hasSeamFamily_graphSeamFactors es ν K hW hs D hΓ v₀
    (heta v₀) (hchi v₀) (hchiDual v₀)⟩

/-- **The limit of the state with one field `B` per monomial.** -/
theorem tendsto_seriesCoefficient_feynmanState_of_single_target (hW : IsSeamHeight P seam W t)
    (hfr : IsSeamFrame A es t ν W) (heW : ∀ x ∈ W, A.e x = es x + t x • ν)
    (hincl : G.incl = P.incl) {D : GaugeWidth G} (hD : D.IsLimit seam)
    (hfam : D.HasWidthFamilies seam W t es ν)
    (hint : ∀ᶠ h in 𝓝[>] 0,
      FeynmanStateConverges V (D.data h) P.orientation P.boundaryOrientation)
    (hB : ∀ t, ∀ a b : Fin (V.arity t),
      (V.field t a).isRight = true → (V.field t b).isRight = true → a = b)
    (l : List (G.variables ι).Point) (K : ℕ) (e : ℤ) :
    Tendsto (fun h => seriesCoefficient K e
        (feynmanState V (D.data h) P.orientation P.boundaryOrientation l)) (𝓝[>] 0)
      (𝓝 (seriesCoefficient K e (feynmanState V G P.orientation P.boundaryOrientation l))) :=
  tendsto_seriesCoefficient_feynmanState D K e fun _ _ hΓ =>
    tendsto_coeff_graphWeight_of_widthFamilies hW hfr heW hincl hD hfam hint hΓ
      fun v₀ β _ => hasLowLoops_of_single_target D hΓ hB v₀ β

/-- **The limit of the graphs without closed clusters** at a seam surface, with three fields per
monomial. -/
theorem tendsto_seriesCoefficient_openGraphs (hW : IsSeamHeight P seam W t)
    (hfr : IsSeamFrame A es t ν W) (heW : ∀ x ∈ W, A.e x = es x + t x • ν)
    (hincl : G.incl = P.incl) {D : GaugeWidth G} (hD : D.IsLimit seam)
    (hfam : D.HasWidthFamilies seam W t es ν)
    (hint : ∀ᶠ h in 𝓝[>] 0,
      FeynmanStateConverges V (D.data h) P.orientation P.boundaryOrientation)
    (hn : n = 1) (harity : ∀ t, V.arity t = 3)
    (l : List (G.variables ι).Point) (K : ℕ) (e : ℤ) :
    Tendsto (fun h => seriesCoefficient K e (graphClassState V (D.data h) (IsOpenGraph (G := G)) l)) (𝓝[>] 0)
      (𝓝 (seriesCoefficient K e (graphClassState V G (IsOpenGraph (G := G)) l))) :=
  tendsto_seriesCoefficient_graphClassState D (IsOpenGraph (G := G)) K e fun _ _ hΓ hopen =>
    tendsto_coeff_graphWeight_of_widthFamilies hW hfr heW hincl hD hfam hint hΓ
      fun v₀ β hβ => hasLowLoops_of_not_isClosedCluster D hΓ hn harity v₀ (hopen β hβ)

end QuantisationTheory.BVBFV.ClusterLimit

end

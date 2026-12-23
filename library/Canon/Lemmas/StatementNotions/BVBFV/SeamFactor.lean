/-
One constant for all regularisations at a seam.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.FeynmanStateConverges
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.StateTransport
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.WidthFactor
import Canon.Lemmas.StatementNotions.BVBFV.FamilyDifference

/-!
# The constant of a seam

The constant of gluing is a generalised limit of the quotients of the vacuum series of a joined
propagator by those of its regularisations.  The vacuum series is the exponential of its connected
graphs, and the weights of these for two regularised propagators with the same geometry of the seam
differ by a limit.  So one constant serves all propagators regularised there.

## Main definitions

* `StatementNotions.BVBFV.vacuumSeries`, `StatementNotions.BVBFV.connectedSeries`: the graphs without
  fields.
* `StatementNotions.BVBFV.IsVacuumFamily`: regularised propagators with a limit.

## Main results

* `StatementNotions.BVBFV.IsVacuumFamily.isQuotientLimit`
* `StatementNotions.BVBFV.exists_seamFactor`: **one constant for all regularisations at a seam.**

This file contains lemmas and auxiliary definitions only.
-/

open Function Filter Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.ClusterLimit
open QuantisationTheory.BVBFV.SeamRegularisation

section Vacuum

variable {n : ℕ} {P : PolarisedManifold (n + 1)} {ι : Type} {V : Interaction (n + 1) P.M ι}
  {G G' : GaugeData (n + 1) P.M P.N}

/-- The lists without variables of two gauge data match. -/
theorem haveSameForms_nil :
    HaveSameForms ([] : List (G.variables ι).Point) ([] : List (G'.variables ι).Point) :=
  ⟨rfl, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩

/-- The convergence of the graphs on no variables depends on the propagator alone. -/
theorem isConfigurationIntegrable_nil (hincl : G'.incl = G.incl) (heta : G'.eta = G.eta)
    (h : ∀ (k : ℕ) (τ : Fin k → V.Monomial) Γ, IsGraph V G τ [] Γ →
      IsConfigurationIntegrable P.orientation P.boundaryOrientation (graphIntegrand V G τ [] Γ))
    (k : ℕ) (τ : Fin k → V.Monomial) (Γ) (hΓ : IsGraph V G' τ [] Γ) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation (graphIntegrand V G' τ [] Γ) := by
  have hs : HaveSameForms ([] : List (G.variables ι).Point) ([] : List (G'.variables ι).Point) :=
    haveSameForms_nil
  obtain ⟨Γ, rfl⟩ := (hs.joins τ).surjective Γ
  have := (isConfigurationIntegrable_cast P.orientation P.boundaryOrientation hs.boundaryCount_eq
    (graphIntegrand V G τ [] Γ)).2 (h k τ Γ ((hs.isGraph_joins_iff Γ).1 hΓ))
  exact Eq.mp (congrArg _ (funext fun x => funext fun y => funext fun w =>
    (hs.graphIntegrand_eq_of_eta hincl heta Γ x y w).symm)) this

end Vacuum

section Window

variable {n : ℕ} {P : PolarisedManifold (n + 1)} {ι : Type} {V : Interaction (n + 1) P.M ι}
  {G : GaugeData (n + 1) P.M P.N} {l : List (G.variables ι).Point}
  {C : ∀ (k : ℕ) (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point),
    (HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) → Prop}

/-- The powers of `ħ` of the graphs of a class lie in the window of the state. -/
theorem seriesCoefficient_graphClassState_eq_zero {K : ℕ} {e : ℤ} (he : e ∉ stateWindow V G l K)
    (η) (χ) (χ') : seriesCoefficient K e (graphClassState V (G.withForms η χ χ') C l) = 0 := by
  classical
  have key : ∀ (G : GaugeData (n + 1) P.M P.N) (l : List (G.variables ι).Point)
      (τ : Fin K → V.Monomial) (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length),
      graphExponent Γ ≠ e →
        (graphWeight V G P.orientation P.boundaryOrientation τ l Γ).coeff e = 0 := by
    intro G l τ Γ h
    rw [graphWeight_eq, hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg h]
  rw [seriesCoefficient_graphClassState, Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero
    fun Γ _ => ?_, mul_zero]
  split_ifs
  · exact key (G.withForms η χ χ') l τ Γ fun h => he (Finset.mem_biUnion.2
      ⟨τ, Finset.mem_univ _, Finset.mem_image.2 ⟨Γ, Finset.mem_univ _, h⟩⟩)
  · rfl

/-- **The differences of the coefficients tend** when those of the weights of the graphs do. -/
theorem tendsto_seriesCoefficient_graphClassState_sub {D E : GaugeWidth G} (K : ℕ) (e : ℤ)
    (hweight : ∀ (τ : Fin K → V.Monomial) Γ, IsGraph V G τ l Γ → C K τ l Γ →
      Tendsto (fun h =>
        (graphWeight V (D.data h) P.orientation P.boundaryOrientation τ l Γ).coeff e -
          (graphWeight V (E.data h) P.orientation P.boundaryOrientation τ l Γ).coeff e) (𝓝[>] 0)
        (𝓝 ((graphWeight V (D.data 0) P.orientation P.boundaryOrientation τ l Γ).coeff e -
          (graphWeight V (E.data 0) P.orientation P.boundaryOrientation τ l Γ).coeff e))) :
    Tendsto (fun h => seriesCoefficient K e (graphClassState V (D.data h) C l) -
        seriesCoefficient K e (graphClassState V (E.data h) C l)) (𝓝[>] 0)
      (𝓝 (seriesCoefficient K e (graphClassState V (D.data 0) C l) -
        seriesCoefficient K e (graphClassState V (E.data 0) C l))) := by
  classical
  simp only [GaugeWidth.data, seriesCoefficient_graphClassState, ← mul_sub,
    ← Finset.sum_sub_distrib]
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun τ _ => tendsto_finsetSum _ fun Γ hΓ => ?_)
  by_cases hC : C K τ l Γ
  · simp only [if_pos hC]
    exact hweight τ Γ (Finset.mem_filter.1 hΓ).2 hC
  · simp only [if_neg hC]
    exact tendsto_const_nhds

end Window

section Factor

variable {n N : ℕ} {P : PolarisedManifold (n + 1)} {ι : Type} {V : Interaction (n + 1) P.M ι}

variable (P) in
/-- Gauge data without residual fields. -/
def vacuumData : GaugeData (n + 1) P.M P.N where
  incl := P.incl
  aPart := P.aPart
  Res := Empty
  deg := Empty.elim
  chi r := r.elim
  chiDual r := r.elim
  eta := 0

/-- A family of propagators, without residual fields. -/
def vacuumWidth (f : ℝ → P.PairForm (n + 1)) : GaugeWidth (vacuumData P) where
  eta := f
  chi _ r := r.elim
  chiDual _ r := r.elim

/-- The width does not enter the notion of a rooted graph. -/
theorem isRootedGraph_data {G : GaugeData (n + 1) P.M P.N} (D : GaugeWidth G) (h : ℝ) {k : ℕ}
    {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}
    (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    IsRootedGraph (G := D.data h) k τ l Γ ↔ IsRootedGraph (G := G) k τ l Γ := by
  refine forall_congr' fun β => imp_congr_right fun _ => imp_congr_left (forall_congr' fun g => ?_)
  rcases g with g | g <;> exact imp_congr Iff.rfl (exists_congr fun g' => by
    rcases g' with g' | g' <;> rfl)

variable {f g : ℝ → P.PairForm (n + 1)} {h : ℝ}

variable (V f h) in
/-- The sum of the graphs without fields. -/
def vacuumSeries : StateRing :=
  feynmanState V ((vacuumWidth f).data h) P.orientation P.boundaryOrientation []

variable (V f h) in
/-- The sum of the connected graphs without fields. -/
def connectedSeries : StateRing :=
  graphClassState V ((vacuumWidth f).data h) (IsRootedGraph (G := vacuumData P))
    ([] : List ((vacuumData P).variables ι).Point)

variable (V f h) in
/-- The graphs without fields converge. -/
def VacuumConverges : Prop :=
  ∀ (k : ℕ) (τ : Fin k → V.Monomial) Γ, IsGraph V ((vacuumWidth f).data h) τ [] Γ →
    IsConfigurationIntegrable P.orientation P.boundaryOrientation
      (graphIntegrand V ((vacuumWidth f).data h) τ [] Γ)

/-- **The vacuum series is the exponential of its connected graphs.** -/
theorem VacuumConverges.derivative_vacuumSeries (hf : VacuumConverges V f h) :
    PowerSeries.derivative _ (vacuumSeries V f h) =
      vacuumSeries V f h * PowerSeries.derivative _ (connectedSeries V f h) := by
  have h1 := derivative_feynmanState_nil (G := (vacuumWidth f).data h) (fun r => r.elim) hf
  have hC : graphClassState V ((vacuumWidth f).data h)
        (IsRootedGraph (G := (vacuumWidth f).data h)) =
      graphClassState V ((vacuumWidth f).data h) (IsRootedGraph (G := vacuumData P)) :=
    graphClassState_congr (C := IsRootedGraph (G := (vacuumWidth f).data h))
      (C' := fun k τ l Γ => IsRootedGraph (G := vacuumData P) k τ l Γ) fun k τ l Γ =>
        isRootedGraph_data (vacuumWidth f) h Γ
  rw [vacuumSeries, connectedSeries, h1, hC]

/-- Graphs converge for propagators that are smooth on two points. -/
theorem vacuumConverges_of_isSmoothOnTwoPoints (hf : IsSmoothOnTwoPoints P (f h)) :
    VacuumConverges V f h := by
  intro k τ Γ hΓ
  obtain ⟨L, ς, hL, heq⟩ := exists_graphIntegrand_eq (G := (vacuumWidth f).data h)
    (fun r => r.elim) (fun r => r.elim) Γ hΓ
  rw [funext fun x => funext fun y => funext fun w => heq x y w]
  exact isConfigurationIntegrable_regular (G := (vacuumWidth f).data h) rfl hf L hL ς

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) S]
  {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N} {es : P.M → ClusterLimit.Coord N} {t : P.M → ℝ}
  {ν : ClusterLimit.Coord N} {seam : S → P.M} {p : P.M → S} {W : Set P.M} {z : StateRing}

variable (V f A es t ν seam p W) in
/-- **Regularised propagators with a limit**: off the seam they tend to their value at width zero,
for which the graphs without fields converge. -/
structure IsVacuumFamily : Prop where
  /-- They are regularised near the seam. -/
  regularised : ∃ U ⊆ W, IsSeamHeight P (range seam) U t ∧ IsRegularisedFamily A es t ν seam p U f
  /-- The limit off the seam. -/
  limit : ∀ q : P.M × P.M, q.1 ∉ range seam → q.2 ∉ range seam →
    ∃ O ∈ 𝓝 q, ∀ᶠ h in 𝓝[>] 0, ∀ z ∈ O, f h z = f 0 z
  /-- They are smooth on two points. -/
  smooth : ∀ᶠ h in 𝓝[>] 0, IsSmoothOnTwoPoints P (f h)
  /-- The graphs without fields converge. -/
  converges : VacuumConverges V f 0

/-- **A generalised limit for one family serves every other.** -/
theorem IsVacuumFamily.isQuotientLimit [IsManifold (𝓡 (n + 1)) ∞ S]
    (hf : IsVacuumFamily V f A es t ν seam p W) (hg : IsVacuumFamily V g A es t ν seam p W)
    (hW : IsSeamHeight P (range seam) W t)
    (hfr : IsSeamFrame A es t ν W) (heW : ∀ x ∈ W, A.e x = es x + t x • ν) (hs₀ : ∀ x, A.s x = 0)
    (hgr : ∀ u v : ClusterLimit.Coord N, ‖u‖ = ‖v‖ → A.g u = A.g v)
    (hσ : ContMDiff (𝓡 (n + 1)) (𝓡∂ (n + 2)) ∞ seam)
    (hp : ContMDiffOn (𝓡∂ (n + 2)) (𝓡 (n + 1)) ∞ p W) (hes : ∀ x ∈ W, es x = es (seam (p x)))
    (hn : n = 1) (harity : ∀ t, V.arity t = 3)
    (hz : IsQuotientLimit (𝓝[>] 0) (vacuumSeries V f) (vacuumSeries V f 0) z) :
    IsQuotientLimit (𝓝[>] 0) (vacuumSeries V g) (vacuumSeries V g 0) z := by
  obtain ⟨U, hUW, hU, hfU⟩ := hf.regularised
  obtain ⟨U', hUW', hU', hgU'⟩ := hg.regularised
  have hfam := hgU'.haveCommonFamilies hfU hU' hU hW hUW' hUW hfr heW hs₀ hgr hσ hp hes
  refine hz.congr (r := connectedSeries V f) (r' := connectedSeries V g)
    (hf.smooth.mono fun h hh =>
      (vacuumConverges_of_isSmoothOnTwoPoints hh).derivative_vacuumSeries)
    (hg.smooth.mono fun h hh =>
      (vacuumConverges_of_isSmoothOnTwoPoints hh).derivative_vacuumSeries)
    hf.converges.derivative_vacuumSeries hg.converges.derivative_vacuumSeries
    (fun _ => constantCoeff_feynmanState_nil) (fun _ => constantCoeff_feynmanState_nil)
    constantCoeff_feynmanState_nil constantCoeff_feynmanState_nil
    (w := stateWindow V (vacuumData P) [])
    (fun h K e he => seriesCoefficient_feynmanState_eq_zero (G := (vacuumWidth f).data h) he)
    (fun h K e he => seriesCoefficient_feynmanState_eq_zero (G := (vacuumWidth g).data h) he)
    (fun h K e he => seriesCoefficient_graphClassState_eq_zero he _ _ _)
    (fun h K e he => seriesCoefficient_graphClassState_eq_zero he _ _ _)
    fun K e => tendsto_seriesCoefficient_graphClassState_sub (D := vacuumWidth g)
      (E := vacuumWidth f) (C := IsRootedGraph (G := vacuumData P)) K e fun τ Γ hΓ hroot =>
        tendsto_graphWeight_sub (D := vacuumWidth g) (E := vacuumWidth f) hW hfr heW rfl hn
          harity hg.limit hf.limit (hg.smooth.and hf.smooth) hfam hΓ hroot (hf.converges K τ Γ
            ((isGraph_withForms _ _ _).2 hΓ)) e

/-- The vacuum series of gauge data depends on their propagator alone. -/
theorem feynmanState_nil_eq {G : GaugeData (n + 1) P.M P.N} (hincl : G.incl = P.incl)
    (heta : G.eta = f h) :
    feynmanState V G P.orientation P.boundaryOrientation [] = vacuumSeries V f h :=
  feynmanState_eq_of_haveSameForms haveSameForms_nil hincl heta _ _

/-- Regularised propagators do not see the width zero. -/
theorem isRegularisedFamily_congr {U : Set P.M} (hf : IsRegularisedFamily A es t ν seam p U f)
    (h : g =ᶠ[𝓝[>] 0] f) : IsRegularisedFamily A es t ν seam p U g := by
  obtain ⟨χ, ψ, η, g', h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hf
  exact ⟨χ, ψ, η, g', h₁, h₂, h₃, h₄, h₅, (h.and h₆).mono fun _ h => h.1.trans h.2, h₇⟩

/-- **One constant for all regularisations at a seam**: it is a generalised limit of the quotients
of the vacuum series of gauge data by those at small widths, for all gauge data with regularised
propagators there. -/
theorem exists_seamFactor [IsManifold (𝓡 (n + 1)) ∞ S] (hfr : IsSeamFrame A es t ν W)
    (h0 : ∀ x ∈ W, t x = 0 ↔ x ∈ range seam) (heW : ∀ x ∈ W, A.e x = es x + t x • ν)
    (hs₀ : ∀ x, A.s x = 0) (hgr : ∀ u v : ClusterLimit.Coord N, ‖u‖ = ‖v‖ → A.g u = A.g v)
    (hσ : ContMDiff (𝓡 (n + 1)) (𝓡∂ (n + 2)) ∞ seam)
    (hp : ContMDiffOn (𝓡∂ (n + 2)) (𝓡 (n + 1)) ∞ p W) (hes : ∀ x ∈ W, es x = es (seam (p x)))
    (hn : n = 1) (harity : ∀ t, V.arity t = 3) :
    ∃ z : StateRing, PowerSeries.constantCoeff z = 1 ∧ HasOrderBound 0 z ∧
      ∀ {G : GaugeData (n + 1) P.M P.N} (D : GaugeWidth G) {U : Set P.M}, G.incl = P.incl →
        FeynmanStateConverges V G P.orientation P.boundaryOrientation → D.IsLimit (range seam) →
        U ⊆ W → IsSeamHeight P (range seam) U t → IsRegularisedFamily A es t ν seam p U D.eta →
        (∀ᶠ h in 𝓝[>] 0, IsSmoothOnTwoPoints P (D.eta h)) →
          IsQuotientLimit (𝓝[>] 0)
            (fun h => feynmanState V (D.data h) P.orientation P.boundaryOrientation [])
            (feynmanState V G P.orientation P.boundaryOrientation []) z := by
  have key : ∀ {G : GaugeData (n + 1) P.M P.N} (D : GaugeWidth G) {U : Set P.M}, G.incl = P.incl →
      FeynmanStateConverges V G P.orientation P.boundaryOrientation → D.IsLimit (range seam) →
      U ⊆ W → IsSeamHeight P (range seam) U t → IsRegularisedFamily A es t ν seam p U D.eta →
      (∀ᶠ h in 𝓝[>] 0, IsSmoothOnTwoPoints P (D.eta h)) →
        IsVacuumFamily V (update D.eta 0 G.eta) A es t ν seam p W := by
    intro G D U hincl hconv hlim hUW hU hreg hsm
    have he : ∀ᶠ h in 𝓝[>] (0 : ℝ), update D.eta 0 G.eta h = D.eta h :=
      eventually_mem_nhdsWithin.mono fun h hh => update_of_ne (ne_of_gt hh) _ _
    refine ⟨⟨U, hUW, hU, isRegularisedFamily_congr hreg he⟩, fun q h₁ h₂ => ?_,
      (hsm.and he).mono fun h hh => ?_, ?_⟩
    · obtain ⟨O, hO, h⟩ := hlim.eta q h₁ h₂
      exact ⟨O, hO, (h.and he).mono fun h hh z hz => by rw [hh.2, hh.1 z hz, update_self]⟩
    · rw [hh.2]
      exact hh.1
    · exact isConfigurationIntegrable_nil hincl.symm (update_self _ _ _) fun k τ => hconv k τ []
  have htransfer : ∀ {G : GaugeData (n + 1) P.M P.N} (D : GaugeWidth G) {z : StateRing},
      G.incl = P.incl → IsQuotientLimit (𝓝[>] 0) (vacuumSeries V (update D.eta 0 G.eta))
        (vacuumSeries V (update D.eta 0 G.eta) 0) z → IsQuotientLimit (𝓝[>] 0)
          (fun h => feynmanState V (D.data h) P.orientation P.boundaryOrientation [])
          (feynmanState V G P.orientation P.boundaryOrientation []) z := by
    intro G D z hincl h
    rw [feynmanState_nil_eq (f := update D.eta 0 G.eta) (h := 0) hincl (by rw [update_self])]
    exact h.congr_eventually (eventually_mem_nhdsWithin.mono fun h hh =>
      (feynmanState_nil_eq (G := D.data h) hincl (by rw [update_of_ne (ne_of_gt hh)])).symm)
  by_cases hex : ∃ f, IsVacuumFamily V f A es t ν seam p W
  · obtain ⟨f, hf⟩ := hex
    obtain ⟨U, hUW, hU, -⟩ := hf.regularised
    have hW : IsSeamHeight P (range seam) W t := ⟨hfr.isOpen, hU.isClosed, hU.subset.trans hUW,
      hfr.isInteriorPoint, hU.contMDiff, h0, hU.transverse⟩
    obtain ⟨z, hz, h1, hb⟩ := exists_isQuotientLimit_feynmanState (V := V)
      (G := (vacuumWidth f).data 0) ⟨f, fun _ r => r.elim, fun _ r => r.elim⟩
      fun t => (harity t).ge
    exact ⟨z, h1, hb, fun D _ hincl hconv hlim hUW hU hreg hsm => htransfer D hincl <|
      hf.isQuotientLimit (key D hincl hconv hlim hUW hU hreg hsm) hW hfr heW hs₀ hgr hσ hp hes hn
        harity hz⟩
  · exact ⟨1, map_one _, by simpa using hasOrderBound_algebraMap 1,
      fun D _ hincl hconv hlim hUW hU hreg hsm =>
        (hex ⟨_, key D hincl hconv hlim hUW hU hreg hsm⟩).elim⟩

end Factor

end StatementNotions.BVBFV

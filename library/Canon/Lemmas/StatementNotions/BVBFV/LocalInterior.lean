/-
The faces inside with the mark for localised changes without hidden faces.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.ClusterTimeSeries
import Canon.Lemmas.StatementNotions.BVBFV.MarkedLocal
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# The faces inside with the mark for localised changes

If the changes `η + d (f θ)` of a propagator of split Chern–Simons theory have no hidden faces for
any function `f` of the first point, then the clusters with `θ` on one edge and an external field
vanish in total: their sum `T` is a form at the point of collapse of degree less than the dimension
with `df ∧ T = 0` for all `f`.  So the faces inside with the mark are a constant times the state.

## Main results

* `StatementNotions.BVBFV.exists_differential_eq`: every covector is a differential.
* `StatementNotions.BVBFV.markedClusterTotal_eq_zero_of_local`: **the clusters with the mark.**
* `StatementNotions.BVBFV.markedInteriorSum_splitChernSimons_of_localised`: **the faces inside.**
-/

open Set Filter Function MeasureTheory Module
open scoped Manifold ContDiff Topology
open BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.Union

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

/-- **Every covector at a point is the differential** of a smooth function that vanishes there. -/
theorem exists_differential_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] (p : M)
    (a : E →L[ℝ] ℝ) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ f p = 0 ∧
      ∀ v : E, Manifold.differential I f p (fun _ => v) = a v := by
  obtain ⟨χ⟩ : Nonempty (SmoothBumpFunction I p) := inferInstance
  let g : M → ℝ := fun y => a (extChartAt I p y - extChartAt I p p)
  have hf : ContMDiff I 𝓘(ℝ) ∞ fun y => χ y • g y :=
    χ.contMDiff_smul ((a.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.comp_contMDiffOn
      contMDiffOn_extChartAt)
  refine ⟨fun y => χ y • g y, hf, by simp [g], fun v => ?_⟩
  have h1 := Manifold.differential_apply (hf.mdifferentiableAt (x := p) (by simp)) v
  have h2 : (fun y => χ y • g y) =ᶠ[𝓝 p] g := by
    filter_upwards [χ.eventuallyEq_one] with y hy
    simp [hy]
  have h3 : HasFDerivAt (fun z : E => a (z - extChartAt I p p)) a (extChartAt I p p) :=
    a.hasFDerivAt.comp _ ((hasFDerivAt_id _).sub_const _)
  have h4 := h3.hasMFDerivAt.comp p
    (mdifferentiableAt_extChartAt (I := I) (mem_chart_source _ p)).hasMFDerivAt
  have h5 : mfderiv I 𝓘(ℝ) (fun y => χ y • g y) p v =
      a (mfderiv I 𝓘(ℝ, E) (extChartAt I p) p v) :=
    congrArg (fun L : E →L[ℝ] ℝ => L v) (h4.congr_of_eventuallyEq h2).mfderiv
  rw [Manifold.mfderiv_extChartAt_eq_tangentCoordChange (mem_chart_source _ p)] at h5
  refine Eq.trans (congrArg _ (funext fun k => ?_))
    (h1.trans (h5.trans (congrArg a (tangentCoordChange_self (mem_extChartAt_source p)))))
  rw [Subsingleton.elim k 0]
  rfl

/-- The limit at an edge sees pairs of distinct points only. -/
theorem isClusterEdgeLimit_congr {n q : ℕ} {P : PolarisedManifold n} {η η' : P.PairForm q}
    {p : P.M} (hp : (𝓡∂ (n + 1)).IsInteriorPoint p)
    {α : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ}
    (h : IsClusterEdgeLimit η p α) (he : ∀ x : P.M × P.M, x.1 ≠ x.2 → η' x = η x) :
    IsClusterEdgeLimit η' p α := fun j ε u a b hab => by
  refine (h j ε u a b hab).congr' ?_
  filter_upwards [eventually_interiorPoints_ne hp hab] with t ht
  rw [he _ ht]

/-- The degree of a list of edges with a mark. -/
theorem degreeSum_map_markedList {W J : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n q : ℕ}
    {I : Bool × J → HomForm W} (hF : ∀ e, (I (false, e)).1 = n) (hH : ∀ e, (I (true, e)).1 = q) :
    ∀ (es : List J) (k : Fin es.length),
      degreeSum ((markedList es k).map I) + n = es.length * n + q
  | e :: es, ⟨0, _⟩ => by
    have h : degreeSum ((es.map (Prod.mk false)).map I) = es.length * n := by
      induction es with
      | nil => simp [degreeSum]
      | cons e es ih => simp_all [degreeSum, add_mul, add_comm]
    simp only [markedList, List.map_cons, List.set_cons_zero, degreeSum, List.length_cons, h]
    simp only [List.get_eq_getElem, List.getElem_cons_zero, hH]
    ring
  | e :: es, ⟨k + 1, hk⟩ => by
    have h := degreeSum_map_markedList hF hH es ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    simp only [markedList, List.map_cons, List.set_cons_succ, degreeSum, List.length_cons, hF]
    simp only [markedList] at h
    simp only [List.get_eq_getElem, List.getElem_cons_succ] at h ⊢
    linarith

variable {P : PolarisedManifold 2} {ι : Type} [Fintype ι] [DecidableEq ι]

section Clusters

variable {j r d : ℕ} {V : Interaction 2 P.M ι} {G : GaugeData 2 P.M P.N} {θ : P.PairForm 1}
  {p : P.M}
  {μ : EuclideanSpace ℝ (Fin (2 + 1)) →
    (EuclideanSpace ℝ (Fin (2 + 1)) × EuclideanSpace ℝ (Fin (2 + 1))) [⋀^Fin 1]→L[ℝ] ℝ}
  {α : EuclideanSpace ℝ (Fin (2 + 1)) →
    (EuclideanSpace ℝ (Fin (2 + 1)) × EuclideanSpace ℝ (Fin (2 + 1))) [⋀^Fin 2]→L[ℝ] ℝ}

omit [Fintype ι] [DecidableEq ι] in
/-- Clusters of cubic vertices with a mark and an external field have degree two at most. -/
theorem markedTotal_eq_zero_of_three_le (hd : 3 ≤ d) {es : List (Fin (j + 2) × Fin (j + 2))}
    (hes : 2 * es.length < 3 * (j + 2)) (v : Fin d → EuclideanSpace ℝ (Fin (2 + 1))) :
    markedTotal μ α [] es v = 0 := by
  have hval : ∀ (k : Fin es.length) ε u, markedValue μ α [] (markedList es k) v ε u = 0 :=
    fun k ε u => by
      have h := degreeSum_map_markedList (I := markedItemForm μ α ε u) (n := 2) (q := 1)
        (fun _ => rfl) (fun _ => rfl) es k
      exact wedgeValue_of_degreeSum_ne (by
        simp only [List.map_nil, List.nil_append]
        omega) _
  refine Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ ?_
  simp only [markedFace, hval, integral_zero, sub_zero]

/-- **Clusters with a mark and an external field** give nothing if the localised changes have no
hidden faces. -/
theorem markedClusterTotal_eq_zero_of_local (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hθ : IsSmoothOnTwoPoints P θ)
    (hμ : IsClusterEdgeLimit θ p μ) (hα : IsClusterEdgeLimit G.eta p α)
    (hp : (𝓡∂ (2 + 1)).IsInteriorPoint p) {c : V.Monomial → ℝ}
    (hc : ∀ t x, V.coeffAt t x =
      ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin (2 + 1))) (Fin 0) (c t)⟩)
    (harity : ∀ t, V.arity t ≤ 3) (hcme : V.SatisfiesCME) (hU : V.IsUnimodular)
    (h : LocalFacesVanish V G θ) (w : Fin r → ι ⊕ ι) (hr : r ≠ 0) (a : Fin d → Fin (2 + 1)) :
    markedClusterTotal V G μ α j w p
      (fun b => (EuclideanSpace.basisFun (Fin (2 + 1)) ℝ).toBasis (a b)) = 0 := by
  classical
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine markedClusterTotal_two_eq_zero rfl hincl heta hθ hμ hα hp w (fun τ Q hQ s => ?_)
      (Or.inr ⟨even_two, hcme, hU⟩) a
    have := two_mul_length_clusterEdges_add_le hQ s harity
    omega
  by_cases ha : Surjective a
  · have hd : 3 ≤ d := by simpa using Fintype.card_le_of_surjective a ha
    refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun Q hQ =>
      Finset.sum_eq_zero fun s _ => ?_
    have := two_mul_length_clusterEdges_add_le (Finset.mem_filter.1 hQ).2 s harity
    rw [markedTotal_constants hc, markedTotal_eq_zero_of_three_le hd (by omega)]
    simp [hbarMonomial_zero]
  obtain ⟨e, he⟩ : ∃ e, ∀ b, a b ≠ e := by simpa [Surjective] using ha
  obtain ⟨L, hlen, hw⟩ : ∃ (L : List (ι ⊕ ι)) (h : L.length = r), w = L.get ∘ Fin.cast h.symm :=
    ⟨List.ofFn w, List.length_ofFn, funext fun i => by simp⟩
  subst hlen
  obtain rfl : w = L.get := hw
  set v : Fin d → EuclideanSpace ℝ (Fin (2 + 1)) :=
    fun b => (EuclideanSpace.basisFun (Fin (2 + 1)) ℝ).toBasis (a b)
  set b₀ : EuclideanSpace ℝ (Fin (2 + 1)) := (EuclideanSpace.basisFun (Fin (2 + 1)) ℝ).toBasis e
  obtain ⟨f, hf, hfp, hfa⟩ := exists_differential_eq (𝓡∂ (2 + 1)) p (EuclideanSpace.proj e)
  obtain ⟨β, -, hβ⟩ := exists_clusterEdgeLimit
    (isSmoothOnTwoPointsIn_univ_iff.1 ((isSmoothOnTwoPointsIn_univ_iff.2 hθ).extDeriv isOpen_univ))
    hp
  have hzero : joiningSum V G c j L (edgesValue α (Fin.cons b₀ v)) = 0 := by
    obtain ⟨η, hη, hV⟩ := h (fun _ => 0) contMDiff_const
    have hlim : IsClusterEdgeLimit η p α := isClusterEdgeLimit_congr hp hα fun x hx => by
      rw [hη x hx, show (fun x => (0 : ℝ) • θ x) = (0 : ℝ) • θ from rfl, Manifold.extDeriv_smul,
        zero_smul, add_zero]
    rw [← joiningSum_withForms η G.chi G.chiDual,
      ← hiddenFaceTotal_eq_joiningSum (G := G.withForms η G.chi G.chiDual) hc hlim hj L _]
    exact (hiddenFaceTotal_boundaryData (G := G.withForms η G.chi G.chiDual) L p _).symm.trans
      (hV j L p hp _ _)
  obtain ⟨η, hη, hV⟩ := h f hf
  have hlim : IsClusterEdgeLimit η p
      (α + baseTimesEdge (Manifold.differential (𝓡∂ (2 + 1)) f p) μ) := by
    have h1 := isClusterEdgeLimit_extDeriv_smul hθ hf hp hμ hβ
    rw [hfp, zero_smul, zero_add] at h1
    exact isClusterEdgeLimit_congr hp (isClusterEdgeLimit_add hα h1) hη
  have htotal := (hiddenFaceTotal_boundaryData_of_limit (G := G) hc heta hθ hp hα hμ hlim hj L
    (Fin.cons b₀ v)).symm.trans (hV j L p hp _ _)
  rw [hzero, zero_sub, neg_eq_zero] at htotal
  have hone : ∀ es : List (Fin (j + 2) × Fin (j + 2)),
      markedTotal μ α [⟨1, Manifold.differential (𝓡∂ (2 + 1)) f p⟩] es (Fin.cons b₀ v) =
        -markedTotal μ α [] es v := fun es =>
    markedTotal_one_cons ((hfa b₀).trans (by simp [b₀])) (fun i => (hfa (v i)).trans (by
      simp [v, (he i).symm])) es
  simp only [hone] at htotal
  have hneg := joiningSum_add_sum (V := V) (G := G) (c := c) (j := j) (w := L) (T := Unit)
    (fun es => -markedTotal μ α [] es v) (fun _ => -2) fun _ es => -markedTotal μ α [] es v
  rw [markedClusterTotal_eq_joiningSum hc]
  refine (congrArg (joiningSum V G c j L) (funext fun es => ?_)).trans (hneg.trans ?_)
  · simp only [Finset.univ_unique, Finset.sum_singleton]
    ring
  · simp [htotal]

end Clusters

/-- **The faces inside with the mark in split Chern–Simons theory** for a change all of whose
localised versions have no hidden faces. -/
theorem markedInteriorSum_splitChernSimons_of_localised {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (B : LinearMap.BilinForm ℝ 𝔤) (e : Basis (ι ⊕ ι) ℝ 𝔤)
    (hcme : (Interaction.splitChernSimons P.M B e).SatisfiesCME)
    (hU : (Interaction.splitChernSimons P.M B e).IsUnimodular) {G : GaugeData 2 P.M P.N}
    (hG : IsStokesGaugeData P G) {θ : P.PairForm 1} (hθ : IsSmoothOnTwoPoints P θ)
    (h : LocalFacesVanish (Interaction.splitChernSimons P.M B e) G θ) (K : ℕ)
    (l : List (G.variables ι).Point) :
    markedInteriorSum (Interaction.splitChernSimons P.M B e) G θ K l =
      PowerSeries.coeff K (closedClusterSeries (Interaction.splitChernSimons P.M B e) G θ *
        feynmanState (Interaction.splitChernSimons P.M B e) G P.orientation
          P.boundaryOrientation l) := by
  classical
  refine markedInteriorSum_eq_coeff_mul hG hθ rfl K l fun S => ?_
  refine Eq.trans (Finset.sum_congr rfl fun τ _ => Finset.sum_congr (by congr!) fun _ _ => rfl)
    (sum_markedFaceValue_eq_zero_of_clusters (allowClosed := False) hG hθ rfl
      (fun p hp => ?_) K l S)
  obtain ⟨μ, -, hμ⟩ := exists_clusterEdgeLimit hθ hp
  obtain ⟨α, -, hα⟩ := exists_clusterEdgeLimit hG.smooth_eta hp
  exact ⟨μ, α, hμ, hα, fun j r w d a hr => markedClusterTotal_eq_zero_of_local hG.incl_eq
    hG.smooth_eta hθ hμ hα hp (fun _ _ => rfl) (fun _ => le_rfl) hcme hU h w (fun h => hr h) a⟩

end StatementNotions.BVBFV

/-
The graphs with a form on one edge depend continuously on that form.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.EdgeDerivative

/-!
# The variation of the propagator is continuous

A continuous function bounded by `b` multiplies the integral of an absolutely integrable form
over configurations by at most `b` times a constant.  Hence, if a smooth form on one edge changes
by a combination of fixed smooth forms with small continuous coefficients, the sum over the graphs
and their edges changes little.

## Main definitions

* `QuantisationTheory.BVBFV.edgeVariation`: the sum over graphs and edges with a form on the edge.

## Main results

* `QuantisationTheory.BVBFV.exists_norm_configurationIntegral_mul_le`
* `QuantisationTheory.BVBFV.isConfigurationIntegrable_edgeFormTerm`
* `QuantisationTheory.BVBFV.hasDerivAt_edgeVariation`
* `QuantisationTheory.BVBFV.tendsto_edgeVariation`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Topology
open Manifold MeasureTheory Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

section Estimate

variable {n k m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}
  {F : (Fin k → M) → (Fin m → N) →
    (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ}

/-- **A continuous bounded factor** keeps integrability, and the integral is at most the bound
times a constant of the form. -/
theorem exists_norm_configurationIntegral_mul_le (hF : IsConfigurationIntegrable oM oN F) :
    ∃ C : ℝ, ∀ g : (Fin k → M) → (Fin m → N) → ℝ, Continuous (fun p : (Fin k → M) × (Fin m → N) =>
        g p.1 p.2) → ∀ b : ℝ, (∀ x y, |g x y| ≤ b) →
      IsConfigurationIntegrable oM oN (fun x y w => (g x y : ℂ) * F x y w) ∧
        ‖configurationIntegral oM oN (fun x y w => (g x y : ℂ) * F x y w)‖ ≤ b * C := by
  obtain ⟨S, hS, -⟩ := exists_finset_partitionWeight n k m M N
  have hF' : ∀ (c : Fin k → M) (e : Fin m → N),
      IntegrableOn (configurationIntegrand oM oN F c e) (configurationTarget c e) := hF.2
  refine ⟨∑ ce ∈ S, ∫ u in configurationTarget ce.1 ce.2,
    ‖configurationIntegrand oM oN F ce.1 ce.2 u‖, fun g hg b hb => ?_⟩
  have hlin : ∀ (c : Fin k → M) (e : Fin m → N),
      configurationIntegrand oM oN (fun x y w => (g x y : ℂ) * F x y w) c e = fun u =>
        (g (configurationBulkPoint (n := n) c u) (configurationBoundaryPoint (n := n) e u) : ℂ) *
          configurationIntegrand oM oN F c e u := fun c e => funext fun u => mul_left_comm _ _ _
  have hbound : ∀ (c : Fin k → M) (e : Fin m → N) u,
      ‖((g (configurationBulkPoint (n := n) c u) (configurationBoundaryPoint (n := n) e u) : ℝ) :
          ℂ)‖ ≤ b :=
    fun c e u => by rw [Complex.norm_real]; exact hb _ _
  have hcont : ∀ (c : Fin k → M) (e : Fin m → N), ContinuousOn
      (fun u => ((g (configurationBulkPoint (n := n) c u) (configurationBoundaryPoint (n := n) e u)
          :
        ℝ) : ℂ))
      (configurationTarget c e) := fun c e => by
    refine Complex.continuous_ofReal.comp_continuousOn (hg.comp_continuousOn
      (f := fun u => (configurationBulkPoint (n := n) c u, configurationBoundaryPoint (n := n) e u))
      ?_)
    refine ContinuousOn.prodMk (continuousOn_pi.2 fun v => ?_) (continuousOn_pi.2 fun v => ?_)
    · exact (continuousOn_extChartAt_symm (c v)).comp
        ((continuous_apply v).comp continuous_fst).continuousOn fun u hu => hu.1 v
    · exact (continuousOn_extChartAt_symm (e v)).comp
        ((continuous_apply v).comp continuous_snd).continuousOn fun u hu => hu.2.1 v
  have hint : IsConfigurationIntegrable oM oN (fun x y w => (g x y : ℂ) * F x y w) := by
    constructor
    · intro x y hx hy hv
      obtain ⟨Ω, hΩ⟩ := hF.1 x y hx hy hv
      refine ⟨(g x y : ℂ) • Ω, fun w => ?_⟩
      show (g x y : ℂ) * F x y w = (g x y : ℂ) * Ω w
      rw [hΩ w]
    · intro c e
      rw [hlin]
      exact (hF' c e).bdd_mul ((hcont c e).aestronglyMeasurable measurableSet_target)
        (Eventually.of_forall (hbound c e))
  refine ⟨hint, ?_⟩
  rw [configurationIntegral, if_pos hint,
    finsum_eq_sum_of_support_subset _ (s := S) fun ce hce => by
    by_contra h
    refine hce (setIntegral_eq_zero_of_forall_eq_zero fun u _ => ?_)
    rw [configurationIntegrand_eq_chartCoefficient]
    simp [chartCoefficient, hS ce h]]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ce _ => ?_
  rw [hlin, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hF' _ _).norm.const_mul b) (Eventually.of_forall fun u => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hbound _ _ u) (norm_nonneg _)

end Estimate

variable {n : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N} {ι : Type}
  {V : Interaction n P.M ι} {k : ℕ} {τ : Fin k → V.Monomial}
  {l : List (G.variables ι).Point} {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
  {μ : P.PairForm n}

/-- The graphs with a smooth form on one edge are absolutely integrable. -/
theorem isConfigurationIntegrable_edgeFormTerm (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hchi : ∀ r, IsSmoothForm (𝓡∂ (n + 1)) (G.chi r))
    (hchiDual : ∀ r, IsSmoothForm (𝓡∂ (n + 1)) (G.chiDual r)) (hμ : IsSmoothOnTwoPoints P μ)
    (hΓ : IsGraph V G τ l Γ) {i : Fin (graphSlots V G τ l Γ).length} (hi : i ∈ edgeSlotSet Γ) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation (edgeFormTerm μ Γ i) := by
  set D := segmentPath G μ
  have hD : D.IsSmooth := by
    refine ⟨fun i => ?_, fun i r => ?_, fun i r => ?_⟩ <;> fin_cases i
    exacts [heta, hμ, hchi r, isSmoothForm_zero, hchiDual r, isSmoothForm_zero]
  classical
  obtain ⟨g, g', hget, hg⟩ := (Finset.mem_filter.1 hi).2
  have hreg : ∀ F ∈ ((graphSlots V G τ l Γ).map (D.slotFactor Γ)).set i
      (D.derivative.slotFactor Γ ((graphSlots V G τ l Γ).get i)), F.IsRegular := fun F hF => by
    rcases List.mem_or_eq_of_mem_set hF with h | rfl
    · obtain ⟨s, -, rfl⟩ := List.mem_map.1 h
      exact GaugeFormPath.isRegular_slotFactor hD hΓ s
    · exact GaugeFormPath.isRegular_slotFactor (D := D.derivative)
        ⟨hD.eta, hD.chi, hD.chiDual⟩ hΓ _
  refine Eq.mp (congrArg _ (funext fun x => funext fun y => funext fun w => ?_))
    ((isConfigurationIntegrable_polynomialProduct hincl heta hreg 0).mul_left
      (((graphSign Γ : ℤˣ) : ℤ) : ℂ))
  refine congrArg (fun L : List (HomForm (ConfigurationVector n k (boundaryCount G l))) =>
    (((graphSign Γ : ℤˣ) : ℤ) : ℂ) * (wedgeValue L w : ℂ)) ?_
  rw [List.map_set, List.map_map]
  have e0 := segmentPath_forms (G := G) (μ := μ) 0
  simp only [Prod.mk.injEq, zero_smul, add_zero] at e0
  obtain ⟨a₁, a₂, a₃⟩ := e0
  have e1 := segmentPath_derivative_forms (G := G) (μ := μ)
  simp only [Prod.mk.injEq] at e1
  obtain ⟨b₁, b₂, b₃⟩ := e1
  refine congrArg₂ (fun L a => List.set L i.1 a) (List.map_congr_left fun s _ =>
    (GaugeFormPath.hom_slotFactor D hΓ 0 x y s).trans
      congr(slotHom (G := G.withForms $a₁ $a₂ $a₃) Γ x y s)) ?_
  refine (GaugeFormPath.hom_slotFactor D.derivative hΓ 0 x y _).trans ?_
  refine (congr(slotHom (G := G.withForms $b₁ $b₂ $b₃) Γ x y
    ((graphSlots V G τ l Γ).get i))).trans ?_
  rw [hget]
  show (⟨_, insertionFormAt (G := G.withForms μ (fun _ => 0) fun _ => 0) x y g (Γ g)⟩ : HomForm _) =
    ⟨_, insertionFormAt (G := G.withForms μ G.chi G.chiDual) x y g (Γ g)⟩
  rw [hg]
  rcases g with q | q <;> rcases g' with q' | q' <;> rfl

/-- The graph with a combination of forms on an edge is the combination of the graphs. -/
theorem edgeFormTerm_eq_sum {S : Type} [Fintype S] {c : S → P.M × P.M → ℝ} {θ : S → P.PairForm n}
    (hμ : ∀ p, μ p = ∑ s, c s p • θ s p) {g g' : HalfEdge V G τ l}
    {i : Fin (graphSlots V G τ l Γ).length} (hi : (graphSlots V G τ l Γ).get i = Sum.inr g)
    (hg : Γ g = Sum.inl g') (x : Fin k → P.M) (y : Fin (boundaryCount G l) → P.N)
    (w : Fin (k * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n k (boundaryCount G l)) :
    edgeFormTerm μ Γ i x y w =
      ∑ s, (c s (g.point x y, g'.point x y) : ℂ) * edgeFormTerm (θ s) Γ i x y w := by
  set A : P.PairForm n → ConfigurationVector n k (boundaryCount G l) [⋀^Fin n]→L[ℝ] ℝ := fun ν =>
    (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ
      from ν (g.point x y, g'.point x y)).compContinuousLinearMap
        ((g.pointDeriv y).prod (g'.pointDeriv y))
  have hA : ∀ ν, slotHom (G := G.withForms ν G.chi G.chiDual) Γ x y
      ((graphSlots V G τ l Γ).get i) = ⟨n, A ν⟩ := fun ν => by
    rw [hi]
    show (⟨_, insertionFormAt (G := G.withForms ν G.chi G.chiDual) x y g (Γ g)⟩ : HomForm _) = _
    rw [hg]
    rcases g with q | q <;> rcases g' with q' | q' <;> rfl
  have hsum : A μ = ∑ s, c s (g.point x y, g'.point x y) • A (θ s) :=
    ContinuousAlternatingMap.ext fun u => by
      simp only [A, hμ]
      refine (ContinuousAlternatingMap.sum_apply _ _).trans ?_
      refine Eq.trans ?_ (ContinuousAlternatingMap.sum_apply _ _).symm
      rfl
  set pre := ((graphSlots V G τ l Γ).map (slotHom Γ x y)).take i.1
  set post := ((graphSlots V G τ l Γ).map (slotHom Γ x y)).drop (i.1 + 1)
  have hset : ∀ a : HomForm (ConfigurationVector n k (boundaryCount G l)),
      ((graphSlots V G τ l Γ).map (slotHom Γ x y)).set i.1 a = pre ++ a :: post := fun a =>
    List.set_eq_take_append_cons_drop.trans (if_pos (by simp))
  have hterm : ∀ ν, edgeFormTerm ν Γ i x y w =
      (((graphSign Γ : ℤˣ) : ℤ) : ℂ) * (wedgeValue (pre ++ ⟨n, A ν⟩ :: post) w : ℂ) := fun ν =>
    congrArg (fun T : List (HomForm (ConfigurationVector n k (boundaryCount G l))) =>
      (((graphSign Γ : ℤˣ) : ℤ) : ℂ) * (wedgeValue T w : ℂ))
      ((congrArg (((graphSlots V G τ l Γ).map (slotHom Γ x y)).set i.1) (hA ν)).trans (hset _))
  rw [hterm, hsum, wedgeValue_sum, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hterm, wedgeValue_smul, Complex.ofReal_mul]
  exact mul_left_comm _ _ _

/-- The position of an insertion depends continuously on the configuration. -/
theorem continuous_halfEdge_point (hincl : G.incl = P.incl) (g : HalfEdge V G τ l) :
    Continuous fun p : (Fin k → P.M) × (Fin (boundaryCount G l) → P.N) => g.point p.1 p.2 := by
  rcases g with q | q
  · exact (continuous_apply q.1).comp continuous_fst
  · show Continuous fun p : (Fin k → P.M) × (Fin (boundaryCount G l) → P.N) => G.incl (p.2 q.1)
    rw [hincl]
    exact P.smooth_incl.continuous.comp ((continuous_apply q.1).comp continuous_snd)

open scoped Classical in
/-- The sum over the graphs and their edges of the graphs with `μ` on the edge. -/
def edgeVariation (V : Interaction n P.M ι) (G : GaugeData n P.M P.N) (μ : P.PairForm n) (K : ℕ)
    (l : List (G.variables ι).Point) :
    LaurentPolynomial ℂ :=
  (K.factorial : ℂ)⁻¹ • ∑ τ : Fin K → V.Monomial,
    ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
      hbarMonomial (graphConstant Γ * ∑ i ∈ edgeSlotSet Γ,
        configurationIntegral P.orientation P.boundaryOrientation (edgeFormTerm μ Γ i))
        (graphExponent Γ)

variable (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta)
  (hchi : ∀ r, IsSmoothForm (𝓡∂ (n + 1)) (G.chi r))
  (hchiDual : ∀ r, IsSmoothForm (𝓡∂ (n + 1)) (G.chiDual r))

include hincl heta hchi hchiDual

/-- It is the velocity of the coefficients of the state when `μ` is added to the propagator. -/
theorem hasDerivAt_edgeVariation (hμ : IsSmoothOnTwoPoints P μ) (K : ℕ) (e : ℤ)
    (l : List (G.variables ι).Point) :
    HasDerivAt (fun s : ℝ => seriesCoefficient K e
        (feynmanState V (G.withForms (G.eta + s • μ) G.chi G.chiDual) P.orientation
          P.boundaryOrientation l))
      ((edgeVariation V G μ K l).coeff e) 0 :=
  hasDerivAt_seriesCoefficient_feynmanState hincl heta hchi hchiDual hμ K e l

/-- **The variation is continuous**: if forms differ from a smooth one by combinations of fixed
smooth forms with continuous coefficients tending to zero uniformly, their variations converge. -/
theorem tendsto_edgeVariation (hμ : IsSmoothOnTwoPoints P μ) {S : Type} [Fintype S]
    {θ : S → P.PairForm n} (hθ : ∀ s, IsSmoothOnTwoPoints P (θ s))
    {ν : ℕ → P.PairForm n} {c : ℕ → S → P.M × P.M → ℝ} {b : ℕ → ℝ}
    (hν : ∀ N p, ν N p = μ p + ∑ s, c N s p • θ s p) (hc : ∀ N s, Continuous (c N s))
    (hb : ∀ N s p, |c N s p| ≤ b N) (hlim : Tendsto b atTop (𝓝 0)) (K : ℕ) (e : ℤ)
    (l : List (G.variables ι).Point) :
    Tendsto (fun N => (edgeVariation V G (ν N) K l).coeff e) atTop
      (𝓝 ((edgeVariation V G μ K l).coeff e)) := by
  classical
  have hterm : ∀ (τ : Fin K → V.Monomial) (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length),
      IsGraph V G τ l Γ → ∀ i ∈ edgeSlotSet Γ,
      Tendsto (fun N => configurationIntegral P.orientation P.boundaryOrientation
          (edgeFormTerm (ν N) Γ i)) atTop
        (𝓝 (configurationIntegral P.orientation P.boundaryOrientation (edgeFormTerm μ Γ i))) := by
    intro τ Γ hΓ i hi
    obtain ⟨g, g', hget, hg⟩ := (Finset.mem_filter.1 hi).2
    have hint := fun {ρ : P.PairForm n} (h : IsSmoothOnTwoPoints P ρ) =>
      isConfigurationIntegrable_edgeFormTerm hincl heta hchi hchiDual h hΓ hi
    choose C hC using fun s => exists_norm_configurationIntegral_mul_le (hint (hθ s))
    set cg : ℕ → S → (Fin K → P.M) → (Fin (boundaryCount G l) → P.N) → ℝ :=
      fun N s x y => c N s (g.point x y, g'.point x y)
    have hcg := fun N s => hC s (cg N s) ((hc N s).comp
      ((continuous_halfEdge_point hincl g).prodMk (continuous_halfEdge_point hincl g')))
      (b N) fun x y => hb N s _
    set H : ℕ → Option S → (Fin K → P.M) → (Fin (boundaryCount G l) → P.N) →
        (Fin (K * (n + 1) + boundaryCount G l * n) →
          ConfigurationVector n K (boundaryCount G l)) → ℂ :=
      fun N o => o.elim (edgeFormTerm μ Γ i) fun s x y w =>
        (cg N s x y : ℂ) * edgeFormTerm (θ s) Γ i x y w
    have hsum : ∀ N, configurationIntegral P.orientation P.boundaryOrientation
        (edgeFormTerm (ν N) Γ i) =
        configurationIntegral P.orientation P.boundaryOrientation (edgeFormTerm μ Γ i) +
          ∑ s, configurationIntegral P.orientation P.boundaryOrientation
            fun x y w => (cg N s x y : ℂ) * edgeFormTerm (θ s) Γ i x y w := fun N => by
      refine Eq.trans ?_ ((configurationIntegral_finsetSum (oM := P.orientation)
        (oN := P.boundaryOrientation) Finset.univ (H N) fun o _ => ?_).2.trans
          (Fintype.sum_option _))
      · refine congrArg _ (funext fun x => funext fun y => funext fun w => ?_)
        refine (edgeFormTerm_eq_sum (S := Option S)
          (c := fun o p => o.elim 1 fun s => c N s p) (θ := fun o => o.elim μ θ)
          (fun p => ?_) hget hg x y w).trans (Finset.sum_congr rfl fun o _ => ?_)
        · rw [hν, Fintype.sum_option]
          simp
        · rcases o with _ | s
          · simp [H]
          · rfl
      · rcases o with _ | s
        · exact hint hμ
        · exact (hcg N s).1
    simp only [hsum]
    have hz : ∀ s, Tendsto (fun N => configurationIntegral P.orientation P.boundaryOrientation
        fun x y w => (cg N s x y : ℂ) * edgeFormTerm (θ s) Γ i x y w) atTop (𝓝 0) := fun s =>
      squeeze_zero_norm (fun N => (hcg N s).2) (by simpa using hlim.mul_const (C s))
    simpa using tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun s _ => hz s)
  have hcoeff : ∀ (ρ : P.PairForm n), (edgeVariation V G ρ K l).coeff e =
      (K.factorial : ℂ)⁻¹ * ∑ τ : Fin K → V.Monomial,
        ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
          (graphConstant Γ * ∑ i ∈ edgeSlotSet Γ,
            configurationIntegral P.orientation P.boundaryOrientation (edgeFormTerm ρ Γ i)) *
            (hbarMonomial 1 (graphExponent Γ)).coeff e := fun ρ => by
    simp only [edgeVariation, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_sum,
      Finsupp.smul_apply, Finsupp.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun Γ _ => ?_)
    conv_lhs => rw [← mul_one (graphConstant Γ * _), ← smul_hbarMonomial]
    rfl
  simp only [hcoeff]
  refine (tendsto_finsetSum _ fun τ _ => tendsto_finsetSum _ fun Γ hΓ => ?_).const_mul _
  exact ((tendsto_finsetSum _ fun i hi => hterm τ Γ (Finset.mem_filter.1 hΓ).2 i hi).const_mul
    _).mul_const _

end QuantisationTheory.BVBFV

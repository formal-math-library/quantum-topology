/-
On a closed manifold the smooth forms with a pointwise closed condition form a Baire space.
-/
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Complete
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.SmoothFormTopology.ChartChange
import Canon.Manifold.SmoothFormTopology

/-!
# Completeness of the smooth topology on forms

On a compact manifold without boundary finitely many charts, each on a closed ball of
coordinates, determine the smooth topology on the smooth forms, and a sequence that is Cauchy
there converges to a smooth form.  So the smooth forms satisfying a condition that passes to
pointwise limits, for instance self-duality, form a first countable Baire space.

## Main results

* `Manifold.SmoothForms.tendsto_nhds_of_cover`: convergence is tested on finitely many balls.
* `Manifold.SmoothForms.exists_limit_of_cauchy`: completeness.
* `Manifold.SmoothForms.baireSpace_subtype`: the Baire property and first countability.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace Manifold.SmoothForms

open FloerAnalysis.PathSpace (change changeDomain)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- The derivative of order `j` of a form read in the chart at `x₀`. -/
abbrev chartDeriv (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V) (x₀ : X) (j : ℕ) :
    E → ContinuousMultilinearMap ℝ (fun _ : Fin j => E) (E [⋀^Fin k]→L[ℝ] V) :=
  iteratedFDerivWithin ℝ j (formInChartB 𝓘(ℝ, E) x₀ η) (extChartAt 𝓘(ℝ, E) x₀).target

/-- Convergence of forms is uniform convergence of all derivatives on compact sets. -/
theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι}
    {F : ι → (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V}
    {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V} :
    Tendsto F l (@nhds _ (smoothFormTopology 𝓘(ℝ, E) X V k) η) ↔
      ∀ (x₀ : X) (j : ℕ) (K : Set E), IsCompact K → K ⊆ (extChartAt 𝓘(ℝ, E) x₀).target →
        TendstoUniformlyOn (fun i => chartDeriv (F i) x₀ j) (chartDeriv η x₀ j) l K := by
  simp only [nhds_iInf, nhds_induced, Filter.tendsto_iInf, Filter.tendsto_comap_iff]
  refine forall₂_congr fun x₀ j => ?_
  rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn]
  exact ⟨fun h K hK hKs => h K ⟨hK, hKs⟩, fun h K hK => h K hK.1 hK.2⟩

/-- A form read in the preferred chart at a point has there the value of the form. -/
theorem formInChartB_self (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V) (x : X) :
    formInChartB 𝓘(ℝ, E) x η (extChartAt 𝓘(ℝ, E) x x) = (show E [⋀^Fin k]→L[ℝ] V from η x) := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [formInChart_apply, extChartAt_to_inv]
  refine congrArg (η x) (funext fun i => ?_)
  exact tangentCoordChange_self (mem_extChartAt_source x)

/-- Uniform convergence of derivatives of order `j` in terms of their distances. -/
theorem tendstoUniformlyOn_deriv_iff {ι : Type*} {j : ℕ}
    {F : ι → E → ContinuousMultilinearMap ℝ (fun _ : Fin j => E) (E [⋀^Fin k]→L[ℝ] V)}
    {f : E → ContinuousMultilinearMap ℝ (fun _ : Fin j => E) (E [⋀^Fin k]→L[ℝ] V)}
    {l : Filter ι} {K : Set E} :
    TendstoUniformlyOn F f l K ↔ ∀ ε > 0, ∀ᶠ i in l, ∀ p ∈ K, dist (f p) (F i p) < ε :=
  Metric.tendstoUniformlyOn_iff
    (α := ContinuousMultilinearMap ℝ (fun _ : Fin j => E) (E [⋀^Fin k]→L[ℝ] V))

/-- Uniform Cauchy sequences of derivatives of order `j` in terms of their distances. -/
theorem uniformCauchySeqOn_deriv_iff {j : ℕ}
    {F : ℕ → E → ContinuousMultilinearMap ℝ (fun _ : Fin j => E) (E [⋀^Fin k]→L[ℝ] V)}
    {K : Set E} :
    UniformCauchySeqOn F atTop K ↔
      ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ p ∈ K, dist (F m p) (F n p) < ε :=
  Metric.uniformCauchySeqOn_iff
    (α := ContinuousMultilinearMap ℝ (fun _ : Fin j => E) (E [⋀^Fin k]→L[ℝ] V))

/-- If two families of smooth forms come together on finitely many coordinate balls, they do so
on every compact set of every chart. -/
theorem eventually_dist_lt_of_cover [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    {t : Finset X} {r : X → ℝ}
    (hcov : ∀ z : X, ∃ x ∈ t, z ∈ (extChartAt 𝓘(ℝ, E) x).source ∧
      extChartAt 𝓘(ℝ, E) x z ∈ ball (extChartAt 𝓘(ℝ, E) x x) (r x))
    {ι : Type*} {l : Filter ι} {F F' : ι → (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V}
    (hF : ∀ i, IsSmoothForm 𝓘(ℝ, E) (F i)) (hF' : ∀ i, IsSmoothForm 𝓘(ℝ, E) (F' i))
    (h : ∀ x ∈ t, ∀ j : ℕ, ∀ ε > 0, ∀ᶠ i in l,
      ∀ p ∈ closedBall (extChartAt 𝓘(ℝ, E) x x) (r x),
        dist (chartDeriv (F i) x j p) (chartDeriv (F' i) x j p) < ε)
    (x₁ : X) (j : ℕ) {K : Set E} (hK : IsCompact K) (hKs : K ⊆ (extChartAt 𝓘(ℝ, E) x₁).target)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ p ∈ K, dist (chartDeriv (F i) x₁ j p) (chartDeriv (F' i) x₁ j p) < ε := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  refine hK.induction_on (p := fun s => ∀ᶠ i in l, ∀ p ∈ s,
    dist (chartDeriv (F i) x₁ j p) (chartDeriv (F' i) x₁ j p) < ε)
    (by simp) (fun s s' hs h' => h'.mono fun i hi p hp => hi p (hs hp))
    (fun s s' hs hs' => (hs.and hs').mono fun i hi p hp => hp.elim (hi.1 p) (hi.2 p))
    fun p hp => ?_
  obtain ⟨x, hxt, hxs, hxb⟩ := hcov ((extChartAt 𝓘(ℝ, E) x₁).symm p)
  have hW : changeDomain E x₁ x ∩
      change x₁ x ⁻¹' ball (extChartAt 𝓘(ℝ, E) x x) (r x) ∈ 𝓝 p :=
    ((FloerAnalysis.PathSpace.contDiffOn_change x₁ x).continuousOn.isOpen_inter_preimage
      (FloerAnalysis.PathSpace.isOpen_changeDomain x₁ x) isOpen_ball).mem_nhds
        ⟨⟨hKs hp, hxs⟩, hxb⟩
  obtain ⟨ρ, hρ, hρW⟩ := nhds_basis_closedBall.mem_iff.1 hW
  obtain ⟨C, hC, hb⟩ := exists_bound_formInChart_change (V := V) (k := k) x₁ x
    (isCompact_closedBall p ρ) (fun y hy => (hρW hy).1) j
  refine ⟨closedBall p ρ, nhdsWithin_le_nhds (closedBall_mem_nhds p hρ), ?_⟩
  have hsmall : C * (ε / (C + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  filter_upwards [(Finset.range (j + 1)).eventually_all.2
    fun i _ => h x hxt i (ε / (C + 1)) (by positivity)] with i hi q hq
  exact (hb _ _ (hF i) (hF' i) q hq _ fun m hm => (hi m (Finset.mem_range.2 (by omega))
    (change x₁ x q) (ball_subset_closedBall (hρW hq).2)).le).trans_lt hsmall

/-- Convergence of smooth forms is tested on finitely many coordinate balls. -/
theorem tendsto_nhds_of_cover [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    {t : Finset X} {r : X → ℝ}
    (hcov : ∀ z : X, ∃ x ∈ t, z ∈ (extChartAt 𝓘(ℝ, E) x).source ∧
      extChartAt 𝓘(ℝ, E) x z ∈ ball (extChartAt 𝓘(ℝ, E) x x) (r x))
    {ι : Type*} {l : Filter ι} {F : ι → (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V}
    {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V}
    (hF : ∀ i, IsSmoothForm 𝓘(ℝ, E) (F i)) (hη : IsSmoothForm 𝓘(ℝ, E) η)
    (h : ∀ x ∈ t, ∀ j : ℕ, TendstoUniformlyOn (fun i => chartDeriv (F i) x j) (chartDeriv η x j)
      l (closedBall (extChartAt 𝓘(ℝ, E) x x) (r x))) :
    Tendsto F l (@nhds _ (smoothFormTopology 𝓘(ℝ, E) X V k) η) := by
  refine tendsto_nhds_iff.2 fun x₁ j K hK hKs => tendstoUniformlyOn_deriv_iff.2 fun ε hε => ?_
  exact eventually_dist_lt_of_cover hcov (fun _ => hη) hF
    (fun x hx i => tendstoUniformlyOn_deriv_iff.1 (h x hx i)) x₁ j hK hKs hε

/-- **Completeness.**  A sequence of smooth forms that is uniformly Cauchy with all derivatives
on finitely many coordinate balls converges to a smooth form, also at every point. -/
theorem exists_limit_of_cauchy [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    {t : Finset X} {r : X → ℝ}
    (hcov : ∀ z : X, ∃ x ∈ t, z ∈ (extChartAt 𝓘(ℝ, E) x).source ∧
      extChartAt 𝓘(ℝ, E) x z ∈ ball (extChartAt 𝓘(ℝ, E) x x) (r x))
    {F : ℕ → (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V}
    (hF : ∀ n, IsSmoothForm 𝓘(ℝ, E) (F n))
    (h : ∀ x ∈ t, ∀ j : ℕ, UniformCauchySeqOn (fun n => chartDeriv (F n) x j) atTop
      (closedBall (extChartAt 𝓘(ℝ, E) x x) (r x))) :
    ∃ η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V, IsSmoothForm 𝓘(ℝ, E) η ∧
      Tendsto F atTop (@nhds _ (smoothFormTopology 𝓘(ℝ, E) X V k) η) ∧
      ∀ x, Tendsto (fun n => (show E [⋀^Fin k]→L[ℝ] V from F n x)) atTop
        (𝓝 (show E [⋀^Fin k]→L[ℝ] V from η x)) := by
  classical
  have hproper : ProperSpace E := FiniteDimensional.proper_real E
  have : FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) V) :=
    FloerAnalysis.SmoothAscoli.finiteDimensional_cmm k
  have hfd : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] V) := FiniteDimensional.of_injective
    (ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := E) (F := V)
      (ι := Fin k)).toLinearMap ContinuousAlternatingMap.toContinuousMultilinearMap_injective
  have : CompleteSpace (E [⋀^Fin k]→L[ℝ] V) := FiniteDimensional.complete ℝ _
  have hC : ∀ (x₀ : X) (j : ℕ) (K : Set E), IsCompact K → K ⊆ (extChartAt 𝓘(ℝ, E) x₀).target →
      UniformCauchySeqOn (fun n => chartDeriv (F n) x₀ j) atTop K := by
    intro x₀ j K hK hKs
    rw [uniformCauchySeqOn_deriv_iff]
    intro ε hε
    have hev := eventually_dist_lt_of_cover (l := (atTop : Filter ℕ) ×ˢ atTop)
      (F := fun i => F i.1) (F' := fun i => F i.2) hcov (fun i => hF i.1) (fun i => hF i.2)
      (fun x hx i ε' hε' => by
        obtain ⟨N, hN⟩ := uniformCauchySeqOn_deriv_iff.1 (h x hx i) ε' hε'
        filter_upwards [(eventually_ge_atTop N).prod_mk (eventually_ge_atTop N)] with m hm p hp
        exact hN _ hm.1 _ hm.2 p hp) x₀ j hK hKs hε
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 hev
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hP.and hQ)
    exact ⟨N, fun m hm n hn p hp => hPQ (hN m hm).1 (hN n hn).2 p hp⟩
  have hpt : ∀ (x₀ : X) (j : ℕ) (p : E), p ∈ (extChartAt 𝓘(ℝ, E) x₀).target →
      ∃ c, Tendsto (fun n => chartDeriv (F n) x₀ j p) atTop (𝓝 c) := fun x₀ j p hp =>
    cauchySeq_tendsto_of_complete ((hC x₀ j {p} isCompact_singleton
      (singleton_subset_iff.2 hp)).cauchySeq (mem_singleton p))
  have hval : ∀ x : X, ∃ c : E [⋀^Fin k]→L[ℝ] V,
      Tendsto (fun n => (show E [⋀^Fin k]→L[ℝ] V from F n x)) atTop (𝓝 c) := by
    intro x
    obtain ⟨c, hc⟩ := hpt x 0 (extChartAt 𝓘(ℝ, E) x x) (mem_extChartAt_target x)
    refine ⟨c 0, (((continuous_eval_const (F := ContinuousMultilinearMap ℝ
      (fun _ : Fin 0 => E) (E [⋀^Fin k]→L[ℝ] V)) 0).tendsto c).comp hc).congr fun n => ?_⟩
    exact (iteratedFDerivWithin_zero_apply 0).trans (formInChartB_self (F n) x)
  choose c hc using hval
  let η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V := fun x => c x
  have hform : ∀ (x₀ : X) (p : E),
      Tendsto (fun n => formInChartB 𝓘(ℝ, E) x₀ (F n) p) atTop
        (𝓝 (formInChartB 𝓘(ℝ, E) x₀ η p)) := fun x₀ p =>
    ((ContinuousAlternatingMap.compContinuousLinearMapCLM
      (tangentCoordChange 𝓘(ℝ, E) x₀ ((extChartAt 𝓘(ℝ, E) x₀).symm p)
        ((extChartAt 𝓘(ℝ, E) x₀).symm p))).continuous.tendsto _).comp
      (hc ((extChartAt 𝓘(ℝ, E) x₀).symm p))
  have hkey : ∀ (x₀ : X) (p : E), p ∈ (extChartAt 𝓘(ℝ, E) x₀).target →
      ContDiffWithinAt ℝ ∞ (formInChartB 𝓘(ℝ, E) x₀ η) (extChartAt 𝓘(ℝ, E) x₀).target p ∧
      ∀ j, Tendsto (fun n => chartDeriv (F n) x₀ j p) atTop (𝓝 (chartDeriv η x₀ j p)) := by
    intro x₀ p hp
    obtain ⟨ρ, hρ, hρT⟩ :=
      nhds_basis_closedBall.mem_iff.1 ((isOpen_extChartAt_target x₀).mem_nhds hp)
    have hset : ball p ρ = (extChartAt 𝓘(ℝ, E) x₀).target ∩ ball p ρ :=
      (inter_eq_right.2 fun y hy => hρT (ball_subset_closedBall hy)).symm
    have hD : ∀ (f : E → E [⋀^Fin k]→L[ℝ] V) (j : ℕ), ∀ q ∈ ball p ρ,
        iteratedFDerivWithin ℝ j f (ball p ρ) q =
          iteratedFDerivWithin ℝ j f (extChartAt 𝓘(ℝ, E) x₀).target q := by
      intro f j q hq
      rw [hset, iteratedFDerivWithin_inter_open isOpen_ball hq]
    obtain ⟨φ, g, hφ, hg, hg0, hgk⟩ := FloerAnalysis.exists_subseq_contDiffOn_tendsto
      (f := fun n => formInChartB 𝓘(ℝ, E) x₀ (F n)) (convex_ball p ρ) isOpen_ball.uniqueDiffOn
      fun q hq => by
      refine ⟨1, one_pos, Eventually.of_forall fun n =>
        (hF n x₀).mono fun y hy => hρT (ball_subset_closedBall hy.1), fun j => ?_⟩
      obtain ⟨N, hN⟩ := uniformCauchySeqOn_deriv_iff.1
        (hC x₀ j _ (isCompact_closedBall p ρ) hρT) 1 one_pos
      obtain ⟨b, hb⟩ := (isCompact_closedBall p ρ).exists_bound_of_continuousOn
        (((hF N x₀).continuousOn_iteratedFDerivWithin (m := j) (by exact_mod_cast le_top)
          (isOpen_extChartAt_target x₀).uniqueDiffOn).mono hρT)
      refine ⟨b + 1, eventually_atTop.2 ⟨N, fun n hn y hy => ?_⟩⟩
      rw [hD _ j y hy.1]
      have h1 := (dist_eq_norm (chartDeriv (F n) x₀ j y) (chartDeriv (F N) x₀ j y)).symm.trans_lt
        (hN n hn N le_rfl y (ball_subset_closedBall hy.1))
      exact (norm_le_norm_add_norm_sub' _ (chartDeriv (F N) x₀ j y)).trans
        (add_le_add (hb y (ball_subset_closedBall hy.1)) h1.le)
    have hps : p ∈ ball p ρ := mem_ball_self hρ
    have hgc : EqOn (formInChartB 𝓘(ℝ, E) x₀ η) g (ball p ρ) := fun q hq =>
      tendsto_nhds_unique ((hform x₀ q).comp hφ.tendsto_atTop) (hg0.tendsto_at hq)
    refine ⟨((hg.congr hgc) p hps).mono_of_mem_nhdsWithin
      (nhdsWithin_le_nhds (ball_mem_nhds p hρ)), fun j => ?_⟩
    obtain ⟨c', hc'⟩ := hpt x₀ j p hp
    have h1 := (hgk j).tendsto_at hps
    simp only [hD _ j p hps] at h1
    have he : chartDeriv η x₀ j p = iteratedFDerivWithin ℝ j g (extChartAt 𝓘(ℝ, E) x₀).target p :=
      ((hD _ j p hps).symm.trans (iteratedFDerivWithin_congr hgc hps j)).trans (hD g j p hps)
    exact hc'.mono_right (le_of_eq (congrArg 𝓝
      ((tendsto_nhds_unique (hc'.comp hφ.tendsto_atTop) h1).trans he.symm)))
  refine ⟨η, fun x₀ p hp => (hkey x₀ p hp).1, tendsto_nhds_iff.2 fun x₀ j K hK hKs =>
    (hC x₀ j K hK hKs).tendstoUniformlyOn_of_tendsto fun p hp => (hkey x₀ p (hKs hp)).2 j,
    fun x => hc x⟩

omit [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A space whose topology is induced from countably many spaces of continuous functions on
compact spaces is first countable. -/
theorem firstCountableTopology_of_isInducing_pi {Q ι : Type*} [TopologicalSpace Q] [Countable ι]
    {B : ι → Type*} [∀ i, TopologicalSpace (B i)] [∀ i, CompactSpace (B i)] {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] (Φ : Q → ∀ i, C(B i, G i)) (hΦ : Topology.IsInducing Φ) :
    FirstCountableTopology Q :=
  hΦ.firstCountableTopology

/-- **The smooth forms are a Baire space.**  On a compact manifold the smooth forms satisfying a
condition that passes to pointwise limits form a first countable Baire space for the smooth
topology. -/
theorem baireSpace_subtype [FiniteDimensional ℝ E] [CompactSpace X] [FiniteDimensional ℝ V]
    (P : ((x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V) → Prop)
    (hP : ∀ (F : ℕ → (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V)
      (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V),
      (∀ x, Tendsto (fun n => (show E [⋀^Fin k]→L[ℝ] V from F n x)) atTop
        (𝓝 (show E [⋀^Fin k]→L[ℝ] V from η x))) → (∀ n, P (F n)) → P η) :
    letI := smoothFormTopology 𝓘(ℝ, E) X V k
    BaireSpace {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V //
        IsSmoothForm 𝓘(ℝ, E) η ∧ P η} ∧
      FirstCountableTopology {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V //
        IsSmoothForm 𝓘(ℝ, E) η ∧ P η} := by
  let : TopologicalSpace ((x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V) :=
    smoothFormTopology 𝓘(ℝ, E) X V k
  obtain ⟨t, r, hr, hcov⟩ := FloerAnalysis.PathSpace.exists_finite_cover (E := E) (X := X)
  have hproper : ProperSpace E := FiniteDimensional.proper_real E
  have : FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) V) :=
    FloerAnalysis.SmoothAscoli.finiteDimensional_cmm k
  have hfd : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] V) := FiniteDimensional.of_injective
    (ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := E) (F := V)
      (ι := Fin k)).toLinearMap ContinuousAlternatingMap.toContinuousMultilinearMap_injective
  have : CompleteSpace (E [⋀^Fin k]→L[ℝ] V) := FiniteDimensional.complete ℝ _
  set B : X → Set E := fun x => closedBall (extChartAt 𝓘(ℝ, E) x x) (r x) with hB
  have hBc : ∀ x, IsCompact (B x) := fun x => isCompact_closedBall _ _
  have : ∀ i : t × ℕ, CompactSpace (B i.1) := fun i => isCompact_iff_compactSpace.1 (hBc i.1)
  let Φ : {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V //
      IsSmoothForm 𝓘(ℝ, E) η ∧ P η} → ∀ i : t × ℕ,
      C(B i.1, ContinuousMultilinearMap ℝ (fun _ : Fin i.2 => E) (E [⋀^Fin k]→L[ℝ] V)) :=
    fun η i => ⟨fun p => chartDeriv η.1 i.1 i.2 p,
      (((η.2.1 i.1).continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top)
        (isOpen_extChartAt_target _).uniqueDiffOn).mono (hr i.1 i.1.2)).comp_continuous
          continuous_subtype_val Subtype.prop⟩
  have hiff : ∀ (l : Filter {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V //
      IsSmoothForm 𝓘(ℝ, E) η ∧ P η}) η, Tendsto Φ l (𝓝 (Φ η)) ↔
      ∀ x ∈ t, ∀ j : ℕ, TendstoUniformlyOn
        (fun i => chartDeriv (Subtype.val i) x j) (chartDeriv η.1 x j) l (B x) := by
    intro l η
    refine (FloerAnalysis.PathSpace.tendsto_pi_iff_tendstoUniformly (B := fun i : t × ℕ => B i.1)
      (G := fun i : t × ℕ => ContinuousMultilinearMap ℝ (fun _ : Fin i.2 => E)
          (E [⋀^Fin k]→L[ℝ] V))).trans ?_
    simp only [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    exact ⟨fun h x hx j => h (⟨x, hx⟩, j), fun h i => h i.1 i.1.2 i.2⟩
  have hind : Topology.IsInducing Φ := by
    refine Topology.isInducing_iff_nhds.2 fun η => le_antisymm ?_ ?_
    · refine tendsto_iff_comap.1 ((hiff (𝓝 η) η).2 fun x hx j => ?_)
      exact tendsto_nhds_iff.1 continuous_subtype_val.continuousAt x j _ (hBc x) (hr x hx)
    · rw [nhds_subtype_eq_comap, ← tendsto_iff_comap]
      exact tendsto_nhds_of_cover hcov (fun i => i.2.1) η.2.1 ((hiff _ η).1 tendsto_comap)
  refine ⟨FloerAnalysis.PathSpace.baireSpace_of_isInducing_pi (B := fun i : t × ℕ => B i.1)
    (G := fun i : t × ℕ => ContinuousMultilinearMap ℝ (fun _ : Fin i.2 => E)
      (E [⋀^Fin k]→L[ℝ] V)) Φ hind fun F G hG => ?_,
      firstCountableTopology_of_isInducing_pi (B := fun i : t × ℕ => B i.1)
        (G := fun i : t × ℕ => ContinuousMultilinearMap ℝ (fun _ : Fin i.2 => E)
          (E [⋀^Fin k]→L[ℝ] V)) Φ hind⟩
  obtain ⟨η, hηs, hη, hηp⟩ := exists_limit_of_cauchy hcov (F := fun n => (F n).1)
    (fun n => (F n).2.1) fun x hx j u hu => by
      have h1 := (FloerAnalysis.PathSpace.tendsto_pi_iff_tendstoUniformly.1 hG
        (⟨x, hx⟩, j)).tendstoUniformlyOn (s := univ) |>.uniformCauchySeqOn u hu
      exact h1.mono fun m hm p hp => hm ⟨p, hp⟩ (mem_univ _)
  let η' : {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V //
      IsSmoothForm 𝓘(ℝ, E) η ∧ P η} := ⟨η, hηs, hP _ η hηp fun n => (F n).2.2⟩
  exact ⟨η', tendsto_nhds_unique (tendsto_map'_iff.1 ((hiff (map F atTop) η').2 fun x hx j u hu =>
    eventually_map.2 (tendsto_nhds_iff.1 hη x j _ (hBc x) (hr x hx) u hu))) hG⟩

end Manifold.SmoothForms

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.AlmostParallel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.CrossingRegularity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeDistance
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.Preglue
import Canon.Lemmas.TopologicalTheories.InstantonFloer.EnergyIdentity
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GaugeOrthogonal
import Canon.Lemmas.InstantonFloer.Closed.GaugeCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Limits on the two sides of a time

Let paths of connections with bounded energy converge at each time before and after `t₀`, in gauges
`g n` on the left and `h n` on the right, and let the limits tend uniformly to `β'` and `β` at
`t₀`.  The energy moves a path little in square mean in a short time, so `star (h n) * g n` carries
`β` nearly to `β'` in square mean.  Hence smooth gauge transformations carry `β` to `β'` up to a
uniformly small error; a subsequence of them converges uniformly with the derivatives, and
conjugation by the limit makes the pairings of the vector fields with smooth forms continuous
across the time.

No gauge transformation that is smooth is claimed to carry `β` to `β'`: the limit is only as
regular as `β` and `β'`.

## Main results

* `FarTopology.InstantonClosed.exists_gauge_of_limits`: `β` is nearly equivalent to `β'`.
* `FarTopology.InstantonClosed.exists_tendstoUniformly_of_velocity_le`: the one-sided limits.
* `FarTopology.InstantonClosed.exists_abs_mode_sub_le`: pairings of the vector field are Lipschitz.
* `FarTopology.InstantonClosed.exists_mode_limit_field`: the pairings have one limit.
* `FarTopology.InstantonClosed.exists_weakCrossing_field`, `exists_weakCrossing`: the crossing.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology BoundedContinuousFunction
open Set Filter MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] {e : OrientedFrame o}

/-- **The energy bounds the square mean displacement.** -/
theorem integral_norm_sub_sq_le {A : ℝ → Form M} (hA : IsSmoothPath A) {s t : ℝ} (hst : s ≤ t) :
    ∫ x, ∑ i, ‖A t i x - A s i x‖ ^ 2 ∂Manifold.frameVolume e.toFun ≤
      (t - s) * ∫ τ in Icc s t, l2Inner e (formVelocity A τ) (formVelocity A τ) := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  set μ := Manifold.frameVolume e.toFun
  set q : M → ℝ → ℝ := fun x τ => ∑ i, ‖formVelocity A τ i x‖ ^ 2
  have hv : ∀ i, Continuous fun p : ℝ × M => formVelocity A p.1 i p.2 := fun i =>
    (isSmoothPath_formVelocity hA i).continuous
  have hq : Continuous (Function.uncurry q) := continuous_finsetSum _ fun i _ =>
    (((hv i).comp continuous_swap).norm.pow 2)
  have hI : Integrable (Function.uncurry q) (μ.prod (volume.restrict (Icc s t))) := by
    rw [← μ.restrict_univ, Measure.prod_restrict]
    exact hq.continuousOn.integrableOn_compact (isCompact_univ.prod isCompact_Icc)
  have hpt : ∀ x, ∑ i, ‖A t i x - A s i x‖ ^ 2 ≤ (t - s) * ∫ τ in Icc s t, q x τ := by
    intro x
    have hc : ∀ i, Continuous fun τ => formVelocity A τ i x := fun i =>
      (hv i).comp (continuous_id.prodMk continuous_const)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hst]
    simp only [q]
    rw [intervalIntegral.integral_finsetSum
      (f := fun i τ => ‖formVelocity A τ i x‖ ^ 2) fun i _ => ((hc i).norm.pow 2).intervalIntegrable _ _,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => le_trans ?_ (sq_intervalIntegral_le hst
      ((hc i).norm.intervalIntegrable _ _) (((hc i).norm.pow 2).intervalIntegrable _ _))
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ => hasDerivAt_formVelocity hA τ i x) ((hc i).intervalIntegrable _ _)]
    exact intervalIntegral.norm_integral_le_integral_norm hst
  refine (integral_mono_of_nonneg
    (Eventually.of_forall fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)
    (hI.integral_prod_left.const_mul (t - s)) (Eventually.of_forall hpt)).trans_eq ?_
  rw [integral_const_mul]
  simp only [Function.uncurry_apply_pair]
  rw [integral_integral_swap hI]
  refine congrArg (fun r => (t - s) * r) (setIntegral_congr_fun measurableSet_Icc fun τ _ => ?_)
  simp [l2Inner, q, μ]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The defect of a gauge transformation that is to carry one form to the other. -/
theorem norm_gaugeTransform_sub_eq {f : M → ℍ[ℝ]} (hf : f ∈ gaugeGroup M) (β β' : Form M)
    (i : Fin 3) (x : M) :
    ‖gaugeTransform e f β i x - β' i x‖ = ‖e.deriv i f x + β i x * f x - f x * β' i x‖ := by
  rw [← one_mul ‖gaugeTransform e f β i x - β' i x‖, ← hf.2 x, ← norm_mul,
    show f x * (gaugeTransform e f β i x - β' i x) =
      e.deriv i f x + β i x * f x - f x * β' i x by
      simp only [gaugeTransform, inv_eq_star_of_mem_gaugeGroup hf, mul_sub, mul_add, ← mul_assoc,
        mul_star_of_mem_gaugeGroup hf, one_mul]
      abel]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- A gauge transformation keeps the norms of differences. -/
theorem norm_gaugeTransform_sub_gaugeTransform {f : M → ℍ[ℝ]} (hf : f ∈ gaugeGroup M)
    (A B : Form M) (i : Fin 3) (x : M) :
    ‖gaugeTransform e f A i x - gaugeTransform e f B i x‖ = ‖A i x - B i x‖ := by
  simp only [gaugeTransform, add_sub_add_right_eq_sub, ← sub_mul, ← mul_sub, norm_mul, norm_inv,
    hf.2 x, inv_one, one_mul, mul_one]

/-- **A short path with small energy** whose ends are near `β'` and `β` in gauges gives a gauge
transformation that carries `β` nearly to `β'`. -/
theorem exists_gauge_of_near_ends {β β' : Form M} (hβ : ∀ i, Continuous (β i))
    (hβ' : ∀ i, Continuous (β' i)) (hre : ∀ i x, (β i x).re = 0) (hre' : ∀ i x, (β' i x).re = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (A : ℝ → Form M) (s t : ℝ) (g h : M → ℍ[ℝ]), IsSmoothPath A → s ≤ t →
      g ∈ gaugeGroup M → h ∈ gaugeGroup M →
      (∀ i x, ‖gaugeTransform e g (A s) i x - β' i x‖ ≤ η) →
      (∀ i x, ‖gaugeTransform e h (A t) i x - β i x‖ ≤ η) →
      (t - s) * (∫ τ in Icc s t, l2Inner e (formVelocity A τ) (formVelocity A τ)) ≤ η →
      ∃ f ∈ gaugeGroup M, ∀ i x, ‖gaugeTransform e f β i x - β' i x‖ ≤ ε := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set μ := Manifold.frameVolume e.toFun
  obtain ⟨η₀, hη₀, H⟩ := exists_gauge_of_almostParallel e hβ hβ' hre hre' hε
  set vol := μ.real univ
  refine ⟨min 1 (η₀ / (18 * vol + 3)), lt_min one_pos (by positivity),
    fun A s t g h hA hst hg hh hs ht hE => ?_⟩
  set η := min 1 (η₀ / (18 * vol + 3))
  have hη : 0 ≤ η := le_min zero_le_one (by positivity)
  set ψ := fun x => star (h x) * g x
  have hψ := mul_mem_gaugeGroup (star_mem_gaugeGroup hh) hg
  have hT : gaugeTransform e ψ (gaugeTransform e h (A t)) = gaugeTransform e g (A t) := by
    rw [← gaugeTransform_mul e hh hψ]
    congr 1
    funext x
    rw [← mul_assoc, mul_star_of_mem_gaugeGroup hh, one_mul]
  have hpt : ∀ i x, ‖e.deriv i ψ x + β i x * ψ x - ψ x * β' i x‖ ^ 2 ≤
      6 * η ^ 2 + 3 * ‖A t i x - A s i x‖ ^ 2 := by
    intro i x
    rw [← norm_gaugeTransform_sub_eq hψ]
    have h1 : ‖gaugeTransform e ψ β i x - gaugeTransform e g (A t) i x‖ ≤ η := by
      rw [← hT, norm_gaugeTransform_sub_gaugeTransform hψ, norm_sub_rev]
      exact ht i x
    have h2 := norm_gaugeTransform_sub_gaugeTransform (e := e) hg (A t) (A s) i x
    set p := gaugeTransform e ψ β i x - gaugeTransform e g (A t) i x
    set q := gaugeTransform e g (A t) i x - gaugeTransform e g (A s) i x
    set r := gaugeTransform e g (A s) i x - β' i x
    have hsum : gaugeTransform e ψ β i x - β' i x = p + q + r := by simp only [p, q, r]; abel
    rw [hsum, ← h2]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add₃_le (a := p) (b := q) (c := r)) 2).trans ?_
    nlinarith [sq_nonneg (‖p‖ - ‖q‖), sq_nonneg (‖q‖ - ‖r‖), sq_nonneg (‖r‖ - ‖p‖),
      norm_nonneg p, norm_nonneg r, hs i x, pow_le_pow_left₀ (norm_nonneg p) h1 2,
      pow_le_pow_left₀ (norm_nonneg r) (hs i x) 2]
  have hc : ∀ i, Continuous fun x => ‖A t i x - A s i x‖ ^ 2 := fun i =>
    (((contMDiff_slice (hA i) t).continuous.sub (contMDiff_slice (hA i) s).continuous).norm.pow 2)
  have hi : Integrable (fun x => ∑ i, ‖A t i x - A s i x‖ ^ 2) μ :=
    (continuous_finsetSum _ fun i _ => hc i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨f, hf, hfd⟩ := H ψ hψ <| by
    refine (integral_mono_of_nonneg
      (Eventually.of_forall fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)
      ((integrable_const (18 * η ^ 2)).add (hi.const_mul 3))
      (Eventually.of_forall fun x => (Finset.sum_le_sum fun i _ => hpt i x).trans_eq ?_)).trans ?_
    · simp [Finset.sum_add_distrib, Finset.mul_sum]
      ring
    · simp only [Pi.add_apply]
      rw [integral_add (integrable_const _) (hi.const_mul 3), integral_const_mul, integral_const,
        smul_eq_mul]
      have h1 : ∫ x, ∑ i, ‖A t i x - A s i x‖ ^ 2 ∂μ ≤ η :=
        (integral_norm_sub_sq_le (e := e) hA hst).trans hE
      have h2 : η * η ≤ η := mul_le_of_le_one_left hη (min_le_left _ _)
      have h3 : η * (18 * vol + 3) ≤ η₀ :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < 18 * vol + 3)).1 (min_le_right _ _)
      rw [show μ.real univ = vol from rfl, integral_const_mul]
      nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ vol from measureReal_nonneg)]
  exact ⟨f, hf, fun i x => (norm_gaugeTransform_sub_eq hf β β' i x).trans_le (hfd i x)⟩

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- Approximate gauge transformations between continuous forms have a uniform limit with the
derivatives. -/
theorem exists_tendstoUniformly_gauge {β β' : Form M} (hβ : ∀ i, Continuous (β i))
    (hβ' : ∀ i, Continuous (β' i))
    (h : ∀ ε > 0, ∃ f ∈ gaugeGroup M, ∀ i x, ‖gaugeTransform e f β i x - β' i x‖ ≤ ε) :
    ∃ (φs : ℕ → M → ℍ[ℝ]) (φ : M → ℍ[ℝ]), (∀ k, φs k ∈ gaugeGroup M) ∧ Continuous φ ∧
      (∀ x, ‖φ x‖ = 1) ∧ TendstoUniformly φs φ atTop ∧
      (∀ i, TendstoUniformly (fun k => e.deriv i (φs k))
        (fun x => φ x * β' i x - β i x * φ x) atTop) ∧
      ∀ i, TendstoUniformly (fun k => gaugeTransform e (φs k) β i) (β' i) atTop := by
  choose f hf hfd using fun n : ℕ => h (1 / (n + 1)) Nat.one_div_pos_of_nat
  choose B hB using fun i => isCompact_univ.exists_bound_of_continuousOn (hβ i).continuousOn
  choose B' hB' using fun i => isCompact_univ.exists_bound_of_continuousOn (hβ' i).continuousOn
  set C := ∑ i, (|B i| + |B' i|)
  have hC : ∀ i x, ‖β i x‖ + ‖β' i x‖ ≤ C := fun i x =>
    (add_le_add ((hB i x trivial).trans (le_abs_self _))
      ((hB' i x trivial).trans (le_abs_self _))).trans
        (Finset.single_le_sum (f := fun i => |B i| + |B' i|) (fun j _ => by positivity)
          (Finset.mem_univ i))
  have hd : ∀ n i x, ‖e.deriv i (f n) x‖ ≤ C + 1 := fun n i x => by
    have h1 := hfd n i x
    rw [norm_gaugeTransform_sub_eq (hf n)] at h1
    have h2 := norm_add₃_le (a := e.deriv i (f n) x + β i x * f n x - f n x * β' i x)
      (b := -(β i x * f n x)) (c := f n x * β' i x)
    rw [show e.deriv i (f n) x + β i x * f n x - f n x * β' i x + -(β i x * f n x) +
      f n x * β' i x = e.deriv i (f n) x by abel, norm_neg, norm_mul, norm_mul, (hf n).2 x,
      mul_one, one_mul] at h2
    linarith [hC i x, Nat.one_div_le_one_div (α := ℝ) (Nat.zero_le n)]
  set G : ℕ → M →ᵇ ℍ[ℝ] := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨f n, (hf n).1.continuous⟩
  have heq : Equicontinuous ((↑) : range G → M → ℍ[ℝ]) := fun x =>
    Metric.equicontinuousAt_iff_right.2 fun ε hε => by
      obtain ⟨W, hW, H⟩ := exists_nhds_dist_lt (e := e) isOpen_univ (mem_univ x) (C + 1) hε
      filter_upwards [hW] with z hz
      rintro ⟨_, n, rfl⟩
      simpa [G] using H (f n) (hf n).1.contMDiffOn (fun j y _ => hd n j y) z hz
  obtain ⟨φ, -, r, hr, hlim⟩ := (BoundedContinuousFunction.arzela_ascoli
    (Metric.closedBall (0 : ℍ[ℝ]) 1) (isCompact_closedBall _ _) (range G)
    (by rintro u x ⟨n, rfl⟩; simpa [G] using ((hf n).2 x).le) heq).tendsto_subseq
      (fun n => subset_closure (mem_range_self n))
  rw [BoundedContinuousFunction.tendsto_iff_tendstoUniformly] at hlim
  have hlim' : TendstoUniformly (fun k => f (r k)) φ atTop := hlim
  have h0 : ∀ ε > 0, ∀ᶠ k in atTop, ∀ i x,
      ‖gaugeTransform e (f (r k)) β i x - β' i x‖ < ε := fun ε hε => by
    filter_upwards [((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      hr.tendsto_atTop).eventually (gt_mem_nhds hε)] with k hk i x
    exact (hfd (r k) i x).trans_lt hk
  refine ⟨fun k => f (r k), φ, fun k => hf _, φ.continuous, fun x =>
    tendsto_nhds_unique ((hlim'.tendsto_at x).norm) (by simp [(hf _).2 x]), hlim', fun i => ?_,
    fun i => Metric.tendstoUniformly_iff.2 fun ε hε => ?_⟩
  · refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    have hC0 : 0 ≤ C := Finset.sum_nonneg fun j _ => by positivity
    filter_upwards [h0 (ε / 2) (half_pos hε),
      Metric.tendstoUniformly_iff.1 hlim' (ε / (2 * (C + 1))) (by positivity)] with k hk hk' x
    have h1 := hk i x
    rw [norm_gaugeTransform_sub_eq (hf _)] at h1
    have h2 := hk' x
    rw [dist_eq_norm] at h2 ⊢
    rw [show φ x * β' i x - β i x * φ x - e.deriv i (f (r k)) x =
        (φ x - f (r k) x) * β' i x - β i x * (φ x - f (r k) x) -
          (e.deriv i (f (r k)) x + β i x * f (r k) x - f (r k) x * β' i x) by noncomm_ring]
    refine lt_of_le_of_lt ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) ?_
    rw [norm_mul, norm_mul]
    have h3 := mul_le_mul h2.le (hC i x) (by positivity) (by positivity)
    have h4 : ε / (2 * (C + 1)) * C ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    nlinarith
  · filter_upwards [h0 ε hε] with k hk x
    rw [dist_eq_norm, norm_sub_rev]
    exact hk i x

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The uniform limit of connections is continuous and imaginary. -/
theorem continuous_and_re_eq_zero_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → Form M} {β : Form M} (hF : ∀ᶠ s in l, IsConnection (F s))
    (hlim : ∀ i, TendstoUniformly (fun s => F s i) (β i) l) :
    (∀ i, Continuous (β i)) ∧ ∀ i x, (β i x).re = 0 :=
  ⟨fun i => (hlim i).continuous (hF.mono fun _ hs => (hs i).1.continuous).frequently, fun i x =>
    tendsto_nhds_unique ((Quaternion.continuous_re.tendsto _).comp ((hlim i).tendsto_at x))
      (tendsto_const_nhds.congr' (hF.mono fun _ hs => ((hs i).2 x).symm))⟩

omit [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- A bounded velocity on one side of a time gives a uniform limit at the time. -/
theorem exists_tendstoUniformly_of_velocity_le {F : ℝ → Form M} {S : Set ℝ} (hS : Convex ℝ S)
    {t₀ V : ℝ} {l : Filter ℝ} [l.NeBot] (hSl : S ∈ l) (hl : l ≤ 𝓝 t₀)
    (hd : ∀ s ∈ S, ∀ i x, DifferentiableAt ℝ (fun r => F r i x) s)
    (hV : ∀ s ∈ S, ∀ i x, ‖formVelocity F s i x‖ ≤ V) :
    ∃ β : Form M, ∀ i, TendstoUniformly (fun s => F s i) (β i) l := by
  have hlip : ∀ r ∈ S, ∀ s ∈ S, ∀ i x, ‖F s i x - F r i x‖ ≤ V * ‖s - r‖ := fun r hr s hs i x =>
    hS.norm_image_sub_le_of_norm_deriv_le (f := fun z => F z i x) (fun z hz => hd z hz i x)
      (fun z hz => hV z hz i x) hr hs
  have hδ : ∀ ε > 0, ∀ᶠ s in l, s ∈ S ∧ |V| * ‖s - t₀‖ < ε := fun ε hε => by
    have hc : Tendsto (fun s : ℝ => |V| * ‖s - t₀‖) (𝓝 t₀) (𝓝 (|V| * ‖t₀ - t₀‖)) :=
      ((continuous_id.sub continuous_const).norm.const_mul |V|).tendsto _
    rw [sub_self, norm_zero, mul_zero] at hc
    exact Filter.Eventually.and hSl ((hc.mono_left hl).eventually (gt_mem_nhds hε))
  have hclose : ∀ r ∈ S, ∀ s ∈ S, ∀ i x,
      dist (F s i x) (F r i x) ≤ |V| * ‖s - t₀‖ + |V| * ‖r - t₀‖ := fun r hr s hs i x => by
    rw [dist_eq_norm, ← mul_add]
    refine (hlip r hr s hs i x).trans ((mul_le_mul_of_nonneg_right (le_abs_self V)
      (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg V)))
    linarith [norm_sub_le_norm_sub_add_norm_sub s t₀ r, norm_sub_rev t₀ r]
  have hex : ∀ i x, ∃ z, Tendsto (fun s => F s i x) l (𝓝 z) := fun i x => by
    refine CompleteSpace.complete (f := map (fun s => F s i x) l) (Metric.cauchy_iff.2
      ⟨inferInstance, fun ε hε => ?_⟩)
    refine ⟨(fun s => F s i x) '' {s | s ∈ S ∧ |V| * ‖s - t₀‖ < ε / 2},
      image_mem_map (hδ _ (half_pos hε)), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨r, hr, rfl⟩
    exact (hclose r hr.1 s hs.1 i x).trans_lt (by linarith [hs.2, hr.2])
  choose β hβ using hex
  refine ⟨β, fun i => Metric.tendstoUniformly_iff.2 fun ε hε => ?_⟩
  filter_upwards [hδ (ε / 2) (half_pos hε)] with s hs x
  rw [dist_comm]
  refine lt_of_le_of_lt (le_of_tendsto (tendsto_const_nhds.dist (hβ i x))
    ((hδ (ε / 4) (by positivity)).mono fun r hr => ?_)) (show ε / 2 + ε / 4 < ε by linarith)
  linarith [hclose r hr.1 s hs.1 i x, hs.2, hr.2]

section Sequence

variable {A : ℕ → ℝ → Form M} {a t₀ b E : ℝ} {g h : ℕ → M → ℍ[ℝ]} {Al Ar : ℝ → Form M}
  {β β' : Form M} (ha : a < t₀) (hb : t₀ < b) (hA : ∀ n, IsSmoothPath (A n))
  (hE : ∀ n, ∫ t in Icc a b, l2Inner e (formVelocity (A n) t) (formVelocity (A n) t) ≤ E)
  (hg : ∀ n, g n ∈ gaugeGroup M) (hh : ∀ n, h n ∈ gaugeGroup M)
  (hAl : ∀ s ∈ Ioo a t₀, IsConnection (Al s)) (hAr : ∀ t ∈ Ioo t₀ b, IsConnection (Ar t))
  (hl : ∀ s ∈ Ioo a t₀, ∀ i,
    TendstoUniformly (fun n => gaugeTransform e (g n) (A n s) i) (Al s i) atTop)
  (hr : ∀ t ∈ Ioo t₀ b, ∀ i,
    TendstoUniformly (fun n => gaugeTransform e (h n) (A n t) i) (Ar t i) atTop)
  (hlim' : ∀ i, TendstoUniformly (fun s => Al s i) (β' i) (𝓝[<] t₀))
  (hlim : ∀ i, TendstoUniformly (fun t => Ar t i) (β i) (𝓝[>] t₀))

include ha hb hA hE hg hh hAl hAr hl hr hlim' hlim

/-- **The limits at the time are gauge equivalent up to any error.** -/
theorem exists_gauge_of_limits {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ gaugeGroup M, ∀ i x, ‖gaugeTransform e f β i x - β' i x‖ ≤ ε := by
  obtain ⟨hβ', hre'⟩ := continuous_and_re_eq_zero_of_tendsto
    ((eventually_of_mem (Ioo_mem_nhdsLT ha) hAl)) hlim'
  obtain ⟨hβ, hre⟩ := continuous_and_re_eq_zero_of_tendsto
    ((eventually_of_mem (Ioo_mem_nhdsGT hb) hAr)) hlim
  obtain ⟨η, hη, H⟩ := exists_gauge_of_near_ends (e := e) hβ hβ' hre hre' hε
  have hnear : ∀ᶠ s in 𝓝 t₀, |s - t₀| < η / (2 * (|E| + 1)) := by
    have hc : Tendsto (fun s : ℝ => |s - t₀|) (𝓝 t₀) (𝓝 |t₀ - t₀|) :=
      ((continuous_id.sub continuous_const).abs).tendsto _
    rw [sub_self, abs_zero] at hc
    exact hc.eventually (gt_mem_nhds (by positivity))
  obtain ⟨s, hs, hs', hsn⟩ : ∃ s, s ∈ Ioo a t₀ ∧
      (∀ i x, dist (β' i x) (Al s i x) < η / 2) ∧ |s - t₀| < η / (2 * (|E| + 1)) :=
    ((eventually_of_mem (Ioo_mem_nhdsLT ha) fun _ h => h).and
      ((eventually_all.2 fun i => Metric.tendstoUniformly_iff.1 (hlim' i) (η / 2) (half_pos hη)).and
        (hnear.filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨t, ht, ht', htn⟩ : ∃ t, t ∈ Ioo t₀ b ∧
      (∀ i x, dist (β i x) (Ar t i x) < η / 2) ∧ |t - t₀| < η / (2 * (|E| + 1)) :=
    ((eventually_of_mem (Ioo_mem_nhdsGT hb) fun _ h => h).and
      ((eventually_all.2 fun i => Metric.tendstoUniformly_iff.1 (hlim i) (η / 2) (half_pos hη)).and
        (hnear.filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨n, hn, hn'⟩ : ∃ n, (∀ i x, dist (Al s i x) (gaugeTransform e (g n) (A n s) i x) < η / 2) ∧
      ∀ i x, dist (Ar t i x) (gaugeTransform e (h n) (A n t) i x) < η / 2 :=
    ((eventually_all.2 fun i => Metric.tendstoUniformly_iff.1 (hl s hs i) (η / 2) (half_pos hη)).and
      (eventually_all.2 fun i =>
        Metric.tendstoUniformly_iff.1 (hr t ht i) (η / 2) (half_pos hη))).exists
  have hclose : ∀ {u v w : ℍ[ℝ]}, dist u v < η / 2 → dist v w < η / 2 → ‖w - u‖ ≤ η := fun {u v w} hu hv => by
    rw [← dist_eq_norm, dist_comm]
    linarith [dist_triangle u v w]
  refine H (A n) s t (g n) (h n) (hA n) (hs.2.trans ht.1).le (hg n) (hh n)
    (fun i x => hclose (hs' i x) (hn i x)) (fun i x => hclose (ht' i x) (hn' i x)) ?_
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hnn : ∀ τ, 0 ≤ l2Inner e (formVelocity (A n) τ) (formVelocity (A n) τ) := fun τ =>
    integral_nonneg fun x => Finset.sum_nonneg fun i _ => real_inner_self_nonneg
  have hcont : Continuous fun τ => l2Inner e (formVelocity (A n) τ) (formVelocity (A n) τ) := by
    have hc : Continuous (Function.uncurry fun τ x =>
        ∑ i, ⟪formVelocity (A n) τ i x, formVelocity (A n) τ i x⟫) :=
      continuous_finsetSum _ fun i _ => (isSmoothPath_formVelocity (hA n) i).continuous.inner
        (isSmoothPath_formVelocity (hA n) i).continuous
    exact (continuous_parametric_integral_of_continuous (μ := Manifold.frameVolume e.toFun) hc
      isCompact_univ).congr fun τ => by rw [setIntegral_univ]; rfl
  have hint : ∫ τ in Icc s t, l2Inner e (formVelocity (A n) τ) (formVelocity (A n) τ) ≤ |E| :=
    ((setIntegral_mono_set hcont.continuousOn.integrableOn_Icc (Eventually.of_forall hnn)
      (Icc_subset_Icc hs.1.le ht.2.le).eventuallyLE).trans (hE n)).trans (le_abs_self E)
  refine (mul_le_mul_of_nonneg_left hint (by linarith [hs.2, ht.1])).trans ?_
  have h1 : t - s ≤ η / (|E| + 1) := by
    rw [abs_lt] at hsn htn
    have h2 : 2 * (η / (2 * (|E| + 1))) = η / (|E| + 1) := by field_simp
    linarith
  refine (mul_le_mul_of_nonneg_right h1 (abs_nonneg E)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

end Sequence

variable (P : PerturbationFamily e) (π : P.Element)

omit [T2Space M] in
/-- The vector field is equivariant. -/
theorem vectorField_gaugeTransform_apply {A : Form M} (hA : IsConnection A) {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) (i : Fin 3) (x : M) :
    vectorField P π (gaugeTransform e g A) i x = star (g x) * vectorField P π A i x * g x := by
  simp only [vectorField, Pi.add_apply, starCurvature_gaugeTransform e hg hA,
    P.gradient_gaugeTransform π hg hA, ← add_mul, ← mul_add]

/-- **The pairing of the vector field with a smooth form is Lipschitz in the supremum**, with a
constant of first order in the connection. -/
theorem exists_abs_mode_sub_le {ψ : Form M} (hψ : IsConnection ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A A' : Form M) (R d : ℝ), IsConnection A → IsConnection A' → 0 ≤ R → 0 < d →
      (∀ i x, ‖A i x‖ ≤ R) → (∀ i x, ‖A' i x - A i x‖ ≤ d) →
      |l2Inner e ψ (vectorField P π A') - l2Inner e ψ (vectorField P π A)| ≤
        C * (1 + R + d) * d := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  obtain ⟨K, hK0, hK⟩ := exists_norm_gradient_sub_le_sup P
  have hn : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  have hd0 : ∀ j y, e.deriv j (0 : M → ℍ[ℝ]) y = 0 := fun j y =>
    Manifold.frameDeriv_fun_const e.toFun j (0 : ℍ[ℝ]) y
  have hcurl : ∀ {A : Form M}, IsConnection A → IsConnection (starCovCurl e A ψ) := fun {A} hA => by
    have h2 := (isSmoothPair_extendedHessian (e := e) hA
      (u := ((0 : M → ℍ[ℝ]), ψ)) ⟨contMDiff_const, fun _ => by simp, hψ⟩).2.2
    simpa [extendedHessian, covDeriv, hd0, Ring.lie_def] using h2
  have h0 : IsConnection (0 : Form M) := isConnection_trivial
  choose S hS using fun i => isCompact_univ.exists_bound_of_continuousOn
    ((hψ i).1.continuous.continuousOn)
  choose T hT using fun i => isCompact_univ.exists_bound_of_continuousOn
    ((hcurl h0 i).1.continuous.continuousOn)
  set S' := ∑ i, |S i|
  set T' := ∑ i, |T i|
  have hψS : ∀ i x, ‖ψ i x‖ ≤ S' := fun i x => ((hS i x trivial).trans (le_abs_self _)).trans
    (Finset.single_le_sum (fun j _ => abs_nonneg (S j)) (Finset.mem_univ i))
  have hψT : ∀ i x, ‖starCovCurl e 0 ψ i x‖ ≤ T' := fun i x =>
    ((hT i x trivial).trans (le_abs_self _)).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (T j)) (Finset.mem_univ i))
  have hS0 : 0 ≤ S' := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hT0 : 0 ≤ T' := Finset.sum_nonneg fun j _ => abs_nonneg _
  set vol := (Manifold.frameVolume e.toFun).real univ
  have hvol : 0 ≤ vol := measureReal_nonneg
  refine ⟨3 * vol * (T' + 4 * S' + S' * K * P.norm π), by positivity,
    fun A A' R d hA hA' hR0 hd hR hAd => ?_⟩
  set c : Form M := A' + (-1 : ℝ) • A
  have hc : IsConnection c := hA'.add (hA.smul _)
  have hAc : A + c = A' := by funext i x; simp [c]
  have hcd : ∀ i x, ‖c i x‖ ≤ d := fun i x => by simpa [c, ← sub_eq_add_neg] using hAd i x
  set G : Form M := fun i x => ⁅c (i + 1) x, c (i + 2) x⁆ +
    (P.gradient π A' i x - P.gradient π A i x)
  have hsplit : ∀ i x, vectorField P π A' i x - vectorField P π A i x =
      starCovCurl e A c i x + G i x := fun i x => by
    have h1 := starCurvature_add_sub (e := e) hA hc i x
    rw [hAc] at h1
    simp only [vectorField, Pi.add_apply, G, starCovCurl]
    rw [show starCurvature e A' i x + P.gradient π A' i x -
      (starCurvature e A i x + P.gradient π A i x) = starCurvature e A' i x - starCurvature e A i x +
        (P.gradient π A' i x - P.gradient π A i x) by abel, h1]
    simp only [Ring.lie_def]
    abel
  have hlie : ∀ u w : ℍ[ℝ], ‖⁅u, w⁆‖ ≤ 2 * ‖u‖ * ‖w‖ := fun u w => by
    rw [Ring.lie_def]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_mul]; ring)
  have hG : ∀ i x, ‖G i x‖ ≤ (2 * d + K * P.norm π) * d := fun i x => by
    have h1 := hlie (c (i + 1) x) (c (i + 2) x)
    have h2 := hK π A c d hA hc hd hcd i x
    rw [hAc] at h2
    refine (norm_add_le _ _).trans ?_
    nlinarith [mul_le_mul (hcd (i + 1) x) (hcd (i + 2) x) (norm_nonneg _) hd.le]
  have hAψ : ∀ i x, ‖starCovCurl e A ψ i x‖ ≤ T' + 4 * R * S' := fun i x => by
    rw [show starCovCurl e A ψ i x = starCovCurl e 0 ψ i x +
      (⁅A (i + 1) x, ψ (i + 2) x⁆ - ⁅A (i + 2) x, ψ (i + 1) x⁆) by
      simp only [starCovCurl, Pi.zero_apply, Ring.lie_def, zero_mul, mul_zero]; abel]
    refine (norm_add_le _ _).trans ?_
    linarith [norm_sub_le ⁅A (i + 1) x, ψ (i + 2) x⁆ ⁅A (i + 2) x, ψ (i + 1) x⁆, hψT i x,
      hlie (A (i + 1) x) (ψ (i + 2) x), hlie (A (i + 2) x) (ψ (i + 1) x),
      mul_le_mul (hR (i + 1) x) (hψS (i + 2) x) (norm_nonneg _) hR0,
      mul_le_mul (hR (i + 2) x) (hψS (i + 1) x) (norm_nonneg _) hR0]
  have hcont : ∀ i, Continuous (fun x => starCovCurl e A c i x) ∧
      Continuous (fun x => G i x) := fun i => by
    have hv := fun (B : Form M) (hB : IsConnection B) =>
      ((isConnection_vectorField P π hB) i).1.continuous
    have h2 := (isSmoothPair_extendedHessian (e := e) hA
      (u := ((0 : M → ℍ[ℝ]), c)) ⟨contMDiff_const, fun _ => by simp, hc⟩).2.2
    have h3 : Continuous (starCovCurl e A c i) := by
      simpa [extendedHessian, covDeriv, hd0, Ring.lie_def] using (h2 i).1.continuous
    exact ⟨h3, (((hv A' hA').sub (hv A hA)).sub h3).congr fun x => by
      simp only [Pi.sub_apply, hsplit]; abel⟩
  have hψc : ∀ i, Continuous (ψ i) := fun i => (hψ i).1.continuous
  have hsum : l2Inner e ψ (vectorField P π A') - l2Inner e ψ (vectorField P π A) =
      l2Inner e (starCovCurl e A ψ) c + l2Inner e ψ G := by
    rw [l2Inner_starCovCurl_comm e hA hψ hc, l2Inner, l2Inner, l2Inner, l2Inner,
      ← integral_sub (integrable_inner_forms e hψc fun i =>
        ((isConnection_vectorField P π hA') i).1.continuous)
        (integrable_inner_forms e hψc fun i => ((isConnection_vectorField P π hA) i).1.continuous),
      ← integral_add (integrable_inner_forms e hψc fun i => (hcont i).1)
        (integrable_inner_forms e hψc fun i => (hcont i).2)]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← inner_sub_right,
      ← inner_add_right, hsplit]
  rw [hsum]
  refine (abs_add_le _ _).trans ?_
  have h1 := abs_l2Inner_le (e := e) (show 0 ≤ T' + 4 * R * S' by positivity) hAψ hcd
  have h2 := abs_l2Inner_le (e := e) hS0 hψS hG
  nlinarith [mul_nonneg (mul_nonneg hvol hS0) (mul_nonneg hd.le hd.le),
    mul_nonneg (mul_nonneg hvol hT0) (mul_nonneg hd.le (add_nonneg hR0 hd.le)),
    mul_nonneg (mul_nonneg hvol hS0) (mul_nonneg (mul_nonneg hK0 hn)
      (mul_nonneg hd.le (add_nonneg hR0 hd.le))),
    mul_nonneg (mul_nonneg hvol hS0) hd.le]

omit [T2Space M] in
/-- **One limit of the pairings of covariant fields.**  Let two families of connections tend
uniformly to `β'` and `β`, let gauge transformations that tend uniformly to `φ` carry `β` uniformly
to `β'` in the limit, and let the pairings of the fields `X` and `Y` with `ψ` be near each other
near `β'`.  Then the pairings along the one family and along the conjugate by `φ` of the other
have one limit. -/
theorem exists_mode_limit_field {ι κ : Type*} {l : Filter ι} [l.NeBot] {l' : Filter κ}
    {X : ι → Form M → Form M} {Y : κ → Form M → Form M} {Al : ι → Form M} {Ar : κ → Form M}
    {β β' ψ : Form M} {φs : ℕ → M → ℍ[ℝ]} {φ : M → ℍ[ℝ]}
    (hAl : ∀ᶠ s in l, IsConnection (Al s)) (hAr : ∀ᶠ t in l', IsConnection (Ar t))
    (hlim' : ∀ i, TendstoUniformly (fun s => Al s i) (β' i) l)
    (hlim : ∀ i, TendstoUniformly (fun t => Ar t i) (β i) l') (hφs : ∀ k, φs k ∈ gaugeGroup M)
    (hφ : Continuous φ) (hlimφ : TendstoUniformly φs φ atTop)
    (hgφ : ∀ i, TendstoUniformly (fun k => gaugeTransform e (φs k) β i) (β' i) atTop)
    (hψ : ∀ i, Continuous (ψ i)) (hY : ∀ t B, IsConnection B → ∀ i, Continuous (Y t B i))
    (hcov : ∀ t B g, IsConnection B → g ∈ gaugeGroup M → ∀ i x,
      Y t (gaugeTransform e g B) i x = star (g x) * Y t B i x * g x)
    (hnear : ∀ ε > 0, ∃ d > 0,
      (∀ᶠ p : ι × ι in l ×ˢ l, ∀ B B', IsConnection B → IsConnection B' →
        (∀ i x, ‖B i x - β' i x‖ ≤ d) → (∀ i x, ‖B' i x - β' i x‖ ≤ d) →
          |l2Inner e ψ (X p.1 B) - l2Inner e ψ (X p.2 B')| ≤ ε) ∧
      ∀ᶠ p : ι × κ in l ×ˢ l', ∀ B B', IsConnection B → IsConnection B' →
        (∀ i x, ‖B i x - β' i x‖ ≤ d) → (∀ i x, ‖B' i x - β' i x‖ ≤ d) →
          |l2Inner e ψ (X p.1 B) - l2Inner e ψ (Y p.2 B')| ≤ ε) :
    ∃ ℓ, Tendsto (fun s => l2Inner e ψ (X s (Al s))) l (𝓝 ℓ) ∧
      Tendsto (fun t => l2Inner e ψ fun i x => star (φ x) * Y t (Ar t) i x * φ x) l' (𝓝 ℓ) := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  have hφ1 : ∀ x, ‖φ x‖ = 1 := fun x =>
    tendsto_nhds_unique ((hlimφ.tendsto_at x).norm) (by simp [(hφs _).2 x])
  have hball : ∀ {d : ℝ}, 0 < d → ∀ᶠ s in l, IsConnection (Al s) ∧
      ∀ i x, ‖Al s i x - β' i x‖ ≤ d := fun {d} hd =>
    hAl.and ((eventually_all.2 fun i => Metric.tendstoUniformly_iff.1 (hlim' i) d hd).mono
      fun s hs i x => by rw [← dist_eq_norm, dist_comm]; exact (hs i x).le)
  set F := fun s => l2Inner e ψ (X s (Al s))
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, Tendsto F l (𝓝 ℓ) := by
    refine CompleteSpace.complete (f := map F l) (Metric.cauchy_iff.2
      ⟨inferInstance, fun ε hε => ?_⟩)
    obtain ⟨d, hd, hd', -⟩ := hnear (ε / 2) (half_pos hε)
    obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.1 hd'
    refine ⟨F '' {s | (IsConnection (Al s) ∧ ∀ i x, ‖Al s i x - β' i x‖ ≤ d) ∧ pa s ∧ pb s},
      image_mem_map ((hball hd).and (hpa.and hpb)), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩
    rw [Real.dist_eq]
    exact (hp hs.2.1 hs'.2.2 _ _ hs.1.1 hs'.1.1 hs.1.2 hs'.1.2).trans_lt (half_lt_self hε)
  refine ⟨ℓ, hℓ, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨d, hd, -, hd'⟩ := hnear (ε / 4) (by positivity)
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.1 hd'
  obtain ⟨s, hs, hsa, hsℓ⟩ :=
    ((hball hd).and (hpa.and (Metric.tendsto_nhds.1 hℓ (ε / 4) (by positivity)))).exists
  filter_upwards [hAr, hpb,
    eventually_all.2 fun i => Metric.tendstoUniformly_iff.1 (hlim i) (d / 2) (half_pos hd)]
    with t htc htb ht
  set v := Y t (Ar t)
  have hv : ∀ i, Continuous (v i) := hY t _ htc
  choose V hV using fun i => isCompact_univ.exists_bound_of_continuousOn (hv i).continuousOn
  choose S hS using fun i => isCompact_univ.exists_bound_of_continuousOn (hψ i).continuousOn
  set V' := ∑ i, |V i|
  set S' := ∑ i, |S i|
  have hV' : ∀ i x, ‖v i x‖ ≤ V' := fun i x => ((hV i x trivial).trans (le_abs_self _)).trans
    (Finset.single_le_sum (fun j _ => abs_nonneg (V j)) (Finset.mem_univ i))
  have hS' : ∀ i x, ‖ψ i x‖ ≤ S' := fun i x => ((hS i x trivial).trans (le_abs_self _)).trans
    (Finset.single_le_sum (fun j _ => abs_nonneg (S j)) (Finset.mem_univ i))
  set vol := (Manifold.frameVolume e.toFun).real univ
  have hvol : 0 ≤ vol := measureReal_nonneg
  have hS0 : 0 ≤ S' := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hV0 : 0 ≤ V' := Finset.sum_nonneg fun j _ => abs_nonneg _
  obtain ⟨k, hk, hk'⟩ := ((eventually_all.2 fun i =>
    Metric.tendstoUniformly_iff.1 (hgφ i) (d / 2) (half_pos hd)).and
      (Metric.tendstoUniformly_iff.1 hlimφ (ε / (4 * (6 * S' * V' * vol + 1)))
        (by positivity))).exists
  set G := fun (u : M → ℍ[ℝ]) => l2Inner e ψ fun i x => star (u x) * v i x * u x
  have hGk : G (φs k) = l2Inner e ψ (Y t (gaugeTransform e (φs k) (Ar t))) := by
    simp only [G, v]
    congr 1
    funext i x
    rw [hcov t _ _ htc (hφs k)]
  have h1 : |F s - G (φs k)| ≤ ε / 4 := by
    rw [hGk]
    refine hp hsa htb _ _ hs.1 (isConnection_gaugeTransform e (hφs k) htc) hs.2 fun i x => ?_
    have h2 := norm_gaugeTransform_sub_gaugeTransform (e := e) (hφs k) (Ar t) β i x
    have h3 : ‖Ar t i x - β i x‖ ≤ d / 2 := by rw [← dist_eq_norm, dist_comm]; exact (ht i x).le
    have h4 : ‖gaugeTransform e (φs k) β i x - β' i x‖ ≤ d / 2 := by
      rw [← dist_eq_norm, dist_comm]; exact (hk i x).le
    linarith [norm_sub_le_norm_sub_add_norm_sub (gaugeTransform e (φs k) (Ar t) i x)
      (gaugeTransform e (φs k) β i x) (β' i x)]
  have h5 : |G φ - G (φs k)| ≤ ε / 4 := by
    have hcφ : ∀ u : M → ℍ[ℝ], Continuous u → ∀ i,
        Continuous fun x => star (u x) * v i x * u x :=
      fun u hu i => ((continuous_star.comp hu).mul (hv i)).mul hu
    simp only [G, l2Inner]
    rw [← integral_sub (integrable_inner_forms e hψ (hcφ φ hφ))
      (integrable_inner_forms e hψ (hcφ _ (hφs k).1.continuous))]
    simp only [← Finset.sum_sub_distrib, ← inner_sub_right]
    refine (abs_l2Inner_le (e := e)
      (g := fun i x => star (φ x) * v i x * φ x - star (φs k x) * v i x * φs k x)
      (R := 2 * V' * (ε / (4 * (6 * S' * V' * vol + 1)))) hS0 hS' fun i x => ?_).trans ?_
    · rw [show star (φ x) * v i x * φ x - star (φs k x) * v i x * φs k x =
          star (φ x - φs k x) * v i x * φ x + star (φs k x) * v i x * (φ x - φs k x) by
        rw [star_sub]; noncomm_ring]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, norm_star, hφ1 x, (hφs k).2 x, mul_one, one_mul]
      have h6 := hk' x
      rw [dist_eq_norm] at h6
      nlinarith [hV' i x, norm_nonneg (v i x), norm_nonneg (φ x - φs k x)]
    · have h7 : (6 * S' * V' * vol) * (ε / (4 * (6 * S' * V' * vol + 1))) ≤ ε / 4 := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
  rw [Real.dist_eq] at hsℓ ⊢
  have e1 := abs_sub_le (G φ) (G (φs k)) ℓ
  have e2 := abs_sub_le (G (φs k)) (F s) ℓ
  rw [abs_sub_comm (G (φs k)) (F s)] at e2
  linarith

/-- Near a continuous form the pairings of the vector field with a smooth form are near each
other. -/
theorem exists_forall_abs_mode_sub_le {ψ : Form M} (hψ : IsConnection ψ) {γ : Form M}
    (hγ : ∀ i, Continuous (γ i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ B B' : Form M, IsConnection B → IsConnection B' →
      (∀ i x, ‖B i x - γ i x‖ ≤ d) → (∀ i x, ‖B' i x - γ i x‖ ≤ d) →
        |l2Inner e ψ (vectorField P π B) - l2Inner e ψ (vectorField P π B')| ≤ ε := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_mode_sub_le P π hψ
  choose G hG using fun i => isCompact_univ.exists_bound_of_continuousOn (hγ i).continuousOn
  set R := ∑ i, |G i| + 1
  have hR : 0 ≤ R := by positivity
  obtain ⟨d, hd, hd1, hdε⟩ : ∃ d > 0, d ≤ 1 ∧ C * (3 + R) * (2 * d) ≤ ε := by
    refine ⟨min 1 (ε / (2 * (C * (3 + R)) + 1)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    refine le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left (min_le_right 1
      (ε / (2 * (C * (3 + R)) + 1))) (show 0 ≤ 2 * (C * (3 + R)) by positivity)).trans ?_)
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨d, hd, fun B B₂ hB₁ hB₂ h1 h2 => ?_⟩
  refine ((hC B₂ B R (2 * d) hB₂ hB₁ hR (by linarith) (fun i x => ?_) fun i x => ?_).trans
    ?_).trans hdε
  · linarith [norm_le_norm_add_norm_sub' (B₂ i x) (γ i x), h2 i x,
      ((hG i x trivial).trans (le_abs_self _)).trans
        (Finset.single_le_sum (fun j _ => abs_nonneg (G j)) (Finset.mem_univ i))]
  · linarith [norm_sub_le_norm_sub_add_norm_sub (B i x) (γ i x) (B₂ i x), h1 i x, h2 i x,
      norm_sub_rev (γ i x) (B₂ i x)]
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC0) (by linarith)
    linarith

section Sequence

variable {A : ℕ → ℝ → Form M} {a t₀ b E : ℝ} {g h : ℕ → M → ℍ[ℝ]} {Al Ar : ℝ → Form M}
  {β β' : Form M} (ha : a < t₀) (hb : t₀ < b) (hA : ∀ n, IsSmoothPath (A n))
  (hE : ∀ n, ∫ t in Icc a b, l2Inner e (formVelocity (A n) t) (formVelocity (A n) t) ≤ E)
  (hg : ∀ n, g n ∈ gaugeGroup M) (hh : ∀ n, h n ∈ gaugeGroup M)
  (hAl : ∀ s ∈ Ioo a t₀, IsConnection (Al s)) (hAr : ∀ t ∈ Ioo t₀ b, IsConnection (Ar t))
  (hl : ∀ s ∈ Ioo a t₀, ∀ i,
    TendstoUniformly (fun n => gaugeTransform e (g n) (A n s) i) (Al s i) atTop)
  (hr : ∀ t ∈ Ioo t₀ b, ∀ i,
    TendstoUniformly (fun n => gaugeTransform e (h n) (A n t) i) (Ar t i) atTop)
  (hlim' : ∀ i, TendstoUniformly (fun s => Al s i) (β' i) (𝓝[<] t₀))
  (hlim : ∀ i, TendstoUniformly (fun t => Ar t i) (β i) (𝓝[>] t₀))

include ha hb hA hE hg hh hAl hAr hl hr hlim' hlim

/-- **Weak crossing.**  Smooth gauge transformations converge uniformly, with their derivatives, to
a continuous `φ` with `dφ = φ β' - β φ`, and conjugation by `φ` or by its conjugate makes the
pairings of the vector fields with smooth forms continuous across the time. -/
theorem exists_weakCrossing_field {X : ℝ → Form M → Form M}
    (hXc : ∀ t B, IsConnection B → ∀ i, Continuous (X t B i))
    (hXg : ∀ t B g, IsConnection B → g ∈ gaugeGroup M → ∀ i x,
      X t (gaugeTransform e g B) i x = star (g x) * X t B i x * g x)
    (hnear : ∀ ψ, IsConnection ψ → ∀ γ : Form M, (∀ i, Continuous (γ i)) → ∀ ε > 0, ∃ d > 0,
      ∀ᶠ p : ℝ × ℝ in 𝓝 t₀ ×ˢ 𝓝 t₀, ∀ B B', IsConnection B → IsConnection B' →
        (∀ i x, ‖B i x - γ i x‖ ≤ d) → (∀ i x, ‖B' i x - γ i x‖ ≤ d) →
          |l2Inner e ψ (X p.1 B) - l2Inner e ψ (X p.2 B')| ≤ ε) :
    ∃ (φs : ℕ → M → ℍ[ℝ]) (φ : M → ℍ[ℝ]), (∀ k, φs k ∈ gaugeGroup M) ∧ Continuous φ ∧
      (∀ x, ‖φ x‖ = 1) ∧ TendstoUniformly φs φ atTop ∧
      (∀ i, TendstoUniformly (fun k => e.deriv i (φs k))
        (fun x => φ x * β' i x - β i x * φ x) atTop) ∧
      (∀ i, TendstoUniformly (fun k => gaugeTransform e (φs k) β i) (β' i) atTop) ∧
      ∀ ψ, IsConnection ψ →
        (∃ ℓ, Tendsto (fun s => l2Inner e ψ (X s (Al s))) (𝓝[<] t₀) (𝓝 ℓ) ∧
          Tendsto (fun t => l2Inner e ψ fun i x => star (φ x) * X t (Ar t) i x * φ x)
            (𝓝[>] t₀) (𝓝 ℓ)) ∧
        ∃ ℓ, Tendsto (fun t => l2Inner e ψ (X t (Ar t))) (𝓝[>] t₀) (𝓝 ℓ) ∧
          Tendsto (fun s => l2Inner e ψ fun i x => φ x * X s (Al s) i x * star (φ x))
            (𝓝[<] t₀) (𝓝 ℓ) := by
  have hAl' : ∀ᶠ s in 𝓝[<] t₀, IsConnection (Al s) := eventually_of_mem (Ioo_mem_nhdsLT ha) hAl
  have hAr' : ∀ᶠ t in 𝓝[>] t₀, IsConnection (Ar t) := eventually_of_mem (Ioo_mem_nhdsGT hb) hAr
  obtain ⟨hβ', -⟩ := continuous_and_re_eq_zero_of_tendsto hAl' hlim'
  obtain ⟨hβ, -⟩ := continuous_and_re_eq_zero_of_tendsto hAr' hlim
  obtain ⟨φs, φ, hφs, hφ, hφ1, hlimφ, hdφ, hgφ⟩ := exists_tendstoUniformly_gauge (e := e) hβ hβ'
    fun ε hε => exists_gauge_of_limits ha hb hA hE hg hh hAl hAr hl hr hlim' hlim hε
  refine ⟨φs, φ, hφs, hφ, hφ1, hlimφ, hdφ, hgφ, fun ψ hψ =>
    ⟨exists_mode_limit_field hAl' hAr' hlim' hlim hφs hφ hlimφ hgφ (fun i => (hψ i).1.continuous)
      hXc hXg fun ε hε => (hnear ψ hψ β' hβ' ε hε).imp fun d hd => ⟨hd.1,
        hd.2.filter_mono (prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds),
        hd.2.filter_mono (prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)⟩, ?_⟩⟩
  have hs : TendstoUniformly (fun k x => star (φs k x)) (fun x => star (φ x)) atTop :=
    (Metric.tendstoUniformly_iff.2 fun ε hε => (Metric.tendstoUniformly_iff.1 hlimφ ε hε).mono
      fun k hk x => by simpa [dist_eq_norm, ← star_sub] using hk x)
  have hgs : ∀ i, TendstoUniformly (fun k => gaugeTransform e (fun x => star (φs k x)) β' i) (β i)
      atTop := fun i => Metric.tendstoUniformly_iff.2 fun ε hε =>
    (Metric.tendstoUniformly_iff.1 (hgφ i) ε hε).mono fun k hk x => by
      have h := hk x
      rwa [dist_eq_norm, ← norm_gaugeTransform_sub_gaugeTransform (e := e)
        (star_mem_gaugeGroup (hφs k)), gaugeTransform_star_gaugeTransform (hφs k),
        norm_sub_rev, ← dist_eq_norm] at h
  simpa using exists_mode_limit_field hAr' hAl' hlim hlim' (fun k => star_mem_gaugeGroup (hφs k))
    (continuous_star.comp hφ) hs hgs (fun i => (hψ i).1.continuous) hXc hXg fun ε hε =>
      (hnear ψ hψ β hβ ε hε).imp fun d hd => ⟨hd.1,
        hd.2.filter_mono (prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds),
        hd.2.filter_mono (prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)⟩

/-- **Weak crossing** for the vector field of a perturbation. -/
theorem exists_weakCrossing :
    ∃ (φs : ℕ → M → ℍ[ℝ]) (φ : M → ℍ[ℝ]), (∀ k, φs k ∈ gaugeGroup M) ∧ Continuous φ ∧
      (∀ x, ‖φ x‖ = 1) ∧ TendstoUniformly φs φ atTop ∧
      (∀ i, TendstoUniformly (fun k => e.deriv i (φs k))
        (fun x => φ x * β' i x - β i x * φ x) atTop) ∧
      (∀ i, TendstoUniformly (fun k => gaugeTransform e (φs k) β i) (β' i) atTop) ∧
      ∀ ψ, IsConnection ψ →
        (∃ ℓ, Tendsto (fun s => l2Inner e ψ (vectorField P π (Al s))) (𝓝[<] t₀) (𝓝 ℓ) ∧
          Tendsto (fun t => l2Inner e ψ fun i x => star (φ x) * vectorField P π (Ar t) i x * φ x)
            (𝓝[>] t₀) (𝓝 ℓ)) ∧
        ∃ ℓ, Tendsto (fun t => l2Inner e ψ (vectorField P π (Ar t))) (𝓝[>] t₀) (𝓝 ℓ) ∧
          Tendsto (fun s => l2Inner e ψ fun i x => φ x * vectorField P π (Al s) i x * star (φ x))
            (𝓝[<] t₀) (𝓝 ℓ) :=
  exists_weakCrossing_field ha hb hA hE hg hh hAl hAr hl hr hlim' hlim (X := fun _ => vectorField P π)
    (fun _ _ hB i => ((isConnection_vectorField P π hB) i).1.continuous)
    (fun _ _ _ hB hg' => vectorField_gaugeTransform_apply P π hB hg')
    fun _ hψ _ hγ _ hε => (exists_forall_abs_mode_sub_le P π hψ hγ hε).imp fun _ hd =>
      ⟨hd.1, .of_forall fun _ => hd.2⟩

end Sequence

end FarTopology.InstantonClosed

end

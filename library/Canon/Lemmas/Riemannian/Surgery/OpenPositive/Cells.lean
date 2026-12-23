/-
Compact sets of an open manifold of positive sectional curvature lie in open cells.
-/
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.Riemannian.Surgery.OpenPositive.Descent
import Canon.Lemmas.Riemannian.Surgery.OpenPositive.StrictConvexity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Open manifolds of positive curvature are exhausted by cells

In a complete noncompact manifold of positive sectional curvature every compact set lies in an
open subset diffeomorphic to the model space.  The exhaustion `LocalModels.farFunction` has one
minimum `p`; at every other point it has directions of descent, as it is convex along short
geodesics; a vector field of such directions pushes each sublevel set into a coordinate ball
about `p`.  No critical point theory of the distance and no soul is used.

* `Riemannian.exists_decreasesIn_farFunction`: the directions of descent.
* `Descent.exists_time`: a flow along which a function decreases pushes one sublevel set into
  another.
* `Riemannian.exists_openCell_of_isCompact`: compact sets lie in open cells.
-/

open Bundle Set Filter Metric Topology
open scoped Manifold ContDiff ENNReal

set_option maxSynthPendingDepth 3

namespace Descent

variable {X : Type*} [TopologicalSpace X] {f : X → ℝ} {Θ : ℝ → X → X} {a b : ℝ}

/-- A flow along which `f` decreases while its values are in `[a, b]` does not raise `f` above a
value in this interval. -/
theorem apply_flow_le (hf : Continuous f) (hΘ : Continuous fun q : ℝ × X => Θ q.1 q.2)
    (hdec : ∀ x t, f (Θ t x) ∈ Icc a b → ∀ᶠ s in 𝓝[>] t, f (Θ s x) < f (Θ t x)) {x : X}
    {s t : ℝ} (hst : s ≤ t) {C : ℝ} (hC : C ∈ Icc a b) (hs : f (Θ s x) ≤ C) :
    f (Θ t x) ≤ C := by
  have hg : Continuous fun r => f (Θ r x) :=
    hf.comp (hΘ.comp (continuous_id.prodMk continuous_const))
  have hsub : Icc s t ⊆ {r | f (Θ r x) ≤ C} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin
      ((isClosed_le hg continuous_const).inter isClosed_Icc) hs fun r hr => ?_
    rcases (show f (Θ r x) ≤ C from hr.1).lt_or_eq with hlt | heq
    · exact mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset
        ((hg.tendsto r).eventually_lt_const hlt) fun z hz => show f (Θ z x) ≤ C from le_of_lt hz)
    · filter_upwards [hdec x r (heq ▸ hC)] with z hz
      exact (hz.trans_eq heq).le
  exact hsub ⟨hst, le_rfl⟩

/-- **A decreasing flow reaches the lower sublevel sets.** -/
theorem exists_time (hf : Continuous f) (hΘ : Continuous fun q : ℝ × X => Θ q.1 q.2)
    (h0 : ∀ x, Θ 0 x = x) (hadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x))
    (hdec : ∀ x t, f (Θ t x) ∈ Icc a b → ∀ᶠ s in 𝓝[>] t, f (Θ s x) < f (Θ t x))
    (hb : IsCompact {x | f x ≤ b}) {a' : ℝ} (ha : a < a') (hab : a' ≤ b) :
    ∃ T, 0 ≤ T ∧ ∀ x, f x ≤ b → f (Θ T x) < a' := by
  have hreach : ∀ x, f x ≤ b → ∃ T, 0 ≤ T ∧ f (Θ T x) < a' := by
    intro x hx
    by_contra! hcon
    have hI : ∀ t, 0 ≤ t → f (Θ t x) ∈ Icc a b := fun t ht =>
      ⟨ha.le.trans (hcon t ht), apply_flow_le hf hΘ hdec ht ⟨ha.le.trans hab, le_rfl⟩
        (by rwa [h0])⟩
    have hanti : ∀ s t, 0 ≤ s → s ≤ t → f (Θ t x) ≤ f (Θ s x) := fun s t hs hst =>
      apply_flow_le hf hΘ hdec hst (hI s hs) le_rfl
    set g : ℕ → ℝ := fun n => f (Θ n x) with hg
    have hgA : Antitone g := fun m n h => hanti m n (Nat.cast_nonneg m) (Nat.cast_le.2 h)
    have hlim := tendsto_atTop_ciInf hgA ⟨a', by rintro _ ⟨n, rfl⟩; exact hcon n (Nat.cast_nonneg n)⟩
    set ℓ := ⨅ n, g n
    set F : Ultrafilter ℕ := Ultrafilter.of atTop
    have hF : (F : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
    obtain ⟨q, -, hq⟩ := hb.ultrafilter_le_nhds (F.map fun n : ℕ => Θ n x)
      (le_principal_iff.2 (mem_map.2 (univ_mem' fun n : ℕ => (hI n (Nat.cast_nonneg n)).2)))
    have hqℓ : f q = ℓ :=
      tendsto_nhds_unique ((hf.tendsto q).comp hq) (hlim.mono_left hF)
    have hqI : f q ∈ Icc a b := by
      rw [hqℓ]
      exact ⟨ha.le.trans (le_ciInf fun n => hcon n (Nat.cast_nonneg n)),
        le_trans (ciInf_le ⟨a', by rintro _ ⟨n, rfl⟩; exact hcon n (Nat.cast_nonneg n)⟩ 0)
          (by simpa [hg] using (hI 0 le_rfl).2)⟩
    have hev := hdec q 0 (by rwa [h0])
    rw [h0] at hev
    obtain ⟨h, hh, hh0⟩ := (hev.and self_mem_nhdsWithin).exists
    have hlow : ℓ ≤ f (Θ h q) := by
      refine ge_of_tendsto ((hf.comp (hΘ.comp (continuous_const.prodMk continuous_id))).tendsto q
        |>.comp hq) (Eventually.of_forall fun n => ?_)
      obtain ⟨m, hm⟩ := exists_nat_ge (h + n)
      simp only [Function.comp_apply, id, ← hadd]
      exact (ciInf_le ⟨a', by rintro _ ⟨k, rfl⟩; exact hcon k (Nat.cast_nonneg k)⟩ m).trans
        (hanti _ _ (by linarith [(show 0 < h from hh0), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hm)
    linarith
  choose! τ hτ0 hτ using hreach
  obtain ⟨s, hs⟩ := hb.elim_finite_subcover (fun y : {x | f x ≤ b} => {z | f (Θ (τ y) z) < a'})
    (fun y => isOpen_lt (hf.comp (hΘ.comp (continuous_const.prodMk continuous_id)))
      continuous_const)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hτ x hx⟩
  refine ⟨∑ y ∈ s, τ y, Finset.sum_nonneg fun (y : {x | f x ≤ b}) _ => hτ0 y y.2, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hs hx)
  have hle : τ y ≤ ∑ z ∈ s, τ z := Finset.single_le_sum (fun (z : {x | f x ≤ b}) _ => hτ0 z z.2) hy
  have hxy' : f (Θ (τ y) x) < a' := hxy
  exact (apply_flow_le hf hΘ hdec hle ⟨le_max_right (f (Θ (τ y) x)) a,
    max_le (hxy'.le.trans hab) (ha.le.trans hab)⟩ (le_max_left _ _)).trans_lt (max_lt hxy' ha)

end Descent

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open _root_.LocalModels (IsSeg IsNonnegCurved farFunction)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [ProperSpace M]
  [NoncompactSpace M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))
  (hd : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ x y : M, Manifold.riemannianEDist 𝓘(ℝ, E) x y = ENNReal.ofReal (dist x y))

include hd

omit hd [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [ProperSpace M] [NoncompactSpace M] in
/-- The logarithm of a point at itself vanishes. -/
theorem IsExpNear.log_self {G : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {p₀ : E} {r : ℝ}
    {Ex Lg : E × E → E} (h : IsExpNear G U p₀ r Ex Lg) {p : E} (hp : p ∈ ball p₀ r) :
    (p, p) ∈ (fun z : E × E => (z.1, Ex z)) '' (ball p₀ r ×ˢ ball (0 : E) r) ∧ Lg (p, p) = 0 := by
  have h1 : (p, (0 : E)) ∈ ball p₀ r ×ˢ ball (0 : E) r := ⟨hp, mem_ball_self h.pos⟩
  refine ⟨⟨_, h1, by simp [h.map_zero p hp]⟩, ?_⟩
  simpa [h.map_zero p hp] using h.log_exp _ h1

omit hd [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [ProperSpace M] [NoncompactSpace M] in
/-- The logarithm of a short step, divided by its length, tends to the velocity. -/
theorem IsExpNear.tendsto_log_div {G : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {p₀ : E} {r : ℝ}
    {Ex Lg : E × E → E} (hX' : IsExpNear G U p₀ r Ex Lg) {x₀ : E} (hx₀r : x₀ ∈ ball p₀ r) (v : E) :
    Tendsto (fun q : (E × ℝ) × E => q.1.2⁻¹ • Lg (q.1.1, q.1.1 + q.1.2 • q.2))
      ((𝓝 x₀ ×ˢ 𝓝[>] 0) ×ˢ 𝓝 v) (𝓝 v) := by
  set l : Filter ((E × ℝ) × E) := (𝓝 x₀ ×ˢ 𝓝[>] 0) ×ˢ 𝓝 v
  have hy : Tendsto (fun q : (E × ℝ) × E => q.1.1) l (𝓝 x₀) := tendsto_fst.comp tendsto_fst
  have hh : Tendsto (fun q : (E × ℝ) × E => q.1.2) l (𝓝[>] 0) := tendsto_snd.comp tendsto_fst
  have hstep := Descent.tendsto_step x₀ v
  have hLd : HasStrictFDerivAt Lg (fderiv ℝ Lg (x₀, x₀)) (x₀, x₀) :=
    (hX'.contDiffOn_log.contDiffAt
      (hX'.isOpen_image.mem_nhds (hX'.log_self hx₀r).1)).hasStrictFDerivAt (by simp)
  set D := fderiv ℝ Lg (x₀, x₀)
  have hD : ∀ w, D (0, w) = w := fun w => by
    have h1 : HasDerivAt (fun t : ℝ => Ex (x₀, t • w)) w 0 := by
      have h0 : (0 : ℝ) ∈ {t : ℝ | t • w ∈ ball (0 : E) r} := by simpa using hX'.pos
      have := (hX'.geodesic x₀ hx₀r w).hasDerivAt 0 h0
      rwa [hX'.deriv_zero x₀ hx₀r w] at this
    have h2 : HasDerivAt (fun t : ℝ => Lg (x₀, Ex (x₀, t • w))) (D (0, w)) 0 := by
      refine hLd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) x₀).prodMk h1) ?_
      simp [hX'.map_zero x₀ hx₀r]
    have h3 : HasDerivAt (fun t : ℝ => t • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    refine h2.unique (h3.congr_of_eventuallyEq ?_)
    filter_upwards [(Continuous.tendsto' (by fun_prop) _ _ (zero_smul ℝ w) :
      Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 0)).eventually (ball_mem_nhds _ hX'.pos)] with t ht
    exact hX'.log_exp (x₀, t • w) ⟨hx₀r, ht⟩
  have h0 : (fun q : (E × ℝ) × E => Lg (q.1.1, q.1.1 + q.1.2 • q.2) - Lg (q.1.1, q.1.1) -
      D (0, q.1.2 • q.2)) =o[l] fun q => ((0 : E), q.1.2 • q.2) := by
    have := hLd.isLittleO.comp_tendsto (k := fun q : (E × ℝ) × E =>
      ((q.1.1, q.1.1 + q.1.2 • q.2), (q.1.1, q.1.1)))
      (((hy.prodMk_nhds hstep)).prodMk_nhds (hy.prodMk_nhds hy))
    simpa [Function.comp_def, ← map_sub] using this
  have h1 : (fun q : (E × ℝ) × E => Lg (q.1.1, q.1.1 + q.1.2 • q.2) - Lg (q.1.1, q.1.1) -
      D (0, q.1.2 • q.2)) =o[l] fun q => q.1.2 := by
    refine h0.trans_isBigO ?_
    have hb : (fun q : (E × ℝ) × E => ((0 : E), q.2)) =O[l] fun _ => (1 : ℝ) :=
      ((tendsto_const_nhds (x := (0 : E))).prodMk_nhds
        (tendsto_snd : Tendsto Prod.snd l (𝓝 v))).isBigO_one ℝ
    simpa using (Asymptotics.isBigO_refl (fun q : (E × ℝ) × E => q.1.2) l).smul hb
  have h2 := h1.tendsto_inv_smul_nhds_zero.add
    (tendsto_snd : Tendsto Prod.snd l (𝓝 v))
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [hh.eventually self_mem_nhdsWithin,
    hy.eventually (isOpen_ball.mem_nhds hx₀r)] with q hq1 hq2
  rw [(hX'.log_self hq2).2, hD, sub_zero, smul_sub, inv_smul_smul₀ (ne_of_gt hq1), sub_add_cancel]

omit [ProperSpace M] [NoncompactSpace M] in
/-- A short radial geodesic of a normal ball is a segment. -/
theorem IsExpNear.isSeg_radial {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M) {p₀ : E}
    {r : ℝ} {Ex Lg : E × E → E}
    (hX' : IsExpNear (chartMetric g.inner e) e.target p₀ r Ex Lg) {y u : E} (hyr : y ∈ ball p₀ r)
    (hur : u ∈ ball (0 : E) r) {ρ : ℝ} (hlt : √(chartMetric g.inner e y u u) < ρ)
    (hzball : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
        ⟨g.toRiemannianMetric⟩
      ∀ q, Manifold.riemannianEDist 𝓘(ℝ, E) (e.symm y) q < ENNReal.ofReal ρ →
        ∃ v ∈ ball (0 : E) r, q = e.symm (Ex (y, v)) ∧
          Manifold.riemannianEDist 𝓘(ℝ, E) (e.symm y) q =
            ENNReal.ofReal (√(chartMetric g.inner e y v v))) :
    IsSeg (fun s : ℝ => e.symm (Ex (y, s • u))) (e.symm y) (e.symm (Ex (y, (1 : ℝ) • u))) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hρ : 0 < ρ := (Real.sqrt_nonneg _).trans_lt hlt
  set G := chartMetric g.inner e
  have hG : IsMetricOn G e.target := isMetricOn_chartMetric g he
  set σ : ℝ → M := fun s => e.symm (Ex (y, s • u))
  set N := √(G y u u)
  have hgeo := hX'.geodesic y hyr u
  set J := {s : ℝ | s • u ∈ ball (0 : E) r}
  have hJc : IsPreconnected J :=
    ((convex_ball (0 : E) r).linear_preimage (LinearMap.toSpanSingleton ℝ E u)).isPreconnected
  have h0J : (0 : ℝ) ∈ J := by simpa [J] using hX'.pos
  have h01 : Icc (0 : ℝ) 1 ⊆ J := hJc.ordConnected.out h0J (by simpa [J] using hur)
  have hle : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → dist (σ s) (σ t) ≤ (t - s) * N := by
    intro s t hs hst ht
    have hst' : Icc s t ⊆ J := (Icc_subset_Icc hs ht).trans h01
    have h1 := riemannianEDist_symm_comp_le g he (c := fun τ : ℝ => Ex (y, τ • u)) hgeo.isOpen
      ((hgeo.contDiffOn hG).1.of_le (by simp)) hst hst' fun τ hτ => hgeo.mem τ (hst' hτ)
    rw [intervalIntegral.integral_congr (g := fun _ => N) fun τ hτ => ?_,
      intervalIntegral.integral_const, smul_eq_mul, hd,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.2 hst) (Real.sqrt_nonneg _))] at h1
    · exact h1
    · rw [uIcc_of_le hst] at hτ
      show √_ = _
      rw [hgeo.speed_eq hG hJc (hst' hτ) h0J, hX'.deriv_zero y hyr]
      simp [N, hX'.map_zero y hyr]
  have hσ0 : σ 0 = e.symm y := by simp [σ, hX'.map_zero y hyr]
  have h01' : dist (σ 0) (σ 1) = N := by
    refine le_antisymm ((hle 0 1 le_rfl zero_le_one le_rfl).trans_eq (by ring)) ?_
    have hlt' : dist (e.symm y) (σ 1) < ρ := by
      rw [← hσ0]
      exact ((hle 0 1 le_rfl zero_le_one le_rfl).trans_eq (by ring)).trans_lt hlt
    obtain ⟨u', hu'r, hu'e, hu'd⟩ := hzball (σ 1) (by
      rw [hd]; exact (ENNReal.ofReal_lt_ofReal_iff hρ).2 hlt')
    rw [hd, ENNReal.ofReal_eq_ofReal_iff dist_nonneg (Real.sqrt_nonneg _)] at hu'd
    have huu : u' = u := by
      have e1 : Ex (y, u') = Ex (y, u) := by
        refine e.symm.injOn (hX'.mem hyr hu'r) (hX'.mem hyr hur) ?_
        rw [← hu'e]
        simp [σ]
      have h1 := hX'.log_exp (y, u') ⟨hyr, hu'r⟩
      rw [e1] at h1
      exact h1.symm.trans (hX'.log_exp (y, u) ⟨hyr, hur⟩)
    rw [hσ0, hu'd, huu]
  refine ⟨hσ0, rfl, fun s hs t ht => ?_⟩
  rw [← hσ0, h01']
  suffices key : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → dist (σ s) (σ t) = (t - s) * N by
    rcases le_total s t with hst | hst
    · rw [key s t hs.1 hst ht.2, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
    · rw [dist_comm, key t s ht.1 hst hs.2, abs_of_nonneg (sub_nonneg.2 hst)]
  intro s t hs hst ht
  refine le_antisymm (hle s t hs hst ht) ?_
  have h1 := hle 0 s le_rfl hs (hst.trans ht)
  have h2 := hle t 1 (hs.trans hst) ht le_rfl
  linarith [dist_triangle4 (σ 0) (σ s) (σ t) (σ 1)]

omit hd [IsManifold 𝓘(ℝ, E) ∞ M] [ProperSpace M] [NoncompactSpace M] [FiniteDimensional ℝ E] in
/-- The norms of converging vectors at converging points converge. -/
theorem IsMetricOn.tendsto_sqrt_apply {G : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E}
    (hG : IsMetricOn G U) {α : Type*} {l : Filter α} {y u : α → E} {x₀ v : E} (hx : x₀ ∈ U)
    (hy : Tendsto y l (𝓝 x₀)) (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun a => √(G (y a) (u a) (u a))) l (𝓝 (√(G x₀ v v))) := by
  have hc : ContinuousOn (fun z : E × E => √(G z.1 z.2 z.2)) (U ×ˢ univ) :=
    (((hG.contDiffOn.continuousOn.comp continuousOn_fst fun z hz => hz.1).clm_apply
      continuousOn_snd).clm_apply continuousOn_snd).sqrt
  exact (hc.continuousAt ((hG.isOpen.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩)).tendsto.comp
    (hy.prodMk_nhds hu)

/-- **Directions of descent of the exhaustion.** Where it is above the value at some point it
decreases in some direction, being convex along short geodesics. -/
theorem exists_decreasesIn_farFunction (hX : IsNonnegCurved M) (o : M) {x p : M}
    (hxp : farFunction o p < farFunction o x) :
    ∃ V : E, Descent.DecreasesIn (farFunction o) (chartAt E x) (chartAt E x x) V := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  set f := farFunction o
  have hfc : Continuous f := (_root_.LocalModels.lipschitzWith_farFunction o).continuous
  obtain ⟨r, Ex, Lg, W, ρ, hρ, hW, hX', hWs, hball⟩ := exists_normalBall g x
  set e := chartAt E x
  have he : e ∈ atlas E M := chart_mem_atlas E x
  have hxs : x ∈ e.source := mem_chart_source E x
  set G := chartMetric g.inner e
  have hG : IsMetricOn G e.target := isMetricOn_chartMetric g he
  set x₀ := e x
  -- a nearby point below, on the segment towards `p`
  obtain ⟨γ, hγ⟩ := hX.exists_seg x p
  have hne : x ≠ p := fun h => hxp.ne (by rw [h])
  set t₀ := min 1 (ρ / (2 * dist x p))
  have hd0 : 0 < dist x p := dist_pos.2 hne
  have ht₀ : t₀ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, min_le_left _ _⟩
  have ht₀' : 0 < t₀ := by positivity
  have hq : f (γ t₀) < f x := by
    refine (hX.farFunction_le o hγ ht₀).trans_lt ?_
    have := mul_lt_mul_of_pos_left hxp ht₀'
    linarith
  have hxq : dist x (γ t₀) < ρ := by
    rw [hγ.dist_left ht₀]
    have := mul_le_mul_of_nonneg_right (min_le_right 1 (ρ / (2 * dist x p))) hd0.le
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hd0.ne'] at this
    linarith
  obtain ⟨hx₀r, -, hxball⟩ := hball x (mem_of_mem_nhds hW)
  obtain ⟨v, hv, hqv, hqd⟩ := hxball (γ t₀) (by
    rw [hd]; exact (ENNReal.ofReal_lt_ofReal_iff hρ).2 hxq)
  rw [hd, ENNReal.ofReal_eq_ofReal_iff dist_nonneg (Real.sqrt_nonneg _)] at hqd
  set ν := (f x - f (γ t₀)) / 2
  have hν : 0 < ν := half_pos (sub_pos.2 hq)
  refine ⟨v, ν, hν, ?_⟩
  set l : Filter ((E × ℝ) × E) := (𝓝 x₀ ×ˢ 𝓝[>] 0) ×ˢ 𝓝 v
  have hy : Tendsto (fun q : (E × ℝ) × E => q.1.1) l (𝓝 x₀) := tendsto_fst.comp tendsto_fst
  have hh : Tendsto (fun q : (E × ℝ) × E => q.1.2) l (𝓝[>] 0) := tendsto_snd.comp tendsto_fst
  have hstep := Descent.tendsto_step x₀ v
  have hu := hX'.tendsto_log_div hx₀r v
  have hexp : Tendsto (fun q : (E × ℝ) × E => e.symm (Ex (q.1.1,
      q.1.2⁻¹ • Lg (q.1.1, q.1.1 + q.1.2 • q.2)))) l (𝓝 (γ t₀)) := by
    rw [hqv]
    exact ((e.continuousAt_symm (hX'.mem hx₀r hv)).tendsto.comp
      ((hX'.contDiffOn.continuousOn.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds
        ⟨hx₀r, hv⟩)).tendsto.comp (hy.prodMk_nhds hu)))
  have hnorm : Tendsto (fun q : (E × ℝ) × E => √(G q.1.1
      (q.1.2⁻¹ • Lg (q.1.1, q.1.1 + q.1.2 • q.2))
      (q.1.2⁻¹ • Lg (q.1.1, q.1.1 + q.1.2 • q.2)))) l (𝓝 (√(G x₀ v v))) :=
    hG.tendsto_sqrt_apply (e.map_source hxs) hy hu
  have hsy : Tendsto (fun q : (E × ℝ) × E => e.symm q.1.1) l (𝓝 x) := by
    have := (e.continuousAt_symm (e.map_source hxs)).tendsto
    rw [e.left_inv hxs] at this
    exact this.comp hy
  filter_upwards [hh.eventually self_mem_nhdsWithin,
    hh.eventually (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))),
    hsy.eventually hW, hy.eventually (ball_mem_nhds x₀ hX'.pos),
    (hy.prodMk_nhds hstep).eventually (hX'.isOpen_image.mem_nhds (hX'.log_self hx₀r).1),
    hu.eventually (isOpen_ball.mem_nhds hv),
    hnorm.eventually (gt_mem_nhds (by rw [← hqd]; exact hxq : √(G x₀ v v) < ρ)),
    ((hfc.tendsto _).comp hexp).eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hν))),
    ((hfc.tendsto _).comp hsy).eventually (lt_mem_nhds (sub_lt_self _ (half_pos hν)))]
    with q hh0 hh1 hzW hyr hyT hur hlt hlow hhigh
  obtain ⟨⟨y, h⟩, w⟩ := q
  simp only [Function.comp_apply] at *
  set u := h⁻¹ • Lg (y, y + h • w) with hu'
  have hh0 : 0 < h := hh0
  have hh1 : h < 1 := hh1
  have hend : Ex (y, h • u) = y + h • w := by
    obtain ⟨z, hz, hz'⟩ := hyT
    obtain ⟨rfl, hz2⟩ := Prod.mk.inj hz'
    have := hX'.log_exp z hz
    rw [hz2] at this
    rw [hu', smul_inv_smul₀ hh0.ne', this, ← hz2]
  have hez : e (e.symm y) = y := e.right_inv (hX'.ball_subset hyr)
  obtain ⟨-, -, hzball⟩ := hball (e.symm y) hzW
  rw [hez] at hzball
  -- the radial geodesic is a segment
  set σ : ℝ → M := fun s => e.symm (Ex (y, s • u))
  have hseg : IsSeg σ (e.symm y) (σ 1) := hX'.isSeg_radial g hd he hyr hur hlt hzball
  have hc := hX.farFunction_le o hseg ⟨hh0.le, hh1.le⟩
  have e1 : σ h = e.symm (y + h • w) := congrArg e.symm hend
  have e2 : σ 1 = e.symm (Ex (y, u)) := by simp [σ]
  rw [e1, e2] at hc
  change f (e.symm (y + h • w)) ≤ (1 - h) * f (e.symm y) + h * f (e.symm (Ex (y, u))) at hc
  have h3 : f (e.symm (Ex (y, u))) - f (e.symm y) ≤ -ν := by
    have : f x - f (γ t₀) = 2 * ν := by ring
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 hh0.le
  linarith

/-- **Compact sets lie in open cells.** In a complete noncompact manifold of positive sectional
curvature every compact set is in the image of an open embedding of the model space that is a
local diffeomorphism. -/
theorem exists_openCell_of_isCompact
    (hK : ∀ e ∈ atlas E M, ∀ y ∈ e.target, ∀ u v : E, LinearIndependent ℝ ![u, v] →
      0 < sectionalCurvature (chartMetric g.inner e) y u v) {K : Set M} (hKc : IsCompact K) :
    ∃ φ : E → M, IsOpenEmbedding φ ∧ IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ ∧ K ⊆ range φ := by
  classical
  have : Nonempty M := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact noncompact_univ M (by simp [univ_eq_empty_iff.2 h])
  obtain ⟨o⟩ := ‹Nonempty M›
  have hX : IsNonnegCurved M := isNonnegCurved_of_sectionalCurvature_nonneg g hd
    fun e he y hy u v huv => (hK e he y hy u v huv).le
  obtain ⟨p, hp⟩ := exists_farFunction_strict_minimum g hd hK o
  set f := farFunction o
  have hfc : Continuous f := (_root_.LocalModels.lipschitzWith_farFunction o).continuous
  -- a coordinate ball about the minimum and a sublevel set in it
  set e := chartAt E p
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 e.open_target (e p)
    (e.map_source (mem_chart_source E p))
  set B : Set M := e.source ∩ e ⁻¹' ball (e p) r
  have hB : IsOpen B := e.isOpen_inter_preimage isOpen_ball
  have hpB : p ∈ B := ⟨mem_chart_source E p, mem_ball_self hr⟩
  obtain ⟨η, hη, hηB⟩ : ∃ η > 0, ∀ x, f x ≤ f p + 2 * η → x ∈ B := by
    have hS : IsCompact ({x | f x ≤ f p + 1} \ B) :=
      (hX.isCompact_setOf_farFunction_le o _).diff hB
    rcases ({x | f x ≤ f p + 1} \ B).eq_empty_or_nonempty with h | h
    · refine ⟨1 / 2, by norm_num, fun x hx => by_contra fun hxB => ?_⟩
      exact h.subset ⟨show f x ≤ f p + 1 by linarith, hxB⟩
    · obtain ⟨z, hz, hzmin⟩ := hS.exists_isMinOn h hfc.continuousOn
      have hzp : f p < f z := hp z fun h => hz.2 (h ▸ hpB)
      refine ⟨(f z - f p) / 4, by linarith, fun x hx => by_contra fun hxB => ?_⟩
      have hz1 : f z ≤ f p + 1 := hz.1
      have := hzmin (a := x) ⟨show f x ≤ f p + 1 by linarith, hxB⟩
      simp only [mem_ofPred_eq] at this
      linarith
  obtain ⟨b, hb2, hKb⟩ : ∃ b, f p + 2 * η ≤ b ∧ ∀ x ∈ K, f x ≤ b := by
    obtain ⟨C, hC⟩ := hKc.bddAbove_image hfc.continuousOn
    exact ⟨max C (f p + 2 * η), le_max_right _ _,
      fun x hx => (hC (mem_image_of_mem f hx)).trans (le_max_left _ _)⟩
  -- the field
  set t : (x : M) → Set (TangentSpace 𝓘(ℝ, E) x) := fun x =>
    if f p + η ≤ f x then {V | Descent.IsDescentAt f x V} else univ with ht
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (I := 𝓘(ℝ, E)) (n := ⊤)
    (F_fiber := E) (TangentSpace 𝓘(ℝ, E)) t (fun x => by
      simp only [ht]
      split_ifs
      · exact Descent.convex_setOf_isDescentAt f x
      · exact convex_univ) (fun x => by
      rcases eq_or_ne x p with rfl | hx
      · refine ⟨{y | f y < f x + η}, (isOpen_lt hfc continuous_const).mem_nhds
          (lt_add_of_pos_right _ hη), fun _ => 0, (contMDiff_zeroSection ℝ _).contMDiffOn,
          fun y hy => ?_⟩
        simp only [ht]
        rw [if_neg (not_le.2 hy)]
        exact mem_univ _
      · obtain ⟨V, hV⟩ := exists_decreasesIn_farFunction g hd hX o (hp x hx)
        obtain ⟨U, hU, s', hs', hdes⟩ := Descent.exists_localSection hV
        refine ⟨U, hU, s', hs', fun y hy => ?_⟩
        simp only [ht]
        split_ifs
        exacts [hdes y hy, mem_univ _])
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (I := 𝓘(ℝ, E)) (n := ⊤)
    (isClosed_le continuous_const hfc : IsClosed {x | b + 1 ≤ f x})
    (isClosed_le hfc continuous_const : IsClosed {x | f x ≤ b})
    (Set.disjoint_left.2 fun x (h1 : b + 1 ≤ f x) (h2 : f x ≤ b) => by linarith)
  set v : (x : M) → TangentSpace 𝓘(ℝ, E) x := fun x => χ x • s x with hv
  obtain ⟨Θ, hΘ, h0, hint, hadd, -, -, -⟩ := Manifold.exists_contMDiff_flow (v := v)
    (χ.contMDiff.smul_section s.contMDiff) (hX.isCompact_setOf_farFunction_le o (b + 1))
    (fun x _ => BoundarylessManifold.isInteriorPoint' x) fun x hx => by
      have : b + 1 ≤ f x := (not_le.1 (show ¬f x ≤ b + 1 from hx)).le
      simp [hv, hχ0 (show x ∈ {x | b + 1 ≤ f x} from this)]
  have hdec : ∀ x τ, f (Θ τ x) ∈ Icc (f p + η) b →
      ∀ᶠ s in 𝓝[>] τ, f (Θ s x) < f (Θ τ x) := fun x τ hτ => by
    refine Descent.eventually_lt_of_isMIntegralCurve (hint x) ?_
    have h1 := hs (Θ τ x)
    simp only [ht, if_pos hτ.1, mem_ofPred_eq] at h1
    simpa [hv, hχ1 (show Θ τ x ∈ {x | f x ≤ b} from hτ.2)] using h1
  obtain ⟨T, -, hT⟩ := Descent.exists_time hfc hΘ.continuous h0 hadd hdec
    (hX.isCompact_setOf_farFunction_le o b) (show f p + η < f p + 2 * η by linarith) hb2
  -- the cell
  set U := (OpenPartialHomeomorph.univBall (e p) r).trans e.symm with hU
  have hUsrc : U.source = univ := by
    refine eq_univ_of_forall fun z => ⟨by simp, hrsub ?_⟩
    rw [← OpenPartialHomeomorph.univBall_target (e p) hr]
    exact (OpenPartialHomeomorph.univBall (e p) r).map_source (by simp)
  let ψ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M ∞ :=
    { toPartialEquiv := U.toPartialEquiv
      open_source := U.open_source
      open_target := U.open_target
      contMDiffOn_toFun := ((contMDiffOn_symm_of_mem_maximalAtlas
          (IsManifold.subset_maximalAtlas (chart_mem_atlas E p))).comp
        OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn fun z hz => hz.2)
      contMDiffOn_invFun := (OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn).comp
        ((contMDiffOn_of_mem_maximalAtlas
          (IsManifold.subset_maximalAtlas (chart_mem_atlas E p))).mono fun z hz => hz.1)
        fun z hz => (OpenPartialHomeomorph.univBall_target (e p) hr).subset hz.2 }
  have hΘs : ∀ τ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Θ τ) := fun τ =>
    hΘ.comp (contMDiff_const.prodMk contMDiff_id)
  let Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M :=
    { toEquiv := ⟨Θ (-T), Θ T, fun x => by rw [← hadd, add_neg_cancel, h0],
        fun x => by rw [← hadd, neg_add_cancel, h0]⟩
      contMDiff_toFun := hΘs _
      contMDiff_invFun := hΘs _ }
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Φ ∘ U) := fun z =>
    (ψ.isLocalDiffeomorphAt _ _ _ (hUsrc.symm ▸ mem_univ z : z ∈ ψ.source)).comp _ _
      (Φ.isLocalDiffeomorph _)
  refine ⟨Φ ∘ U, .of_continuous_injective_isOpenMap hloc.contMDiff.continuous
    (Φ.injective.comp fun z z' h => U.injOn (hUsrc.symm ▸ mem_univ z) (hUsrc.symm ▸ mem_univ z') h)
    hloc.isOpenMap, hloc, fun x hx => ?_⟩
  obtain ⟨hs1, hs2⟩ := hηB _ (hT x (hKb x hx)).le
  have hmem : Θ T x ∈ U.target :=
    ⟨hs1, by rw [mem_preimage, OpenPartialHomeomorph.univBall_target (e p) hr]; exact hs2⟩
  refine ⟨U.symm (Θ T x), ?_⟩
  show Θ (-T) (U (U.symm (Θ T x))) = x
  rw [U.right_inv hmem, ← hadd, neg_add_cancel, h0]

end Riemannian

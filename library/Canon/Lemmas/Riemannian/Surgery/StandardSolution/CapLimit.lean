/-
Flows from nearly standard caps converge to standard solutions.
-/
import Canon.Lemmas.Riemannian.Coordinate.TensorConvergence
import Canon.Lemmas.Riemannian.Geometrisation.PointedLimit
import Canon.Lemmas.Riemannian.PositiveRicci.ChartBounds
import Canon.Lemmas.Riemannian.Surgery.Compactness.FlowGluing
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedFlowLimit
import Canon.Lemmas.Riemannian.Surgery.Metric.CurvatureStability
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.Basic

/-!
# Limits of flows from nearly standard caps

Flows in coordinates on balls exhausting `ℝⁿ`, whose initial metrics tend to the standard cap with
all derivatives, whose `|∇^m Rm|` are bounded uniformly in space on compact intervals of time and
whose curvature is asymptotically non-negative, have a subsequence converging to a standard
solution; the same limit exists on closed intervals of time.

* `Riemannian.exists_subseq_capFlows`: limits on intervals that begin at `0`.
* `Riemannian.exists_isStandardSolution_of_tendsto`: the limit.
-/

open Set Filter
open scoped ContDiff Topology
open SmoothConvergence (TendstoNear)

set_option maxSynthPendingDepth 5

namespace Riemannian

open Coord (Space Form)

variable {n : ℕ} {T : ℝ} {G : ℕ → ℝ → Space n → Form n}

/-- The quadratic form of the curvature passes to limits of metrics. -/
theorem tendsto_apply_curvature {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} {l : Filter ι} {F : ι → E → E →L[ℝ] E →L[ℝ] ℝ}
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {V : Set E} {x : E} (h : TendstoNear l F g x)
    (hF : ∀ᶠ i in l, IsMetricOn (F i) V) (hg : IsMetricOn g V) (hx : x ∈ V) (u v : E) :
    Tendsto (fun i => F i x (curvature (F i) x u v v) u) l
      (𝓝 (g x (curvature g x u v v) u)) := by
  rw [hg.apply_curvature_eq_jet hx]
  refine Tendsto.congr' (hF.mono fun i hi => (hi.apply_curvature_eq_jet hx u v).symm) ?_
  have hj : Tendsto (fun i => (metricJet2 (F i) x, u, v)) l (𝓝 (metricJet2 g x, u, v)) :=
    (h.tendsto_apply.prodMk_nhds (h.fderiv.tendsto_apply.prodMk_nhds
      h.fderiv.fderiv.tendsto_apply)).prodMk_nhds tendsto_const_nhds
  have hc : ContinuousAt (fun p : MetricJet2 E × E × E => jetCurvatureForm p.1 p.2.1 p.2.2)
      (metricJet2 g x, u, v) := continuousAt_jetCurvatureForm (hg.isInvertible hx)
  have h' := hc.tendsto.comp hj
  simp only [Function.comp_def] at h'
  exact h'

/-- **Flows from nearly standard caps have limits** on every interval of time that begins at `0`:
flows on exhausting balls with initial metrics tending to the cap, bounded derivatives of the
curvature and asymptotically non-negative curvature. -/
theorem exists_subseq_capFlows {I : Set ℝ} (hI : I.OrdConnected) (h0 : (0 : ℝ) ∈ I)
    (hI0 : I ⊆ Ici 0) {τ₁ : ℝ} (hτ₁ : τ₁ ∈ I) (hτ₁0 : 0 < τ₁)
    (hflow : ∀ τ ∈ I, 0 < τ → ∀ r : ℝ,
      ∀ᶠ k in atTop, Coord.IsFlowOn (G k) (Icc 0 τ) (Metric.ball 0 r))
    (hinit : ∀ K, IsCompact K → ∀ l, TendstoUniformlyOn (fun k => iteratedFDeriv ℝ l (G k 0))
      (iteratedFDeriv ℝ l (StandardCap.capCoord (E := Space n))) atTop K)
    (hbound : ∀ τ ∈ I, 0 < τ → ∀ m, ∃ C, ∀ r : ℝ, ∀ᶠ k in atTop,
      ∀ t ∈ Icc 0 τ, ∀ y ∈ Metric.ball 0 r, Coord.derivSq (G k t) m y ≤ C)
    (hcurv : ∀ τ ∈ I, 0 < τ → ∀ r : ℝ, ∀ ε > 0, ∀ᶠ k in atTop, ∀ t ∈ Icc 0 τ,
      ∀ y ∈ Metric.ball 0 r,
      ∀ u v, -(ε * (G k t y u u * G k t y v v)) ≤ G k t y (curvature (G k t) y u v v) u) :
    ∃ (φ : ℕ → ℕ) (H : ℝ → Space n → Form n), StrictMono φ ∧ Coord.IsFlowOn H I univ ∧
      H 0 = StandardCap.capCoord ∧
      (∀ t ∈ I, ∀ y u v, 0 ≤ H t y (curvature (H t) y u v v) u) ∧
      (∀ τ ∈ I, ∀ m, ∃ C, ∀ t ∈ Icc 0 τ, ∀ y, Coord.derivSq (H t) m y ≤ C) ∧
      (∀ τ ∈ I, 0 < τ → ∀ K, IsCompact K → ∀ l,
        TendstoUniformlyOn (fun k (p : ℝ × Space n) => iteratedFDeriv ℝ l (G (φ k) p.1) p.2)
          (fun p => iteratedFDeriv ℝ l (H p.1) p.2) atTop (Icc 0 τ ×ˢ K)) ∧
      ∀ t ∈ I, ∀ y, TendstoNear atTop (fun k => G (φ k) t) (H t) y := by
  set B : ℕ → Set (Space n) := fun a => Metric.ball 0 (a + 1) with hB
  have hI' : I.Nontrivial := nontrivial_of_mem_mem_ne h0 hτ₁ hτ₁0.ne
  have hmax : ∀ t ∈ I, max t τ₁ ∈ I ∧ 0 < max t τ₁ := fun t ht =>
    ⟨max_rec' (· ∈ I) ht hτ₁, lt_max_of_lt_right hτ₁0⟩
  have hflowI : ∀ (r : ℝ) b τ, b < τ → Icc b τ ⊆ I →
      ∀ᶠ k in atTop, Coord.IsFlowOn (G k) (Icc b τ) (Metric.ball 0 r) := fun r b τ hbτ hsub => by
    have hb : (0 : ℝ) ≤ b := hI0 (hsub (left_mem_Icc.2 hbτ.le))
    exact (hflow τ (hsub (right_mem_Icc.2 hbτ.le)) (hb.trans_lt hbτ) r).mono fun k hk =>
      hk.mono (Icc_subset_Icc_left hb)
  have hmet : ∀ (r : ℝ) (t : ℝ), ∀ᶠ k in atTop, IsMetricOn (G k t) (Metric.ball 0 r) := fun r t =>
    (hflow _ hτ₁ hτ₁0 r).mono fun k hk => hk.isMetricOn t
  have hcap := StandardCap.isMetricOn_capCoord (E := Space n)
  obtain ⟨φ, L, hφ, hL, hlim⟩ := Coord.exists_subseq_flows (G := fun i _ => G i) (B := B)
    hI hI' h0 (fun a => Metric.isOpen_ball) (fun a => hflowI _)
    (fun a K _ hK => by
      obtain ⟨c, hc, hc'⟩ := Coord.exists_bounds_of_isMetricOn hcap hK (subset_univ K)
      refine ⟨c / 2, half_pos hc, ?_⟩
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hinit K hK 0) (c / 2) (half_pos hc)]
        with k hk y hy v
      have h1 := hk y hy
      rw [dist_eq_norm, iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp,
        Function.comp_apply, Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map] at h1
      have h2 := (StandardCap.capCoord y - G k 0 y).le_opNorm₂ v v
      rw [_root_.sub_apply, _root_.sub_apply, Real.norm_eq_abs] at h2
      have h3 := (hc' y hy v).1
      have h4 := (le_abs_self _).trans (h2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1.le (norm_nonneg v)) (norm_nonneg v)))
      nlinarith)
    (fun a K _ hK l => by
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
        ((contDiffOn_univ.1 hcap.contDiffOn).continuous_iteratedFDeriv
          (m := l) (WithTop.coe_le_coe.2 le_top)).continuousOn
      refine ⟨C + 1, ?_⟩
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hinit K hK l) 1 one_pos] with k hk y hy
      have h1 := hk y hy
      rw [dist_eq_norm, norm_sub_rev] at h1
      linarith [hC y hy, norm_le_insert' (iteratedFDeriv ℝ l (G k 0) y)
        (iteratedFDeriv ℝ l (StandardCap.capCoord (E := Space n)) y)])
    (fun a b τ hsub K hKB hK m => by
      rcases lt_or_ge τ b with h | h
      · exact ⟨0, Eventually.of_forall fun k t ht => absurd (ht.1.trans ht.2) h.not_ge⟩
      obtain ⟨hτ, hτ0⟩ := hmax _ (hsub (right_mem_Icc.2 h))
      obtain ⟨C, hC⟩ := hbound _ hτ hτ0 m
      refine ⟨(n : ℝ) ^ 2 * C, ?_⟩
      filter_upwards [hC (a + 1), hflow _ hτ hτ0 (a + 1)] with k hk hk' t ht y hy
      exact (Coord.compSq_covIter_ricComp_le (hk'.isMetricOn t) (hKB hy) m).trans
        (mul_le_mul_of_nonneg_left (hk t ⟨(hI0 (hsub (left_mem_Icc.2 h))).trans ht.1,
          ht.2.trans (le_max_left _ _)⟩ y (hKB hy)) (by positivity)))
  -- the limits on different balls agree
  have hval : ∀ a, ∀ t ∈ I, ∀ y ∈ B a,
      Tendsto (fun k => G (φ k) t y) atTop (𝓝 (L a t y)) := by
    intro a t ht y hy
    obtain ⟨b, τ, hbτ, htI, hsub, -⟩ :=
      SmoothLimit.exists_Icc_mem_nhdsWithin hI hI' ht
    have h := (hlim a b τ hbτ hsub {y} (singleton_subset_iff.2 hy) isCompact_singleton 0).tendsto_at
      (show (t, y) ∈ Icc b τ ×ˢ {y} from ⟨htI, rfl⟩)
    simpa [Function.comp_def, iteratedFDeriv_zero_eq_comp] using
      ((continuousMultilinearCurryFin0 ℝ (Space n) (Form n)).continuous.tendsto _).comp h
  let a₀ : Space n → ℕ := fun y => ⌈‖y‖⌉₊
  have ha₀ : ∀ y, y ∈ B (a₀ y) := fun y => by
    simp only [B, mem_ball_zero_iff]
    linarith [Nat.le_ceil ‖y‖]
  classical
  let s : ℝ → ℝ := fun t => if t ∈ I then t else 0
  have hs : ∀ t, s t ∈ I := fun t => by
    simp only [s]
    split_ifs with h
    exacts [h, h0]
  set H : ℝ → Space n → Form n := fun t y => L (a₀ y) (s t) y
  have heq : ∀ a t, EqOn (H t) (L a (s t)) (B a) := fun a t y hy =>
    tendsto_nhds_unique (hval _ _ (hs t) y (ha₀ y)) (hval a _ (hs t) y hy)
  have hHm : ∀ t, IsMetricOn (H t) (univ : Set (Space n)) := fun t =>
    { isOpen := isOpen_univ
      contDiffOn := fun y _ => (((((hL (a₀ y)).isMetricOn (s t)).contDiffOn).contDiffAt
        (Metric.isOpen_ball.mem_nhds (ha₀ y))).congr_of_eventuallyEq
          ((heq (a₀ y) t).eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds (ha₀ y)))).contDiffWithinAt
      symm := fun y u v => ((hL (a₀ y)).isMetricOn (s t)).symm y u v
      pos := fun y _ u hu => ((hL (a₀ y)).isMetricOn (s t)).pos y (ha₀ y) u hu }
  have hsid : ∀ t ∈ I, s t = t := fun t ht => if_pos ht
  have hHflow : Coord.IsFlowOn H (I) univ :=
    Coord.IsFlowOn.of_locally hHm fun y _ =>
      ⟨B (a₀ y), L (a₀ y), ha₀ y, hL _, fun t ht z hz => by rw [heq (a₀ y) t hz, hsid t ht]⟩
  -- the convergence
  have hconv : ∀ a b τ, b < τ → Icc b τ ⊆ I → ∀ K ⊆ B a, IsCompact K → ∀ l,
      TendstoUniformlyOn (fun k (p : ℝ × Space n) => iteratedFDeriv ℝ l (G (φ k) p.1) p.2)
        (fun p => iteratedFDeriv ℝ l (H p.1) p.2) atTop (Icc b τ ×ˢ K) :=
    fun a b τ hbτ hsub K hK hKc l => (hlim a b τ hbτ hsub K hK hKc l).congr_right fun p hp => by
      have := (((heq a p.1).eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds (hK hp.2))).iteratedFDeriv
        ℝ l).eq_of_nhds
      rw [hsid p.1 (hsub hp.1)] at this
      exact this.symm
  have hnear : ∀ t ∈ I, ∀ y, TendstoNear atTop (fun k => G (φ k) t) (H t) y := by
    intro t ht y
    refine ((SmoothLimit.tendstoNear_slices (f := fun k => G (φ k)) hI hI'
      (Metric.isOpen_ball (x := (0 : Space n)) (ε := a₀ y + 1))
      (fun b τ hbτ hsub => (hφ.tendsto_atTop.eventually (hflowI _ b τ hbτ hsub)).mono
        fun k hk => hk.contDiffOn)
      (fun r _ => (hHm r).contDiffOn.mono (subset_univ _))
      (fun l => ((SmoothLimit.contDiffOn_iteratedFDeriv_slice
        (uniqueDiffOn_convex hI.convex ((nonempty_Ioo.2 hτ₁0).mono
          (interior_maximal (Ioo_subset_Icc_self.trans (hI.out h0 hτ₁)) isOpen_Ioo))) isOpen_univ hHflow.contDiffOn
          l).continuousOn).mono (prod_mono subset_rfl (subset_univ _)))
      (hconv (a₀ y)) ht (ha₀ y)).1).comp_tendsto (σ := fun k : ℕ => (k, t))
      (tendsto_id.prodMk (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_const_nhds (Eventually.of_forall fun _ => ht)))
      (Eventually.of_forall fun k => rfl)
  refine ⟨φ, H, hφ, hHflow, ?_, fun t ht y u v => ?_, fun τ hτI m => ?_, fun τ hτI hτ0 K hK l => ?_,
    hnear⟩
  · funext y
    refine tendsto_nhds_unique ((hnear 0 h0 y).tendsto_apply) ?_
    have h := (hinit {y} isCompact_singleton 0).tendsto_at (mem_singleton y)
    simpa [Function.comp_def, iteratedFDeriv_zero_eq_comp] using
      (((continuousMultilinearCurryFin0 ℝ (Space n) (Form n)).continuous.tendsto _).comp
        h).comp hφ.tendsto_atTop
  · obtain ⟨hτ, hτ0⟩ := hmax t ht
    have hy : y ∈ Metric.ball (0 : Space n) (‖y‖ + 1) := mem_ball_zero_iff.2 (lt_add_one _)
    have hlim' := tendsto_apply_curvature (hnear t ht y)
      (hφ.tendsto_atTop.eventually (hmet (‖y‖ + 1) t))
      ⟨Metric.isOpen_ball, (hHm t).contDiffOn.mono (subset_univ _), (hHm t).symm,
        fun z _ w hw => (hHm t).pos z (mem_univ z) w hw⟩ hy u v
    have hp := (hnear t ht y).tendsto_apply
    have hev : ∀ w, Tendsto (fun k => G (φ k) t y w w) atTop (𝓝 (H t y w w)) := fun w =>
      ((((ContinuousLinearMap.apply ℝ ℝ w).comp
        (ContinuousLinearMap.apply ℝ (Space n →L[ℝ] ℝ) w))).continuous.tendsto _).comp hp
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hd : 0 < H t y u u * H t y v v + 1 := by
      have hn : ∀ w, 0 ≤ H t y w w := fun w => by
        rcases eq_or_ne w 0 with rfl | hw
        exacts [by simp, ((hHm t).pos y (mem_univ y) w hw).le]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (hn u) (hn v)) one_pos
    have h := le_of_tendsto_of_tendsto (((hev u).mul (hev v)).const_mul
      (ε / (H t y u u * H t y v v + 1))).neg hlim'
      ((hφ.tendsto_atTop.eventually (hcurv _ hτ hτ0 (‖y‖ + 1) _ (div_pos hε hd))).mono
        fun k hk => hk t ⟨hI0 ht, le_max_left _ _⟩ y hy u v)
    have h' : ε / (H t y u u * H t y v v + 1) * (H t y u u * H t y v v) ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hd]
      nlinarith
    linarith
  · obtain ⟨hτ', hτ'0⟩ := hmax τ hτI
    obtain ⟨C, hC⟩ := hbound _ hτ' hτ'0 m
    refine ⟨C, fun t ht y => ?_⟩
    have htI : t ∈ I := hI.out h0 hτI ht
    have hy : y ∈ Metric.ball (0 : Space n) (‖y‖ + 1) := mem_ball_zero_iff.2 (lt_add_one _)
    exact le_of_tendsto (Coord.tendstoNear_derivSq (hnear t htI y)
      (hφ.tendsto_atTop.eventually (hmet (‖y‖ + 1) t))
      ⟨Metric.isOpen_ball, (hHm t).contDiffOn.mono (subset_univ _), (hHm t).symm,
        fun z _ w hw => (hHm t).pos z (mem_univ z) w hw⟩ hy m).tendsto_apply
      ((hφ.tendsto_atTop.eventually (hC (‖y‖ + 1))).mono fun k hk =>
        hk t ⟨ht.1, ht.2.trans (le_max_left _ _)⟩ y hy)
  · obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
    exact hconv ⌈R⌉₊ 0 τ hτ0 (hI.out h0 hτI) K
      (hR.trans (Metric.ball_subset_ball ((Nat.le_ceil R).trans (le_add_of_nonneg_right zero_le_one)))) hK l

/-- **A limit of flows from nearly standard caps is a standard solution.** -/
theorem exists_isStandardSolution_of_tendsto (hT : 0 < T)
    (hflow : ∀ τ ∈ Ioo 0 T, ∀ r : ℝ, ∀ᶠ k in atTop, Coord.IsFlowOn (G k) (Icc 0 τ) (Metric.ball 0 r))
    (hinit : ∀ K, IsCompact K → ∀ l, TendstoUniformlyOn (fun k => iteratedFDeriv ℝ l (G k 0))
      (iteratedFDeriv ℝ l (StandardCap.capCoord (E := Space n))) atTop K)
    (hbound : ∀ τ ∈ Ioo 0 T, ∀ m, ∃ C, ∀ r : ℝ, ∀ᶠ k in atTop,
      ∀ t ∈ Icc 0 τ, ∀ y ∈ Metric.ball 0 r, Coord.derivSq (G k t) m y ≤ C)
    (hcurv : ∀ τ ∈ Ioo 0 T, ∀ r : ℝ, ∀ ε > 0, ∀ᶠ k in atTop, ∀ t ∈ Icc 0 τ, ∀ y ∈ Metric.ball 0 r,
      ∀ u v, -(ε * (G k t y u u * G k t y v v)) ≤ G k t y (curvature (G k t) y u v v) u) :
    ∃ (φ : ℕ → ℕ) (H : ℝ → Space n → Form n), StrictMono φ ∧ IsStandardSolution H T ∧
      ∀ τ ∈ Ioo 0 T, ∀ K, IsCompact K → ∀ l,
        TendstoUniformlyOn (fun k (p : ℝ × Space n) => iteratedFDeriv ℝ l (G (φ k) p.1) p.2)
          (fun p => iteratedFDeriv ℝ l (H p.1) p.2) atTop (Icc 0 τ ×ˢ K) := by
  have hT2 : T / 2 ∈ Ico 0 T := ⟨by linarith, by linarith⟩
  obtain ⟨φ, H, hφ, hH, h0, hnn, hbd, hlim, -⟩ := exists_subseq_capFlows ordConnected_Ico
    ⟨le_rfl, hT⟩ Ico_subset_Ici_self hT2 (by linarith) (fun τ hτ hτ0 => hflow τ ⟨hτ0, hτ.2⟩) hinit
    (fun τ hτ hτ0 => hbound τ ⟨hτ0, hτ.2⟩) fun τ hτ hτ0 => hcurv τ ⟨hτ0, hτ.2⟩
  refine ⟨φ, H, hφ, ⟨hT, hH, h0, hnn, fun τ hτ m => ?_⟩, fun τ hτ => hlim τ ⟨hτ.1.le, hτ.2⟩ hτ.1⟩
  obtain ⟨C, hC⟩ := hbd _ ⟨hT2.1.trans (le_max_right τ _), max_lt hτ hT2.2⟩ m
  exact ⟨C, fun t ht => hC t ⟨ht.1, ht.2.trans (le_max_left _ _)⟩⟩

end Riemannian

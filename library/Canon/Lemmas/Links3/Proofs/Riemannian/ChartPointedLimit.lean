/-
Pointed limits of Riemannian metrics in charts and through embeddings.
-/
import Canon.Lemmas.Links3.Riemannian.PointedLimit
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Canon.Lemmas.Riemannian.Geometrisation.PointedEmbeddings

/-!
# Pointed limits in charts

A sequence of metrics with base points on a manifold converges in the sense of
`Riemannian.IsChartPointedLimit` when charts of the limit are limits of parametrisations.  For a
connected complete limit this is the convergence of Cheeger and Gromov through maps from the limit.

## Main results

* `Published3.Links.ChartPointedLimit.isPointedLimit`: a connected complete limit in charts is a
  pointed limit.
* `Published3.Links.ChartPointedLimit.exists_isChartPointedLimit`: a pointed limit is one in charts.
* `Published3.Links.ChartPointedLimit.isPointedLimit_iff`: the two notions agree for connected
  complete limits.
-/

open Set Filter Bundle SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Published3.Links.ChartPointedLimit

universe u

variable {n : ℕ} {H : Type u} [TopologicalSpace H] [T2Space H]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) H] [IsManifold (𝓡 n) ∞ H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {gM : ℕ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {x : ℕ → M}
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : H => TangentSpace (𝓡 n) x)} {p : H}

/-- A connected complete Riemannian manifold is a countable union of compact balls. -/
theorem sigmaCompactSpace [ConnectedSpace H] (hg : _root_.Riemannian.IsComplete g) :
    SigmaCompactSpace H := by
  obtain ⟨p⟩ := (inferInstance : Nonempty H)
  refine ⟨_, fun m : ℕ => _root_.Riemannian.isCompact_setOf_riemannianEDist_le g hg p m,
    eq_univ_of_forall fun y => ?_⟩
  have hy := _root_.Riemannian.riemannianEDist_ne_top_of_preconnected g p y
  obtain ⟨m, hm⟩ := exists_nat_ge (ENNReal.toReal
    (letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 n) p y))
  exact mem_iUnion.2 ⟨m, (ENNReal.ofReal_toReal hy).symm.trans_le (ENNReal.ofReal_le_ofReal hm)⟩

/-- **A connected complete limit in charts is a pointed limit.** -/
theorem isPointedLimit [ConnectedSpace H] {κ : Type*}
    {e : κ → OpenPartialHomeomorph H (EuclideanSpace ℝ (Fin n))}
    {ψ : ℕ → κ → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M}
    (h : _root_.Riemannian.IsChartPointedLimit gM x g p e ψ)
    (hg : _root_.Riemannian.IsComplete g) :
    Riemannian.IsPointedLimit atTop (fun i => gM i) x g p := by
  have := sigmaCompactSpace hg
  have : Nonempty M := ⟨x 0⟩
  obtain ⟨o, hpo, hbase⟩ := h.exists_base
  obtain ⟨F, hFp, hF⟩ := exists_isChartApproxAt_univ (l := atTop) (ψ := ψ)
    (fun b => contMDiffOn_of_mem_maximalAtlas (h.mem_maximalAtlas b)) h.eventually_mem_source
    h.tendstoNear_transition h.iUnion_source hpo
  have hFex : ∀ y : H, ∃ a, y ∈ (e a).source ∧ IsChartApproxAt atTop ψ e F a y := fun y => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 (h.iUnion_source.ge (mem_univ y))
    exact ⟨a, ha, hF y a ha⟩
  have hsm : ∀ K : Set H, IsCompact K → ∀ᶠ i in atTop, ∀ y ∈ K,
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ (F i) y ∧ Function.Bijective (mfderiv (𝓡 n) (𝓡 n) (F i) y) :=
    fun K hK => eventually_bijective_mfderiv_of_isChartApproxAt h.mem_maximalAtlas
      h.symm_mem_maximalAtlas hK fun y _ => hFex y
  refine ⟨‹_›, hg, F, hbase.mono fun i hi => (hFp i).trans hi, fun K hK => ?_, fun y => ?_⟩
  · have : LocallyCompactSpace H := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) H
    obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
    filter_upwards [hsm L hL, eventually_injOn_of_isChartApproxAt h.mem_maximalAtlas
      h.symm_mem_maximalAtlas h.eventually_ne hL fun y _ => hFex y] with i hs hi
    exact ⟨interior L, isOpen_interior, hKL, hi.mono interior_subset,
      Riemannian.isLocalDiffeomorphOn_interior hs⟩
  · refine (tendstoSmoothlyOn_iff_tendstoNear (chartAt _ y).open_target).2
      ⟨_root_.Riemannian.contDiffOn_chartMetric g (chart_mem_atlas _ y), fun z hz => ?_⟩
    obtain ⟨W, hW, hev⟩ := Riemannian.eventually_eqOn_pullbackMetric (g := gM)
      (fun K hK => (hsm K hK).mono fun i hi y hy => (hi y hy).1)
      (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) y) hz
    obtain ⟨a, ha, hFa⟩ := hFex ((chartAt _ y).symm z)
    have hT := _root_.Riemannian.tendstoNear_chartMetric_comapForm g gM hFa (h.mem_maximalAtlas a)
      ha (fun i => h.symm_mem_maximalAtlas i a) (h.tendstoNear_metric a _ ((e a).map_source ha))
      (IsManifold.chart_mem_maximalAtlas y) ((chartAt _ y).map_target hz)
    rw [(chartAt _ y).right_inv hz] at hT
    exact hT.congr hW (hev.mono fun i hi w hw => (hi hw).symm) fun _ _ => rfl

/-- The maps to the members of the sequence keep a compact set at bounded distance from the base
points. -/
theorem exists_forall_mem_ball [ConnectedSpace H] (hg : _root_.Riemannian.IsComplete g)
    {φ : ℕ → H → M} (hφ : Riemannian.IsPointedConvergence atTop gM x g p φ) {L : Set H}
    (hL : IsCompact L) :
    ∃ R, ∀ᶠ i in atTop, ∀ y ∈ L, φ i y ∈ _root_.Riemannian.ball (gM i) (x i) R := by
  let _ : RiemannianBundle (fun x : H => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun x : H => TangentSpace (𝓡 n) x) := _root_.Riemannian.isContinuousRiemannianBundle g
  have : LocallyCompactSpace H := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) H
  obtain ⟨m, hm⟩ : ∃ m : ℕ, L ⊆ {y | Manifold.riemannianEDist (𝓡 n) p y < ENNReal.ofReal m} := by
    refine hL.elim_directed_cover _ (fun m => Manifold.isOpen_setOf_riemannianEDist_lt p _)
      (fun y _ => ?_) (directed_of_isDirected_le fun a b hab y hy => hy.trans_le
        (ENNReal.ofReal_le_ofReal (Nat.cast_le.2 hab)))
    have hy := _root_.Riemannian.riemannianEDist_ne_top_of_preconnected g p y
    obtain ⟨m, hm⟩ := exists_nat_gt (Manifold.riemannianEDist (𝓡 n) p y).toReal
    exact mem_iUnion.2 ⟨m, (ENNReal.lt_ofReal_iff_toReal_lt hy).2 hm⟩
  obtain ⟨L', hL', hKL'⟩ := exists_compact_superset
    (_root_.Riemannian.isCompact_setOf_riemannianEDist_le g hg p m)
  refine ⟨2 * m, ?_⟩
  filter_upwards [hφ.apply_base, hφ.eventually_exists_openPartialHomeomorph hL',
    hφ.eventually_abs_sub_le hL' one_pos] with i hb ⟨Φ, hΦ, he, hs⟩ hi y hy
  have h1 := _root_.Riemannian.riemannianEDist_map_le (g := g) (h := gM i) (Φ := Φ) (p := p)
    (R := ENNReal.ofReal m) (q := y) hs zero_le_two (fun w hw v => by
      have h2 := (abs_le.1 (hi w (interior_subset (hΦ ▸ hw)) v)).2
      have h3 : 0 ≤ g.inner w v v := _root_.Riemannian.Global.inner_apply_self_nonneg w v
      change _root_.Riemannian.comapForm Φ (gM i) w v v ≤ _
      rw [he]
      linarith) (fun w hw => hΦ ▸ hKL' hw.le) (hm hy)
  rw [he, hb] at h1
  refine h1.trans_lt ?_
  rw [ENNReal.ofReal_mul zero_le_two]
  exact ENNReal.mul_lt_mul_right (by simp) ENNReal.ofReal_ne_top (hm hy)

/-- **A pointed limit is a limit in charts.** -/
theorem exists_isChartPointedLimit (h : Riemannian.IsPointedLimit atTop (fun i => gM i) x g p) :
    ∃ (e : H → OpenPartialHomeomorph H (EuclideanSpace ℝ (Fin n)))
      (ψ : ℕ → H → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M),
      _root_.Riemannian.IsChartPointedLimit gM x g p e ψ := by
  classical
  obtain ⟨hconn, hg, φ, hφ⟩ := h
  have : LocallyCompactSpace H := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) H
  choose L hL hLy using fun y : H => exists_compact_mem_nhds y
  let P : ℕ → H → Prop := fun i y => ∃ Φ : OpenPartialHomeomorph H M, Φ.source = interior (L y) ∧
    ⇑Φ = φ i ∧ ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source ∧ ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ.symm Φ.target
  have hP : ∀ y, ∀ᶠ i in atTop, P i y := fun y => by
    filter_upwards [hφ.eventually_exists_openPartialHomeomorph (hL y),
      hφ.eventually_bijective_mfderiv (hL y)] with i ⟨Φ, hΦ, he, hs⟩ hi
    refine ⟨Φ, hΦ, he, hs, fun z hz => ?_⟩
    have hw := Φ.map_target hz
    exact (Φ.contMDiffAt_symm_of_bijective_mfderiv hz (by simp)
      (hs.contMDiffAt (Φ.open_source.mem_nhds hw))
      (he ▸ hi _ (interior_subset (hΦ ▸ hw)))).contMDiffWithinAt
  let e : H → OpenPartialHomeomorph H (EuclideanSpace ℝ (Fin n)) := fun y =>
    (chartAt _ y).restr (interior (L y))
  have he : ∀ y, e y ∈ IsManifold.maximalAtlas (𝓡 n) ∞ H := fun y =>
    restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas y) isOpen_interior
  have hes : ∀ y, (e y).source = (chartAt (EuclideanSpace ℝ (Fin n)) y).source ∩ interior (L y) :=
    fun y => (chartAt _ y).restr_source' _ isOpen_interior
  have hey : ∀ y, y ∈ (e y).source := fun y =>
    (hes y).ge ⟨mem_chart_source _ y, mem_interior_iff_mem_nhds.2 (hLy y)⟩
  have heL : ∀ y, ∀ z ∈ (e y).target, (e y).symm z ∈ interior (L y) := fun y z hz =>
    ((hes y).le ((e y).map_target hz)).2
  let ψ : ℕ → H → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M := fun i y =>
    if h : P i y then (e y).symm ≫ₕ h.choose else (chartAt _ (x i)).symm
  have hψ : ∀ y, ∀ᶠ i in atTop, (ψ i y).source = (e y).target ∧ ⇑(ψ i y) = φ i ∘ (e y).symm := by
    intro y
    filter_upwards [hP y] with i hi
    simp only [ψ, dif_pos hi]
    refine ⟨?_, by rw [OpenPartialHomeomorph.coe_trans, hi.choose_spec.2.1]⟩
    rw [OpenPartialHomeomorph.trans_source, hi.choose_spec.1]
    exact inter_eq_left.2 fun z hz => heL y z hz
  refine ⟨e, ψ, he, ?_, fun i y => ?_, fun b z hz => ?_, fun a b y ha hb => ?_,
    fun a c z hz z' hz' hne => ?_, fun a z hz => ?_, ⟨p, hey p, ?_⟩, fun a z hz => ?_⟩
  · exact eq_univ_of_forall fun y => mem_iUnion.2 ⟨y, hey y⟩
  · by_cases hi : P i y
    · simp only [ψ, dif_pos hi]
      obtain ⟨-, -, h1, h2⟩ := hi.choose_spec
      refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
      · exact (contMDiffOn_of_mem_maximalAtlas (he y)).comp (h2.mono fun z hz => hz.1)
          fun z hz => hz.2
      · exact h1.comp ((contMDiffOn_symm_of_mem_maximalAtlas (he y)).mono fun z hz => hz.1)
          fun z hz => hz.2
    · simp only [ψ, dif_neg hi]
      exact IsManifold.chart_mem_maximalAtlas (x i)
  · filter_upwards [(hψ b).prod_mk ((e b).open_target.mem_nhds hz)] with q hq
    exact hq.1.1.ge hq.2
  · have hW := (e b).symm.isOpen_inter_preimage (e a).open_source
    have hy : e b y ∈ (e b).target ∩ (e b).symm ⁻¹' (e a).source :=
      ⟨(e b).map_source hb, by rwa [mem_preimage, (e b).left_inv hb]⟩
    have key : ∀ᶠ i in atTop, ∀ w ∈ (e b).target ∩ (e b).symm ⁻¹' (e a).source,
        ψ i b w ∈ (ψ i a).target ∧ (ψ i a).symm (ψ i b w) = e a ((e b).symm w) := by
      filter_upwards [hψ a, hψ b] with i hia hib w hw
      have h1 : e a ((e b).symm w) ∈ (ψ i a).source := hia.1.ge ((e a).map_source hw.2)
      have h2 : ψ i b w = ψ i a (e a ((e b).symm w)) := by
        rw [hia.2, hib.2, Function.comp_apply, Function.comp_apply, (e a).left_inv hw.2]
      rw [h2]
      exact ⟨(ψ i a).map_source h1, (ψ i a).left_inv h1⟩
    refine ⟨?_, (tendstoNear_const hW hy (contMDiffOn_iff_contDiffOn.1
      ((contMDiffOn_of_mem_maximalAtlas (he a)).comp ((contMDiffOn_symm_of_mem_maximalAtlas
        (he b)).mono inter_subset_left) fun w hw => hw.2))).congr (hW.mem_nhds hy)
      (key.mono fun i hi w hw => (hi w hw).2) fun _ _ => rfl⟩
    filter_upwards [key.prod_mk (hW.mem_nhds hy)] with q hq
    exact (hq.1 _ hq.2).1
  · have h1 : ∀ᶠ w in 𝓝 (z, z'), (e a).symm w.1 ≠ (e c).symm w.2 :=
      (ContinuousAt.ne_iff_eventually_ne
        (ContinuousAt.comp (x := (z, z')) ((e a).continuousAt_symm hz) continuousAt_fst)
        (ContinuousAt.comp (x := (z, z')) ((e c).continuousAt_symm hz') continuousAt_snd)).1 hne
    filter_upwards [((hψ a).and ((hψ c).and (hφ.exists_isOpen _ ((hL a).union (hL c))))).prod_mk
      (h1.and (prod_mem_nhds ((e a).open_target.mem_nhds hz) ((e c).open_target.mem_nhds hz')))]
      with q ⟨⟨ha, hc, U, _, hU, hinj, _⟩, hq, hq1, hq2⟩ heq
    rw [ha.2, hc.2] at heq
    exact hq (hinj (hU (Or.inl (interior_subset (heL a _ hq1))))
      (hU (Or.inr (interior_subset (heL c _ hq2)))) heq)
  · refine (((tendstoSmoothlyOn_iff_tendstoNear (chartAt _ a).open_target).1 (hφ.tendsto a)).2 z
      hz.1).congr ((e a).open_target.mem_nhds hz) ((hψ a).mono fun i hi w _ => ?_) fun _ _ => rfl
    change Riemannian.pullbackMetric (gM i) (ψ i a) w = _
    rw [hi.2]
    rfl
  · filter_upwards [hψ p, hφ.apply_base] with i hi hb
    rw [hi.2, Function.comp_apply, (e p).left_inv (hey p), hb]
  · obtain ⟨R, hR⟩ := exists_forall_mem_ball hg hφ (hL a)
    refine ⟨R, ?_⟩
    filter_upwards [((hψ a).and hR).prod_mk ((e a).open_target.mem_nhds hz)] with q hq
    rw [hq.1.1.2]
    exact hq.1.2 _ (interior_subset (heL a _ hq.2))

/-- **The two notions agree** for connected complete limits. -/
theorem isPointedLimit_iff : Riemannian.IsPointedLimit atTop (fun i => gM i) x g p ↔
    ConnectedSpace H ∧ _root_.Riemannian.IsComplete g ∧
      ∃ (κ : Type u) (e : κ → OpenPartialHomeomorph H (EuclideanSpace ℝ (Fin n)))
        (ψ : ℕ → κ → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M),
        _root_.Riemannian.IsChartPointedLimit gM x g p e ψ :=
  ⟨fun h => ⟨h.1, h.2.1, H, exists_isChartPointedLimit h⟩,
    fun ⟨_, hg, _, _, _, h⟩ => isPointedLimit h hg⟩

end Published3.Links.ChartPointedLimit

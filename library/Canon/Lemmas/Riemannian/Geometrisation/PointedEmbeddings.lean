/-
Compact parts of a pointed limit embed almost isometrically.
-/
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Canon.Lemmas.Riemannian.Geometrisation.MetricPointedLimit

/-!
# Embeddings of compact parts of a pointed limit

Let `(H, g, p)` be the pointed limit of `(M, gM i, x i)`.

* `Riemannian.IsChartPointedLimit.hasConstantCurvature`: if on each ball about the base points the
  sectional curvatures tend to `k`, then `g` has constant curvature `k`.
* `Riemannian.IsChartPointedLimit.exists_embeddings`: about each compact set there are maps into
  `M`, eventually embeddings, that pull `gM i` back to forms converging to `g` with all
  derivatives, are almost isometric, take the base point near the base points and keep the set at
  bounded distance from them.
-/

open Set Filter Bundle Function SmoothConvergence
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

/-- Forms near a positive one lie, up to any factor, between its multiples. -/
theorem eventually_mem_Icc_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {B₀ : E →L[ℝ] E →L[ℝ] ℝ} (hB₀ : ∀ u, u ≠ 0 → 0 < B₀ u u) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ B in 𝓝 (B₀, B₀), ∀ u, B.1 u u ∈ Icc ((1 - ε) * B.2 u u) ((1 + ε) * B.2 u u) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hS : ∀ᶠ B in 𝓝 (B₀, B₀), ∀ u ∈ Metric.sphere (0 : E) 1,
      (1 - ε) * B.2 u u < B.1 u u ∧ B.1 u u < (1 + ε) * B.2 u u := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun u hu => ?_
    have hpos : 0 < B₀ u u := hB₀ u fun h0 => by simp [h0] at hu
    have h1 : Continuous fun p : ((E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ)) × E =>
        p.1.1 p.2 p.2 :=
      ((continuous_fst.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
    have h2 : Continuous fun p : ((E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ)) × E =>
        p.1.2 p.2 p.2 :=
      ((continuous_snd.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
    refine IsOpen.mem_nhds ((isOpen_lt (h2.const_smul (1 - ε)) h1).inter
      (isOpen_lt h1 (h2.const_smul (1 + ε)))) ⟨?_, ?_⟩ <;>
        simp <;> nlinarith
  filter_upwards [hS] with B hB u
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  obtain ⟨h1, h2⟩ := hB (‖u‖⁻¹ • u) (by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h1 h2
  have hpos : 0 < ‖u‖⁻¹ * ‖u‖⁻¹ := by positivity
  constructor <;> nlinarith

variable {κ : Type*} {n : ℕ} {H : Type*} [TopologicalSpace H]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) H] [IsManifold (𝓡 n) ∞ H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {gM : ℕ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {x : ℕ → M}
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : H => TangentSpace (𝓡 n) x)} {p : H}
  {e : κ → OpenPartialHomeomorph H (EuclideanSpace ℝ (Fin n))}
  {ψ : ℕ → κ → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M}

namespace IsChartPointedLimit

/-- **Pinching passes to the pointed limit.** -/
theorem hasConstantCurvature (h : IsChartPointedLimit gM x g p e ψ) {k : ℝ}
    (hpinch : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ y ∈ ball (gM i) (x i) R,
      ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) M, y ∈ c.source → ∀ u v,
        LinearIndependent ℝ ![u, v] →
          |sectionalCurvature (chartMetric (gM i).inner c) (c y) u v - k| < ε) :
    HasConstantCurvature g k := by
  have hmet : ∀ a, IsMetricOn (chartMetric g.inner (e a)) (e a).target := fun a =>
    isMetricOn_chartMetric_of_smooth g (contMDiffOn_of_mem_maximalAtlas (h.mem_maximalAtlas a))
      (contMDiffOn_symm_of_mem_maximalAtlas (h.mem_maximalAtlas a))
  have key : ∀ b, ∀ z ∈ (e b).target, ∀ u v, LinearIndependent ℝ ![u, v] →
      sectionalCurvature (chartMetric g.inner (e b)) z u v = k := by
    intro b z hz u v huv
    have hmi : ∀ i, IsMetricOn (chartMetric (gM i).inner (ψ i b).symm) (ψ i b).source := fun i =>
      isMetricOn_chartMetric_of_smooth (gM i)
        (contMDiffOn_of_mem_maximalAtlas (h.symm_mem_maximalAtlas i b))
        (contMDiffOn_symm_of_mem_maximalAtlas (h.symm_mem_maximalAtlas i b))
    have hzsrc : ∀ᶠ i in atTop, z ∈ (ψ i b).source :=
      (h.eventually_mem_source b z hz).curry.mono fun i hi => hi.self_of_nhds
    have hT := h.tendstoNear_metric b z hz
    refine tendsto_nhds_unique (IsMetricOn.tendsto_sectionalCurvature
      (hzsrc.mono fun i hi => ⟨hmi i, hi⟩) (hmet b) hz hT.tendsto_apply hT.fderiv.tendsto_apply
      hT.fderiv.fderiv.tendsto_apply huv) (Metric.tendsto_nhds.2 fun ε hε => ?_)
    obtain ⟨R, hR⟩ := h.eventually_mem_ball b z hz
    filter_upwards [hzsrc, hR.curry, hpinch R ε hε] with i hi hiR hik
    set y := ψ i b z
    set c := chartAt (EuclideanSpace ℝ (Fin n)) y
    have hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ _
    have hy : y ∈ c.source := mem_chart_source _ _
    obtain ⟨hτ, hp⟩ := pullsBackNear_transition (gM i) (χ' := c.symm) (h.symm_mem_maximalAtlas i b)
      (by simpa using IsManifold.subset_maximalAtlas hc) hi (by simpa using hy)
    have hinj := injective_fderiv_of_pullsBack (hmi i) hi hp
    rw [Real.dist_eq, ← sectionalCurvature_pullback (hmi i) (isMetricOn_chartMetric (gM i) hc) hi
      (c.map_source hy) (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp u v]
    refine hik y hiR.self_of_nhds c hc hy _ _ ?_
    refine LinearIndependent.pair_iff.2 fun a a' hab =>
      LinearIndependent.pair_iff.1 huv a a' (hinj ?_)
    rw [map_add, map_smul, map_smul, map_zero]
    exact hab
  intro c hc y hy u v huv
  obtain ⟨b, hb⟩ := mem_iUnion.1 (h.iUnion_source.ge (mem_univ (c.symm y)))
  obtain ⟨hτ, hp⟩ := pullsBackNear_transition g (χ := c.symm) (χ' := (e b).symm)
    (by simpa using IsManifold.subset_maximalAtlas hc) (by simpa using h.mem_maximalAtlas b) hy
    (by simpa using hb)
  have hm : IsMetricOn (chartMetric g.inner c) c.target := isMetricOn_chartMetric g hc
  have hinj := injective_fderiv_of_pullsBack hm hy hp
  rw [← sectionalCurvature_pullback hm (hmet b) hy ((e b).map_source hb)
    (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp u v]
  refine key b _ ((e b).map_source hb) _ _ (LinearIndependent.pair_iff.2 fun a a' hab =>
    LinearIndependent.pair_iff.1 huv a a' (hinj ?_))
  rw [map_add, map_smul, map_smul, map_zero]
  exact hab

/-- Approximate maps send the base point of the limit close to the base points. -/
theorem eventually_mem_ball_base (h : IsChartPointedLimit gM x g p e ψ) {F : ℕ → H → M} {b : κ}
    (hb : p ∈ (e b).source) (hF : IsChartApproxAt atTop ψ e F b p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, F i p ∈ ball (gM i) (x i) ε := by
  obtain ⟨o, hpo, hx⟩ := h.exists_base
  obtain ⟨hmem, hτ⟩ := h.tendstoNear_transition o b p hpo hb
  have hFo := hF.change hb hmem hτ
  set z := e o p
  have hz : z ∈ (e o).target := (e o).map_source hpo
  have hgc := (h.tendstoNear_metric o z hz).tendsto_prod
  have hC : ∀ᶠ q in atTop ×ˢ 𝓝 z,
      ‖chartMetric (gM q.1).inner (ψ q.1 o).symm q.2‖ ≤ ‖chartMetric g.inner (e o) z‖ + 1 :=
    (hgc.norm.eventually_lt_const (lt_add_one _)).mono fun q hq => hq.le
  obtain ⟨pa, hpa, pb, hpb, hp⟩ :=
    eventually_prod_iff.1 (hC.and (h.eventually_mem_source o z hz))
  obtain ⟨r, hr, hrb⟩ := Metric.nhds_basis_ball.mem_iff.1 hpb
  set C := √(‖chartMetric g.inner (e o) z‖ + 1) + 1
  have hC0 : 0 < C := by positivity
  have hw : ∀ᶠ i in atTop, (ψ i o).symm (F i p) ∈ Metric.ball z (min r (ε / (2 * C))) ∧
      F i p ∈ (ψ i o).target := by
    have h2 : ∀ᶠ q in atTop ×ˢ 𝓝 p, (ψ q.1 o).symm (F q.1 q.2) ∈
        Metric.ball z (min r (ε / (2 * C))) := (hFo.tendsto_prod.eventually
      (prod_mem_prod univ_mem (Metric.ball_mem_nhds z (lt_min hr (by positivity))))).mono
        fun q hq => hq.2
    exact (h2.and hFo.1).curry.mono fun i hi => hi.self_of_nhds
  filter_upwards [hpa, hw, hx] with i hi hwi hxi
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨(gM i).toRiemannianMetric⟩
  set w := (ψ i o).symm (F i p)
  have hwr : w ∈ Metric.ball z r := Metric.ball_subset_ball (min_le_left _ _) hwi.1
  have hseg : segment ℝ z w ⊆ Metric.ball z r :=
    (convex_ball z r).segment_subset (Metric.mem_ball_self hr) hwr
  have h3 := riemannianEDist_le_of_chartMetric_segment (gM i) (h.symm_mem_maximalAtlas i o)
    (y := z) (y' := w) (b := C * ‖w - z‖) (by positivity)
    (fun u hu => (hp hi (hrb (hseg hu))).2) fun u hu => by
      refine ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
        ((chartMetric (gM i).inner (ψ i o).symm u).le_opNorm₂ (w - z) (w - z)))).trans ?_
      have h5 : ‖chartMetric g.inner (e o) z‖ + 1 ≤ C ^ 2 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ ‖chartMetric g.inner (e o) z‖ + 1 by positivity),
          Real.sqrt_nonneg (‖chartMetric g.inner (e o) z‖ + 1)]
      nlinarith [(hp hi (hrb (hseg hu))).1, sq_nonneg ‖w - z‖, norm_nonneg (w - z)]
  rw [hxi, (ψ i o).right_inv hwi.2] at h3
  refine h3.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 ?_)
  have h4 : ‖w - z‖ < ε / (2 * C) := by
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.1 hwi.1).trans_le (min_le_right _ _)
  calc C * ‖w - z‖ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left h4.le hC0.le
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- **Compact parts of a pointed limit embed almost isometrically.** -/
theorem exists_embeddings (h : IsChartPointedLimit gM x g p e ψ) [T2Space H] [T2Space M] {K : Set H}
    (hK : IsCompact K) :
    ∃ (F : ℕ → H → M) (U : Set H), IsOpen U ∧ K ⊆ U ∧
      (∀ᶠ i in atTop, ∃ Φ : OpenPartialHomeomorph H M, ⇑Φ = F i ∧ Φ.source = U ∧
        ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source ∧ ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ.symm Φ.target) ∧
      (∀ ε > 0, ∀ᶠ i in atTop, ∀ y ∈ U, ∀ v : TangentSpace (𝓡 n) y,
        (gM i).inner (F i y) (mfderiv (𝓡 n) (𝓡 n) (F i) y v) (mfderiv (𝓡 n) (𝓡 n) (F i) y v) ∈
          Icc ((1 - ε) * g.inner y v v) ((1 + ε) * g.inner y v v)) ∧
      (∀ c ∈ IsManifold.maximalAtlas (𝓡 n) ∞ H, ∀ z ∈ c.target, c.symm z ∈ U →
        TendstoNear atTop (fun i => chartMetric (comapForm (F i) (gM i)) c)
          (chartMetric g.inner c) z) ∧
      (p ∈ K → ∀ ε > 0, ∀ᶠ i in atTop, F i p ∈ ball (gM i) (x i) ε) ∧
      ∃ R, ∀ᶠ i in atTop, ∀ y ∈ U, F i y ∈ ball (gM i) (x i) R := by
  have : LocallyCompactSpace H := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) H
  have : Nonempty M := ⟨x 0⟩
  obtain ⟨L₀, hL₀, hKL₀⟩ := exists_compact_superset hK
  obtain ⟨F, V, hV, hLV, hF⟩ := exists_isChartApproxAt (l := atTop) (ψ := ψ) (e := e)
    (fun b => contMDiffOn_of_mem_maximalAtlas (h.mem_maximalAtlas b)) h.eventually_mem_source
    h.tendstoNear_transition hL₀ (h.iUnion_source ▸ subset_univ _)
  have hFL : ∀ y ∈ L₀, ∃ b, y ∈ (e b).source ∧ IsChartApproxAt atTop ψ e F b y := fun y hy => by
    obtain ⟨b, hb⟩ := mem_iUnion.1 (h.iUnion_source.ge (mem_univ y))
    exact ⟨b, hb, hF y (hLV hy) b hb⟩
  have hUL : interior L₀ ⊆ L₀ := interior_subset
  refine ⟨F, interior L₀, isOpen_interior, hKL₀, ?_, fun ε hε => ?_, fun c hc z hz hzU => ?_,
    fun hpK ε hε => ?_, ?_⟩
  · have himm : ∀ᶠ i in atTop, ∀ y ∈ L₀, ContMDiffAt (𝓡 n) (𝓡 n) ∞ (F i) y ∧
        Bijective (mfderiv (𝓡 n) (𝓡 n) (F i) y) := by
      refine hL₀.induction_on (p := fun S => ∀ᶠ i in atTop, ∀ y ∈ S,
          ContMDiffAt (𝓡 n) (𝓡 n) ∞ (F i) y ∧ Bijective (mfderiv (𝓡 n) (𝓡 n) (F i) y))
        (Eventually.of_forall fun _ y hy => absurd hy (notMem_empty y))
        (fun s t hst ht => ht.mono fun i hi y hy => hi y (hst hy))
        (fun s t hs ht => by
          filter_upwards [hs, ht] with i hi hi' y hy
          exact hy.elim (hi y) (hi' y)) fun y hy => ?_
      obtain ⟨b, hb, hFb⟩ := hFL y hy
      obtain ⟨O, hO, hyO, -, hev⟩ :=
        hFb.exists_nhds_injOn (h.mem_maximalAtlas b) hb fun i => h.symm_mem_maximalAtlas i b
      exact ⟨O, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hyO), hev.mono fun i hi => hi.2⟩
    filter_upwards [himm, eventually_injOn_of_isChartApproxAt h.mem_maximalAtlas
      h.symm_mem_maximalAtlas h.eventually_ne hL₀ hFL] with i hi hinj
    have : Nonempty H := ⟨p⟩
    have hU : IsOpen (interior L₀) := isOpen_interior
    have hc : ContinuousOn (F i) (interior L₀) := fun y hy =>
      (hi y (hUL hy)).1.continuousAt.continuousWithinAt
    let Φ : OpenPartialHomeomorph H M := OpenPartialHomeomorph.ofContinuousOpenRestrict
      ((hinj.mono hUL).toPartialEquiv (F i) (interior L₀)) hc
      (isOpenMap_iff_nhds_le.2 fun y => by
        rw [show ((hinj.mono hUL).toPartialEquiv (F i) (interior L₀)).source.domRestrict
            ((hinj.mono hUL).toPartialEquiv (F i) (interior L₀)) = F i ∘ Subtype.val from rfl,
          ← Filter.map_map, map_nhds_subtype_val]
        have hy : 𝓝[((hinj.mono hUL).toPartialEquiv (F i) (interior L₀)).source] (y : H) =
            𝓝 (y : H) := hU.nhdsWithin_eq y.2
        rw [hy]
        exact (Manifold.map_nhds_eq_of_bijective_mfderiv ((hi y (hUL y.2)).1.of_le (by simp))
          (hi y (hUL y.2)).2).ge) hU
    have hΦ : ⇑Φ = F i := rfl
    have hΦs : Φ.source = interior L₀ := rfl
    refine ⟨Φ, hΦ, hΦs, fun y hy => (hi y (hUL hy)).1.contMDiffWithinAt, fun z hz => ?_⟩
    have hw := hi _ (hUL (hΦs ▸ Φ.map_target hz))
    exact (Φ.contMDiffAt_symm_of_bijective_mfderiv hz (by simp) (hΦ ▸ hw.1)
      (hΦ ▸ hw.2)).contMDiffWithinAt
  · refine (hL₀.induction_on (p := fun S => ∀ᶠ i in atTop, ∀ y ∈ S, ∀ v : TangentSpace (𝓡 n) y,
        comapForm (F i) (gM i) y v v ∈ Icc ((1 - ε) * g.inner y v v) ((1 + ε) * g.inner y v v))
      (Eventually.of_forall fun _ y hy => absurd hy (notMem_empty y))
      (fun s t hst ht => ht.mono fun i hi y hy => hi y (hst hy))
      (fun s t hs ht => by
        filter_upwards [hs, ht] with i hi hi' y hy
        exact hy.elim (hi y) (hi' y)) fun y hy => ?_).mono fun i hi y hy => hi y (hUL hy)
    obtain ⟨b, hb, hFb⟩ := hFL y hy
    set c := e b
    have hcd := mdifferentiable_of_mem_maximalAtlas (h.mem_maximalAtlas b)
    have hT := tendstoNear_chartMetric_comapForm g gM hFb (h.mem_maximalAtlas b) hb
      (fun i => h.symm_mem_maximalAtlas i b) (h.tendstoNear_metric b _ (c.map_source hb))
      (h.mem_maximalAtlas b) hb
    have hpos : ∀ u, u ≠ 0 → 0 < chartMetric g.inner c (c y) u u := fun u hu => by
      obtain ⟨v, hv⟩ := hcd.mfderiv_surjective hb u
      have h1 := chartMetric_mfderiv_of_mdifferentiable g.inner hcd hb v v
      rw [hv] at h1
      exact h1 ▸ g.pos y v fun h0 => hu (by rw [← hv, h0]; exact map_zero _)
    have hcc : Tendsto (fun q : ℕ × H => (q.1, c q.2)) (atTop ×ˢ 𝓝 y) (atTop ×ˢ 𝓝 (c y)) :=
      tendsto_fst.prodMk ((c.continuousAt hb).tendsto.comp tendsto_snd)
    have hgc : ContinuousAt (chartMetric g.inner c) (c y) :=
      ((isMetricOn_chartMetric_of_smooth g (contMDiffOn_of_mem_maximalAtlas (h.mem_maximalAtlas b))
        (contMDiffOn_symm_of_mem_maximalAtlas (h.mem_maximalAtlas b))).contDiffAt
          (c.map_source hb)).continuousAt
    have hlim := (hT.tendsto_prod.comp hcc).prodMk_nhds
      ((hgc.tendsto.comp tendsto_snd).comp hcc)
    obtain ⟨pa, hpa, pb, hpb, hp⟩ :=
      eventually_prod_iff.1 (hlim.eventually (eventually_mem_Icc_mul hpos hε))
    refine ⟨{y | pb y} ∩ c.source, mem_nhdsWithin_of_mem_nhds
      (inter_mem hpb (c.open_source.mem_nhds hb)), hpa.mono fun i hi w hw v => ?_⟩
    rw [← chartMetric_mfderiv_of_mdifferentiable g.inner hcd hw.2 v v,
      ← chartMetric_mfderiv_of_mdifferentiable (comapForm (F i) (gM i)) hcd hw.2 v v]
    exact hp hi hw.1 _
  · obtain ⟨b, hb, hFb⟩ := hFL _ (hUL hzU)
    have hT := tendstoNear_chartMetric_comapForm g gM hFb (h.mem_maximalAtlas b) hb
      (fun i => h.symm_mem_maximalAtlas i b) (h.tendstoNear_metric b _ ((e b).map_source hb)) hc
      (c.map_target hz)
    rwa [c.right_inv hz] at hT
  · obtain ⟨b, hb, hFb⟩ := hFL p (hUL (hKL₀ hpK))
    exact h.eventually_mem_ball_base hb hFb hε
  · obtain ⟨R, hR⟩ : ∃ R, ∀ᶠ i in atTop, ∀ y ∈ L₀, F i y ∈ ball (gM i) (x i) R := by
      refine hL₀.induction_on (p := fun S => ∃ R, ∀ᶠ i in atTop, ∀ y ∈ S,
          F i y ∈ ball (gM i) (x i) R)
        ⟨0, Eventually.of_forall fun _ y hy => absurd hy (notMem_empty y)⟩
        (fun s t hst ⟨R, hR⟩ => ⟨R, hR.mono fun i hi y hy => hi y (hst hy)⟩)
        (fun s t ⟨R, hR⟩ ⟨R', hR'⟩ => ⟨max R R', by
          filter_upwards [hR, hR'] with i hi hi' y hy
          rcases hy with hy | hy
          · exact (hi y hy).trans_le (ENNReal.ofReal_le_ofReal (le_max_left _ _))
          · exact (hi' y hy).trans_le (ENNReal.ofReal_le_ofReal (le_max_right _ _))⟩) fun y hy => ?_
      obtain ⟨b, hb, hFb⟩ := hFL y hy
      obtain ⟨R, hR⟩ := h.eventually_mem_ball b _ ((e b).map_source hb)
      obtain ⟨pa, hpa, pb, hpb, hp⟩ :=
        eventually_prod_iff.1 ((hFb.tendsto_prod.eventually hR).and hFb.1)
      exact ⟨{y | pb y}, mem_nhdsWithin_of_mem_nhds hpb, R, hpa.mono fun i hi w hw => by
        have h1 := hp hi hw
        rw [(ψ i b).right_inv h1.2] at h1
        exact h1.1⟩
    exact ⟨R, hR.mono fun i hi y hy => hi y (hUL hy)⟩

end IsChartPointedLimit

end Riemannian

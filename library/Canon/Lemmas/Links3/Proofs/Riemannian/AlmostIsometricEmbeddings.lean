/-
Almost isometric embeddings of the compact parts of a manifold, and pointed limits.
-/
import Canon.Lemmas.Links3.Proofs.Riemannian.ChartPointedLimit
import Canon.Lemmas.Links3.Riemannian.WarpedTorus
import Canon.Lemmas.Riemannian.CompactComplete
import Canon.Lemmas.Riemannian.Geometrisation.ThickLimit
import Canon.Lemmas.Riemannian.Geometrisation.WarpedScalar
import Canon.Lemmas.Riemannian.PositiveRicci.LimitMetric
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedCurvature

/-!
# Almost isometric embeddings and pointed limits

`Geometrisation.HasAlmostIsometricEmbeddings` says that the compact parts of a Riemannian
three-manifold embed in the members of a sequence, ever more isometrically and at bounded distance
from the base points.  The convergence of Cheeger and Gromov implies this, and it implies the
convergence for other base points.

## Main results

* `Published3.Links.AlmostIsometricEmbeddings.hasAlmostIsometricEmbeddings`: the compact parts of a
  pointed limit embed almost isometrically.
* `Published3.Links.AlmostIsometricEmbeddings.exists_isPointedLimit`: the embeddings make a
  connected complete manifold a pointed limit for suitable base points.
* `Published3.Links.AlmostIsometricEmbeddings.exists_hasAlmostIsometricEmbeddings_iff`: the two
  notions agree up to the choice of the base points.
* `Published3.Links.AlmostIsometricEmbeddings.exists_forall_not_isPointedLimit`: an example where
  they differ for given base points.
-/

open Set Filter Bundle SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Published3.Links.AlmostIsometricEmbeddings

/-- Conditions of increasing strength, each of which can be satisfied from some index on, are
satisfied in turn by the members of one sequence. -/
theorem exists_forall_eventually {X : Type*} [Nonempty X] {P : ℕ → ℕ → X → Prop}
    (hP : ∀ i φ, Antitone fun m => P m i φ) (h : ∀ m, ∀ᶠ i in atTop, ∃ φ, P m i φ) :
    ∃ φ : ℕ → X, ∀ m, ∀ᶠ i in atTop, P m i (φ i) := by
  classical
  have hex : ∀ i, ∃ φ, ∀ m ≤ i, (∃ φ', P m i φ') → P m i φ := by
    intro i
    by_cases hi : ∃ m ≤ i, ∃ φ, P m i φ
    · obtain ⟨m₀, hm₀, h₀⟩ := hi
      obtain ⟨φ, hφ⟩ := Nat.findGreatest_spec (P := fun m => ∃ φ, P m i φ) hm₀ h₀
      exact ⟨φ, fun m hm hm' => hP i φ (Nat.le_findGreatest hm hm') hφ⟩
    · exact ⟨Classical.arbitrary X, fun m hm hm' => (hi ⟨m, hm, hm'⟩).elim⟩
  choose φ hφ using hex
  refine ⟨φ, fun m => ?_⟩
  filter_upwards [h m, eventually_ge_atTop m] with i hi hmi
  exact hφ i m hmi hi

/-- Maps that converge with all derivatives near the points of a compact set are eventually close
to the limit there, with any number of derivatives. -/
theorem eventually_forall_norm_iteratedFDeriv_sub_lt {ι : Type*} {l : Filter ι} {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ι → E → F} {f₀ : E → F} {S : Set E} (hS : IsCompact S)
    (h : ∀ z ∈ S, TendstoNear l f f₀ z) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ z ∈ S, ContDiffAt ℝ ∞ (f i) z ∧
      ∀ j ≤ k, ‖iteratedFDeriv ℝ j (f i - f₀) z‖ < ε := by
  refine hS.induction_on (p := fun S => ∀ᶠ i in l, ∀ z ∈ S, ContDiffAt ℝ ∞ (f i) z ∧
      ∀ j ≤ k, ‖iteratedFDeriv ℝ j (f i - f₀) z‖ < ε)
    (.of_forall fun _ z hz => (notMem_empty z hz).elim)
    (fun s t hst ht => ht.mono fun i hi z hz => hi z (hst hz))
    (fun s t hs ht => by
      filter_upwards [hs, ht] with i hi hi' z hz
      exact hz.elim (hi z) (hi' z)) fun z hz => ?_
  obtain ⟨V, hV, hzV, hf, -, hd⟩ := h z hz
  refine ⟨V, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hzV), ?_⟩
  filter_upwards [hf, (Finset.eventually_all (Finset.range (k + 1))).2 fun j _ =>
    hd j j le_rfl ε hε] with i hi hi' w hw
  exact ⟨hi.contDiffAt (hV.mem_nhds hw), fun j hj =>
    hi' j (Finset.mem_range.2 (Nat.lt_succ_of_le hj)) w hw⟩

/-- Forms on a manifold that converge with all derivatives near a point in one chart do so in
every chart at the point. -/
theorem tendstoNear_chartMetric {ι : Type*} {l : Filter ι} {n : ℕ} {H : Type*}
    [TopologicalSpace H] [ChartedSpace (EuclideanSpace ℝ (Fin n)) H] [IsManifold (𝓡 n) ∞ H]
    {B : ι → (x : H) → TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ}
    {B₀ : (x : H) → TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ}
    {c c' : OpenPartialHomeomorph H (EuclideanSpace ℝ (Fin n))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) H) (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin n)) H)
    {y : H} (hy : y ∈ c.source) (hy' : y ∈ c'.source)
    (h : TendstoNear l (fun i => chartMetric (B i) c') (chartMetric B₀ c') (c' y)) :
    TendstoNear l (fun i => chartMetric (B i) c) (chartMetric B₀ c) (c y) := by
  have hW := c.symm.isOpen_inter_preimage c'.open_source
  have hyW : c y ∈ c.target ∩ c.symm ⁻¹' c'.source :=
    ⟨c.map_source hy, by rwa [mem_preimage, c.left_inv hy]⟩
  have hτ : ContDiffOn ℝ ∞ (c' ∘ c.symm) (c.target ∩ c.symm ⁻¹' c'.source) :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas hc')).comp ((contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas hc)).mono inter_subset_left) fun w hw => hw.2)
  have hG := TendstoNear.comp_right (φ := c' ∘ c.symm) hW hyW hτ
    (by rwa [Function.comp_apply, c.left_inv hy])
  have key : ∀ (B : (x : H) → TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ),
      EqOn (chartMetric B c) (fun w => ((chartMetric B c' ∘ (c' ∘ c.symm)) w).bilinearComp
        (fderiv ℝ (c' ∘ c.symm) w) (fderiv ℝ (c' ∘ c.symm) w))
        (c.target ∩ c.symm ⁻¹' c'.source) := fun B w hw => by
    ext u v
    have h1 := _root_.Riemannian.chartMetric_transition B hc hc' (c.map_target hw.1) hw.2 u v
    rwa [c.right_inv hw.1] at h1
  exact ((hG.prodMk (tendstoNear_const hW hyW (hτ.fderiv_of_isOpen hW (by simp)))).comp isOpen_univ
    Manifold.contDiff_bilinearComp_self.contDiffOn (mem_univ _)).congr (hW.mem_nhds hyW)
    (.of_forall fun i => key (B i)) (key B₀)

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {H : Type*} [TopologicalSpace H] [T2Space H] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) H]
  [IsManifold (𝓡 3) ∞ H]
  {gH : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : H => TangentSpace (𝓡 3) x)}
  {g : ℕ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {x y : ℕ → M} {p : H}

/-- **The compact parts of a pointed limit embed almost isometrically**, at bounded distance from
all base points at bounded distance from those of the limit. -/
theorem hasAlmostIsometricEmbeddings (h : Riemannian.IsPointedLimit atTop (fun i => g i) y gH p)
    {R : ℝ} (hx : ∀ᶠ i in atTop, y i ∈ _root_.Riemannian.ball (g i) (x i) R) :
    Geometrisation.HasAlmostIsometricEmbeddings gH g x := by
  obtain ⟨e, ψ, hlim⟩ := ChartPointedLimit.exists_isChartPointedLimit h
  intro K hK
  obtain ⟨F, U, hU, hKU, hΦ, hiso, hconv, -, R', hR⟩ := hlim.exists_embeddings hK
  refine ⟨F, U, hU, hKU, hΦ, hiso, hconv, max R 0 + max R' 0, ?_⟩
  filter_upwards [hx, hR] with i hi hi' z hz
  exact _root_.Riemannian.ball_subset_ball_add (g i)
    (_root_.Riemannian.ball_subset_ball _ _ (le_max_left R 0) hi) (le_max_right _ _)
    (le_max_right _ _) (_root_.Riemannian.ball_subset_ball _ _ (le_max_left R' 0) (hi' z hz))

omit [T2Space M] in
/-- **Almost isometric embeddings of the compact parts make a pointed limit**, for suitable base
points. -/
theorem exists_isPointedLimit [ConnectedSpace H] (hg : _root_.Riemannian.IsComplete gH)
    (h : Geometrisation.HasAlmostIsometricEmbeddings gH g x) (p : H) :
    ∃ y : ℕ → M, Riemannian.IsPointedLimit atTop (fun i => g i) y gH p := by
  have := ChartPointedLimit.sigmaCompactSpace hg
  have : Nonempty M := ⟨x 0⟩
  let c : H → OpenPartialHomeomorph H (EuclideanSpace ℝ (Fin 3)) :=
    chartAt (EuclideanSpace ℝ (Fin 3))
  have hc : ∀ a, c a ∈ atlas (EuclideanSpace ℝ (Fin 3)) H := chart_mem_atlas _
  have hca : ∀ a, c a a ∈ (c a).target := fun a => (c a).map_source (mem_chart_source _ a)
  choose r hr hrc using fun a : H =>
    Metric.nhds_basis_closedBall.mem_iff.1 ((c a).open_target.mem_nhds (hca a))
  have hL : ∀ a, IsCompact ((c a).symm '' Metric.closedBall (c a a) (r a)) := fun a =>
    (isCompact_closedBall _ _).image_of_continuousOn ((c a).continuousOn_symm.mono (hrc a))
  have hVo : ∀ a, IsOpen ((c a).symm '' Metric.ball (c a a) (r a)) := fun a =>
    (c a).symm.isOpen_image_of_subset_source Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans (hrc a))
  have hVa : ∀ a, a ∈ (c a).symm '' Metric.ball (c a a) (r a) := fun a =>
    ⟨c a a, Metric.mem_ball_self (hr a), (c a).left_inv (mem_chart_source _ a)⟩
  obtain ⟨s, hs, hsu⟩ := countable_cover_nhds_of_sigmaCompact fun a => (hVo a).mem_nhds (hVa a)
  obtain ⟨b, rfl⟩ := hs.exists_eq_range (by
    obtain ⟨a, ha, -⟩ := mem_iUnion₂.1 (hsu.ge (mem_univ p))
    exact ⟨a, ha⟩)
  rw [biUnion_range] at hsu
  let K : ℕ → Set H := fun m => ⋃ j ∈ Finset.range (m + 1),
    (c (b j)).symm '' Metric.closedBall (c (b j) (b j)) (r (b j))
  have hK : ∀ m, IsCompact (K m) := fun m =>
    (Finset.range (m + 1)).isCompact_biUnion fun j _ => hL _
  let P : ℕ → ℕ → (H → M) → Prop := fun m i φ =>
    (∃ U, IsOpen U ∧ K m ⊆ U ∧ InjOn φ U ∧ IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ φ U) ∧
    ∀ j ≤ m, ∀ z ∈ Metric.closedBall (c (b j) (b j)) (r (b j)),
      ContDiffAt ℝ ∞ (chartMetric (_root_.Riemannian.comapForm φ (g i)) (c (b j))) z ∧
      ∀ q ≤ m, ‖iteratedFDeriv ℝ q (chartMetric (_root_.Riemannian.comapForm φ (g i)) (c (b j)) -
        chartMetric gH.inner (c (b j))) z‖ < 1 / ((m : ℝ) + 1)
  have hP : ∀ i φ, Antitone fun m => P m i φ := by
    rintro i φ m m' hm ⟨⟨U, hU, hKU, hφ⟩, h'⟩
    refine ⟨⟨U, hU, Subset.trans (biUnion_subset_biUnion_left fun j hj => ?_) hKU, hφ⟩,
      fun j hj z hz => ⟨(h' j (hj.trans hm) z hz).1, fun q hq =>
        ((h' j (hj.trans hm) z hz).2 q (hq.trans hm)).trans_le ?_⟩⟩
    · exact Finset.mem_range.2 ((Finset.mem_range.1 hj).trans_le (Nat.succ_le_succ hm))
    · exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hex : ∀ m, ∀ᶠ i in atTop, ∃ φ, P m i φ := by
    intro m
    obtain ⟨F, U, hU, hKU, hΦ, -, hconv, -⟩ := h (K m) (hK m)
    have hj : ∀ j ∈ Finset.range (m + 1), ∀ᶠ i in atTop,
        ∀ z ∈ Metric.closedBall (c (b j) (b j)) (r (b j)),
        ContDiffAt ℝ ∞ (chartMetric (_root_.Riemannian.comapForm (F i) (g i)) (c (b j))) z ∧
        ∀ q ≤ m, ‖iteratedFDeriv ℝ q (chartMetric (_root_.Riemannian.comapForm (F i) (g i))
          (c (b j)) - chartMetric gH.inner (c (b j))) z‖ < 1 / ((m : ℝ) + 1) := fun j hj =>
      eventually_forall_norm_iteratedFDeriv_sub_lt (isCompact_closedBall _ _)
        (fun z hz => hconv _ (IsManifold.chart_mem_maximalAtlas _) z (hrc _ hz)
          (hKU (mem_iUnion₂.2 ⟨j, hj, mem_image_of_mem _ hz⟩))) m (by positivity)
    filter_upwards [hΦ, (Finset.eventually_all _).2 hj] with i ⟨Φ, hΦF, hΦU, hΦs, hΦt⟩ hi
    exact ⟨F i, ⟨U, hU, hKU, hΦF ▸ hΦU ▸ Φ.injOn, hΦF ▸ hΦU ▸ fun z =>
      ⟨⟨Φ.toPartialEquiv, Φ.open_source, Φ.open_target, hΦs, hΦt⟩, z.2, eqOn_refl _ _⟩⟩,
      fun j hj => hi j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))⟩
  obtain ⟨φ, hφ⟩ := exists_forall_eventually hP hex
  have hU : ∀ L : Set H, IsCompact L → ∀ᶠ i in atTop, ∃ U, IsOpen U ∧ L ⊆ U ∧ InjOn (φ i) U ∧
      IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (φ i) U := fun L hL => by
    obtain ⟨t, ht⟩ := hL.elim_finite_subcover _ (fun j => hVo (b j)) (hsu.symm ▸ subset_univ L)
    refine (hφ (t.sup id)).mono fun i hi => ?_
    obtain ⟨U, hU, hKU, hi'⟩ := hi.1
    refine ⟨U, hU, ht.trans (iUnion₂_subset fun j hj => ?_), hi'⟩
    exact Subset.trans (Subset.trans (image_mono Metric.ball_subset_closedBall)
      (subset_biUnion_of_mem (u := fun j =>
        (c (b j)).symm '' Metric.closedBall (c (b j) (b j)) (r (b j)))
        (Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))))) hKU
  refine ⟨fun i => φ i p, ‹_›, hg, φ, .of_forall fun _ => rfl, hU, fun a => ?_⟩
  refine (tendstoSmoothlyOn_iff_tendstoNear (chartAt _ a).open_target).2
    ⟨_root_.Riemannian.contDiffOn_chartMetric gH (chart_mem_atlas _ a), fun z hz => ?_⟩
  obtain ⟨W, hW, hev⟩ := Riemannian.eventually_eqOn_pullbackMetric (g := fun i => g i)
    (fun L hL => (hU L hL).mono fun i ⟨U, _, hLU, _, hi⟩ w hw => (hi ⟨w, hLU hw⟩).contMDiffAt)
    (chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) a) hz
  obtain ⟨j, w, hw, hwz⟩ := mem_iUnion.1 (hsu.ge (mem_univ ((c a).symm z)))
  have hwt : w ∈ (c (b j)).target := hrc _ (Metric.ball_subset_closedBall hw)
  have hT : TendstoNear atTop
      (fun i => chartMetric (_root_.Riemannian.comapForm (φ i) (g i)) (c (b j)))
      (chartMetric gH.inner (c (b j))) w := by
    refine ⟨Metric.ball (c (b j) (b j)) (r (b j)), Metric.isOpen_ball, hw, ?_,
      (_root_.Riemannian.contDiffOn_chartMetric gH (hc _)).mono
        (Metric.ball_subset_closedBall.trans (hrc _)), fun k q hq ε hε => ?_⟩
    · exact (hφ j).mono fun i hi v hv =>
        (hi.2 j le_rfl v (Metric.ball_subset_closedBall hv)).1.contDiffWithinAt
    · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine (hφ (max (max j k) N)).mono fun i hi v hv => ?_
      refine ((hi.2 j ((le_max_left _ _).trans (le_max_left _ _)) v
        (Metric.ball_subset_closedBall hv)).2 q (hq.trans ((le_max_right _ _).trans
          (le_max_left _ _)))).trans
            (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) ?_) hN)
      gcongr
      exact le_max_right _ _
  have hwy : c (b j) ((c a).symm z) = w := by rw [← hwz, (c (b j)).right_inv hwt]
  have hT' := tendstoNear_chartMetric (hc a) (hc (b j)) ((c a).map_target hz)
    (hwz ▸ (c (b j)).map_target hwt) (hwy.symm ▸ hT)
  rw [(c a).right_inv hz] at hT'
  exact hT'.congr hW (hev.mono fun i hi v hv => (hi hv).symm) fun _ _ => rfl

/-- **The two notions agree up to the choice of the base points**, for connected complete
limits. -/
theorem exists_hasAlmostIsometricEmbeddings_iff [ConnectedSpace H]
    (hg : _root_.Riemannian.IsComplete gH) (p : H) :
    (∃ x, Geometrisation.HasAlmostIsometricEmbeddings gH g x) ↔
      ∃ y, Riemannian.IsPointedLimit atTop (fun i => g i) y gH p :=
  ⟨fun ⟨_, h⟩ => exists_isPointedLimit hg h p, fun ⟨y, h⟩ => ⟨y, hasAlmostIsometricEmbeddings h
    (.of_forall fun i => _root_.Riemannian.mem_ball_self (g i) (y i) one_pos)⟩⟩

omit [T2Space H] in
/-- The constant sequence converges through the identity. -/
theorem isPointedConvergence_id (gH : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : H => TangentSpace (𝓡 3) x)) (p : H) :
    Riemannian.IsPointedConvergence atTop (fun _ : ℕ => gH) (fun _ => p) gH p fun _ => id where
  apply_base := .of_forall fun _ => rfl
  exists_isOpen _ _ := .of_forall fun _ => ⟨univ, isOpen_univ, subset_univ _, injOn_id _,
    (Diffeomorph.refl (𝓡 3) H ∞).isLocalDiffeomorph.isLocalDiffeomorphOn _⟩
  tendsto y := by
    have h := _root_.Riemannian.contDiffOn_chartMetric gH
      (chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) y)
    exact (tendstoSmoothlyOn_iff_tendstoNear (chartAt _ y).open_target).2
      ⟨h, fun z hz => tendstoNear_const (chartAt _ y).open_target hz h⟩

section Example

open Manifold.FlatTorus (proj)
open Riemannian.WarpedTorus (metric warp)

/-- The scalar curvature of the product of a torus of revolution and a circle. -/
theorem scal_metric (v : EuclideanSpace ℝ (Fin 3)) :
    _root_.Riemannian.Global.scal metric (proj v) =
      2 * (2 * Real.pi) ^ 2 * Real.cos (2 * Real.pi * v 0) / warp (v 0) := by
  set q := proj v
  set z := chartAt (EuclideanSpace ℝ (Fin 3)) q q
  have hz : proj v = proj z := (Manifold.FlatTorus.proj_extChartAt q (mem_extChartAt_source q)).symm
  obtain ⟨n, hn⟩ := Manifold.FlatTorus.proj_eq_proj_iff.1 hz 0
  have hcos : Real.cos (2 * Real.pi * z 0) = Real.cos (2 * Real.pi * v 0) := by
    rw [← sub_add_cancel (z 0) (v 0), hn, mul_add, add_comm (_ * _), mul_comm _ (n : ℝ),
      Real.cos_add_int_mul_two_pi]
  have hwarp : warp (z 0) = warp (v 0) := by rw [warp, warp, hcos]
  have h0 : warp (z 0) ≠ 0 := (zero_lt_one.trans_le (Riemannian.WarpedTorus.one_le_warp _)).ne'
  change _root_.Riemannian.Coord.scal (chartMetric metric.inner (chartAt _ q)) z = _
  rw [Riemannian.WarpedTorus.chartMetric_eq (chart_mem_atlas _ q), Riemannian.WarpedTorus.form,
    _root_.Riemannian.Coord.scal_warpedMetric ((Riemannian.WarpedTorus.contDiff_warp.of_le
      (WithTop.coe_le_coe.2 le_top)).contDiffAt) contDiffAt_const h0 one_ne_zero,
    Riemannian.WarpedTorus.deriv_deriv_warp, hcos, hwarp]
  simp
  ring

/-- **The base points matter.** On a torus of non-constant scalar curvature the constant sequence of
metrics, with two base points in turn, does not converge to the torus with any base point, but the
torus embeds isometrically at bounded distance from the base points. -/
theorem exists_forall_not_isPointedLimit : ∃ x : ℕ → Manifold.FlatTorus 3,
    Geometrisation.HasAlmostIsometricEmbeddings metric (fun _ => metric) x ∧
      ∀ p, ¬ Riemannian.IsPointedLimit atTop (fun _ : ℕ => metric) x metric p := by
  have : ConnectedSpace (Manifold.FlatTorus 3) :=
    inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3)))
  have hg := _root_.Riemannian.IsComplete.of_compactSpace metric
  let v : ℕ → EuclideanSpace ℝ (Fin 3) := fun n =>
    EuclideanSpace.single 0 (if Even n then 0 else 1 / 2)
  obtain ⟨R, hR⟩ := ChartPointedLimit.exists_forall_mem_ball hg (isPointedConvergence_id metric 0)
    isCompact_univ
  refine ⟨fun n => proj (v n), hasAlmostIsometricEmbeddings
    ⟨this, hg, _, isPointedConvergence_id metric 0⟩ (R := R) (hR.mono fun i hi =>
      (_root_.Riemannian.mem_ball_comm metric).1 (hi _ (mem_univ _))), ?_⟩
  rintro p ⟨-, -, φ, hφ⟩
  have h := ((hφ.isPointedLimit hg).tendsto_scal p).congr' (hφ.apply_base.mono fun i hi =>
    (congrArg _ hi).trans (scal_metric (v i)))
  have h0 : _root_.Riemannian.Global.scal metric p = 2 * (2 * Real.pi) ^ 2 / 3 :=
    tendsto_nhds_unique (h.comp (tendsto_id.const_mul_atTop' two_pos))
      (tendsto_const_nhds.congr fun k => by norm_num [v, warp])
  have hpi : 2 * Real.pi * (1 / 2) = Real.pi := by ring
  have h1 : _root_.Riemannian.Global.scal metric p = -(2 * (2 * Real.pi) ^ 2) :=
    tendsto_nhds_unique (h.comp (tendsto_atTop_mono (fun k => show k ≤ 2 * k + 1 by omega)
      tendsto_id)) (tendsto_const_nhds.congr fun k => by norm_num [v, warp, hpi])
  nlinarith [Real.pi_pos]

end Example

end Published3.Links.AlmostIsometricEmbeddings

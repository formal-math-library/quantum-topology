/-
The smooth structure of the limit space and the convergence of its changes of chart.
-/
import Canon.Lemmas.Riemannian.Geometrisation.CompositionFamily
import Canon.Lemmas.Riemannian.Geometrisation.LimitSpace
import Canon.Lemmas.Riemannian.Geometrisation.SmoothArzelaAscoli
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The limit is a manifold

Let the distances between the images of parameters in `X i` converge to those of a space `H`
parametrised by `P a`.  If the changes of parametrisation of the `X i` have locally bounded
derivatives of all orders wherever they are eventually defined, they converge with all
derivatives to the changes of parametrisation of `H`, so these are smooth.

## Main results

* `SmoothLimit.tendstoNear_of_bounds`: bounded derivatives and pointwise convergence give
  convergence with all derivatives.
* `LimitSpace.tendstoNear_transition`: the changes of parametrisation converge.
* `LimitSpace.exists_chartedSpace`: the smooth structure of the limit.
-/

open Filter Set Metric
open scoped Topology ContDiff Manifold

namespace SmoothLimit

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {U : Set E} {f : ℕ → E → F}
  {g : E → F}

/-- Eventually smooth maps with locally bounded derivatives of all orders that converge pointwise
converge with all derivatives near every point, and the limit is smooth. -/
theorem tendstoNear_of_bounds (hU : IsOpen U) (hf : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) U)
    (hb : ∀ (k : ℕ) (K : Set E), K ⊆ U → IsCompact K →
      ∃ C, ∀ᶠ n in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ C)
    (hg : ∀ x ∈ U, Tendsto (fun n => f n x) atTop (𝓝 (g x))) {x : E} (hx : x ∈ U) :
    SmoothConvergence.TendstoNear atTop f g x := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hsub : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ContDiffOn ℝ ∞ g U ∧ ∀ k, TendstoLocallyUniformlyOn
        (fun n => iteratedFDeriv ℝ k (f (φ (ψ n)))) (iteratedFDeriv ℝ k g) atTop U := by
    intro φ hφ
    obtain ⟨ψ, g', hψ, -, hg', hlim⟩ := exists_subseq_tendsto (f := fun n => f (φ n)) hU
      (hφ.tendsto_atTop.eventually hf) fun k K hKU hK =>
        (hb k K hKU hK).imp fun C hC => hφ.tendsto_atTop.eventually hC
    have heq : EqOn g g' U := fun y hy => by
      have h0 := (((continuousMultilinearCurryFin0 ℝ E F).continuous.tendsto _).comp
        ((hlim 0).tendsto_at hy))
      refine tendsto_nhds_unique ((hg y hy).comp (hφ.comp hψ).tendsto_atTop) ?_
      simpa [Function.comp_def] using h0
    refine ⟨ψ, hψ, hg'.congr heq, fun k => (hlim k).congr_right fun y hy => ?_⟩
    have he : g' =ᶠ[𝓝 y] g := eventually_of_mem (hU.mem_nhds hy) fun z hz => (heq hz).symm
    exact (he.iteratedFDeriv ℝ k).eq_of_nhds
  obtain ⟨-, -, hgs, -⟩ := hsub id strictMono_id
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  refine ⟨ball x r, isOpen_ball, mem_ball_self hr,
    hf.mono fun n hn => hn.mono (ball_subset_closedBall.trans hrU),
    hgs.mono (ball_subset_closedBall.trans hrU), fun k j _ ε hε => ?_⟩
  by_contra hne
  obtain ⟨φ, hφ, hφn⟩ := extraction_of_frequently_atTop ((not_eventually.1 hne).and_eventually hf)
  obtain ⟨ψ, -, -, hψlim⟩ := hsub φ hφ
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall x r)).1 ((hψlim j).mono hrU)
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 hu ε hε).exists
  obtain ⟨hbad, hfs⟩ := hφn (ψ n)
  refine hbad fun y hy => ?_
  have hyU : y ∈ U := hrU (ball_subset_closedBall hy)
  rw [iteratedFDeriv_sub_apply ((hfs.contDiffAt (hU.mem_nhds hyU)).of_le (by exact_mod_cast le_top))
    ((hgs.contDiffAt (hU.mem_nhds hyU)).of_le (by exact_mod_cast le_top)), ← dist_eq_norm, dist_comm]
  exact hn y (ball_subset_closedBall hy)

end SmoothLimit

namespace LimitSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {κ : Type}
  {B : κ → Set E} {X : ℕ → Type*} [∀ i, MetricSpace (X i)]
  {ψ : ∀ i, κ → OpenPartialHomeomorph E (X i)}
  {H : Type*} [MetricSpace H] {P : κ → OpenPartialHomeomorph E H}
  (hP : ∀ a, (P a).source = B a)
  (hsrc : ∀ a, ∀ z ∈ B a, ∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝 z, q.2 ∈ (ψ q.1 a).source)
  (hlim : ∀ a b, ∀ y ∈ B a, ∀ y' ∈ B b, Tendsto (fun i => dist (ψ i a y) (ψ i b y')) atTop
    (𝓝 (dist (P a y) (P b y'))))
  (hlip : IsLocallyLipschitz B fun i a => (ψ i a : E → X i))
  (hball : ∀ a, ∀ z ∈ B a, ∀ r > 0, closedBall z r ⊆ B a →
    ∃ δ > 0, ∀ᶠ i in atTop, ball (ψ i a z) δ ⊆ ψ i a '' closedBall z r)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
include hsrc in
/-- A compact piece of a domain is eventually in the source of the parametrisations. -/
theorem eventually_subset_source {a : κ} {K : Set E} (hK : IsCompact K) (hKB : K ⊆ B a) :
    ∀ᶠ i in atTop, K ⊆ (ψ i a).source := by
  refine hK.induction_on (p := fun s => ∀ᶠ i in atTop, s ⊆ (ψ i a).source)
    (Eventually.of_forall fun _ => empty_subset _) (fun s t hst ht => ht.mono fun i hi => hst.trans hi)
    (fun s t hs ht => by
      filter_upwards [hs, ht] with i hi hi'
      exact union_subset hi hi') fun z hz => ?_
  obtain ⟨pa, hpa, pb, hpb, h⟩ := eventually_prod_iff.1 (hsrc a z (hKB hz))
  exact ⟨{y | pb y}, mem_nhdsWithin_of_mem_nhds hpb, hpa.mono fun i hi y hy => h hi hy⟩

include hP hsrc hlim hlip hball in
/-- Near parameters of one point of `H` the changes of parametrisation are eventually defined, with
values in a given compact ball. -/
theorem exists_nhds_transition {a b : κ} {z w : E} (hz : z ∈ B a) (hw : w ∈ B b)
    (he : P a z = P b w) {r : ℝ} (hr : 0 < r) (hrB : closedBall w r ⊆ B b) :
    ∃ O : Set E, IsOpen O ∧ z ∈ O ∧ O ⊆ B a ∧ ∀ᶠ i in atTop, ∀ y ∈ O,
      y ∈ (ψ i a).source ∧ ψ i a y ∈ (ψ i b).target ∧ (ψ i b).symm (ψ i a y) ∈ closedBall w r := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨δ, hδ, hδi⟩ := hball b w hw r hr hrB
  obtain ⟨W, hW, hWi⟩ := hlip.exists_nhds_dist_lt hz (half_pos hδ)
  obtain ⟨s, hs, hsB⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem hW ((hP a ▸ (P a).open_source).mem_nhds hz))
  have h0 : Tendsto (fun i => dist (ψ i a z) (ψ i b w)) atTop (𝓝 0) := by
    simpa [he] using hlim a b z hz w hw
  refine ⟨ball z s, isOpen_ball, mem_ball_self hs, fun y hy => (hsB (ball_subset_closedBall hy)).2, ?_⟩
  filter_upwards [hδi, hWi, h0.eventually (gt_mem_nhds (half_pos hδ)),
    eventually_subset_source hsrc (isCompact_closedBall w r) hrB,
    eventually_subset_source hsrc (isCompact_closedBall z s) fun y hy => (hsB hy).2]
    with i h1 h2 h3 h4 h5 y hy
  obtain ⟨v, hv, hve⟩ := h1 (show ψ i a y ∈ ball (ψ i b w) δ from mem_ball.2
    ((dist_triangle _ (ψ i a z) _).trans_lt
      (by linarith [h2 y (hsB (ball_subset_closedBall hy)).1])))
  refine ⟨h5 (ball_subset_closedBall hy), hve ▸ (ψ i b).map_source (h4 hv), ?_⟩
  rwa [← hve, (ψ i b).left_inv (h4 hv)]

variable (hest : ∀ (a b : κ) (O L : Set E), IsOpen O → O ⊆ B a → IsCompact L → L ⊆ B b →
  (∀ᶠ i in atTop, ∀ y ∈ O, y ∈ (ψ i a).source ∧ ψ i a y ∈ (ψ i b).target ∧
    (ψ i b).symm (ψ i a y) ∈ L) →
  (∀ᶠ i in atTop, ContDiffOn ℝ ∞ (fun y => (ψ i b).symm (ψ i a y)) O) ∧
    ∀ (k : ℕ) (K : Set E), K ⊆ O → IsCompact K → ∃ C, ∀ᶠ i in atTop, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ k (fun y => (ψ i b).symm (ψ i a y)) y‖ ≤ C)

include hP hsrc hlim hlip hball hest in
/-- **The changes of parametrisation converge with all derivatives** to those of `H`. -/
theorem tendstoNear_transition {a b : κ} {z : E} (hz : z ∈ B a) (hzb : P a z ∈ (P b).target) :
    (∀ᶠ q in (atTop : Filter ℕ) ×ˢ 𝓝 z, ψ q.1 a q.2 ∈ (ψ q.1 b).target) ∧
      SmoothConvergence.TendstoNear atTop (fun i y => (ψ i b).symm (ψ i a y))
        ((P b).symm ∘ P a) z := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  set w := (P b).symm (P a z) with hw'
  have hw : w ∈ B b := hP b ▸ (P b).map_target hzb
  obtain ⟨r, hr, hrB⟩ := nhds_basis_closedBall.mem_iff.1 ((hP b ▸ (P b).open_source).mem_nhds hw)
  obtain ⟨O, hO, hzO, hOB, hev⟩ := exists_nhds_transition hP hsrc hlim hlip hball hz hw
    ((P b).right_inv hzb).symm hr hrB
  refine ⟨?_, ?_⟩
  · filter_upwards [prod_mem_prod hev (hO.mem_nhds hzO)] with q hq
    exact (hq.1 q.2 hq.2).2.1
  obtain ⟨hs, hb⟩ := hest a b O (closedBall w r) hO hOB (isCompact_closedBall w r) hrB hev
  refine SmoothLimit.tendstoNear_of_bounds hO hs hb (fun y hy => ?_) hzO
  have hlimD : IsLimitDist B (fun i c => (ψ i c : E → X i))
      (fun s t => dist (P s.1 s.2) (P t.1 t.2)) :=
    fun s t => hlim s.1 t.1 s.2 s.2.2 t.2 t.2.2
  have key : ∀ K' : Set E, IsCompact K' → K' ⊆ closedBall w r →
      (∃ᶠ i in atTop, (ψ i b).symm (ψ i a y) ∈ K') → ∃ v ∈ K', P b v = P a y := by
    intro K' hK' hK'r hfr
    have hfr' : ∃ᶠ i in atTop, ∃ v ∈ K', ψ i b v = ψ i a y :=
      (hfr.and_eventually hev).mono fun i ⟨hi, hi'⟩ => ⟨_, hi, (ψ i b).right_inv (hi' y hy).2.1⟩
    obtain ⟨v, hv, hv0⟩ := exists_limitDist_eq_zero hlip hlimD hK' (hK'r.trans hrB)
      ⟨a, y, hOB hy⟩ hfr'
    exact ⟨v, hv, dist_eq_zero.1 hv0⟩
  obtain ⟨v, hv, hve⟩ := key _ (isCompact_closedBall w r) Subset.rfl
    (hev.mono fun i hi => (hi y hy).2.2).frequently
  have hvv : ((P b).symm ∘ P a) y = v := by
    rw [Function.comp_apply, ← hve, (P b).left_inv (hP b ▸ hrB hv)]
  rw [hvv]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  by_contra hne
  obtain ⟨v', hv', hve'⟩ := key (closedBall w r \ ball v ε)
    ((isCompact_closedBall w r).diff isOpen_ball) sdiff_subset
    (((not_eventually.1 hne).and_eventually hev).mono fun i ⟨hi, hi'⟩ =>
      ⟨(hi' y hy).2.2, fun hin => hi (mem_ball.1 hin)⟩)
  exact hv'.2 (((P b).injOn (hP b ▸ hrB hv'.1) (hP b ▸ hrB hv) (hve'.trans hve.symm)) ▸
    mem_ball_self hε)

include hP hsrc hlim hlip hball hest in
/-- **The smooth structure of the limit**: the parametrisations are smooth with smooth inverses. -/
theorem exists_chartedSpace (hcov : (⋃ a, (P a).target) = univ) :
    ∃ _ : ChartedSpace E H, IsManifold 𝓘(ℝ, E) ∞ H ∧ ∀ a, (P a).symm ∈ atlas E H ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (P a) (B a) ∧
        ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (P a).symm (P a).target := by
  choose c hc using fun x : H => mem_iUnion.1 (hcov.ge (mem_univ x))
  let cs : ChartedSpace E H :=
    { atlas := range fun a => (P a).symm
      chartAt := fun x => (P (c x)).symm
      mem_chart_source := fun x => by simpa using hc x
      chart_mem_atlas := fun x => mem_range_self _ }
  have hman : IsManifold 𝓘(ℝ, E) ∞ H := by
    refine isManifold_of_contDiffOn 𝓘(ℝ, E) ∞ H ?_
    rintro - - ⟨a, rfl⟩ ⟨b, rfl⟩
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
      Function.id_comp, range_id, inter_univ, preimage_id_eq, id_eq, OpenPartialHomeomorph.coe_trans,
      OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source]
    intro z hz
    obtain ⟨V, hV, hzV, -, hgV, -⟩ :=
      (tendstoNear_transition hP hsrc hlim hlip hball hest (hP a ▸ hz.1) hz.2).2
    exact (hgV.contDiffAt (hV.mem_nhds hzV)).contDiffWithinAt
  refine ⟨cs, hman, fun a => ?_⟩
  have hmem : (P a).symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ H :=
    IsManifold.subset_maximalAtlas ⟨a, rfl⟩
  exact ⟨⟨a, rfl⟩, hP a ▸ contMDiffOn_symm_of_mem_maximalAtlas hmem, contMDiffOn_of_mem_maximalAtlas hmem⟩

end LimitSpace

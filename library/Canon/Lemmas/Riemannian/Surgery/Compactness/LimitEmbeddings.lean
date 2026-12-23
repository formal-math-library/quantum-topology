/-
The embeddings of a limit of pointed Ricci flows.
-/
import Canon.Lemmas.Riemannian.ChartMetric
import Canon.Lemmas.Riemannian.Geometrisation.AlmostIsometricBall
import Canon.Lemmas.Riemannian.Geometrisation.ApproximateMetric
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedEmbeddings
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedFlowLimit

/-!
# Embeddings of a limit flow

A flow `g` on `H` is the limit of flows `gM i` on manifolds `M i`, given by charts `e a` of `H` and
parametrisations `ψ i a` in which the coefficients converge with all derivatives, as in
`Riemannian.exists_pointedFlowLimit`.  Then maps `F i : H → M i`, carrying the base point to the
base points, are eventually embeddings of each compact set and pull the metrics back to ones
converging to those of `H`, uniformly on closed intervals of times.  At each time at which `H` is
complete they exhibit `H` as the pointed limit.

* `Riemannian.tendstoNear_chartMetric_slices`: the convergence of the coefficients jointly in the
  index and the time, from uniform convergence on compact pieces of space-time.
* `Riemannian.exists_limitEmbeddings`: the embeddings.
-/

open Set Filter Bundle Function SmoothConvergence
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

namespace SmoothConvergence

variable {ι ι' κ : Type*} {l : Filter ι} {l' : Filter ι'} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] [ChartedSpace E H]
  [IsManifold 𝓘(ℝ, E) ∞ H] {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  {ψ : ∀ i, κ → OpenPartialHomeomorph E (M i)} {e : κ → OpenPartialHomeomorph H E}
  {F : ∀ i, H → M i} {b : κ} {x : H}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ H] in
/-- An approximation along a filter is one along any reindexing. -/
theorem IsChartApproxAt.comp_tendsto (h : IsChartApproxAt l ψ e F b x) {σ : ι' → ι}
    (hσ : Tendsto σ l' l) :
    IsChartApproxAt (M := fun q => M (σ q)) l' (fun q => ψ (σ q)) e (fun q => F (σ q)) b x :=
  ⟨(hσ.prodMap tendsto_id).eventually h.1,
    TendstoNear.comp_tendsto h.2 hσ (Eventually.of_forall fun _ => rfl)⟩

end SmoothConvergence

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {H : Type*} [TopologicalSpace H] [ChartedSpace (EuclideanSpace ℝ (Fin n)) H]
  [IsManifold (𝓡 n) ∞ H]

variable {κ : Type*} {I : Set ℝ} {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  {ψ : ∀ i, κ → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (M i)}
  {e : κ → OpenPartialHomeomorph H (EuclideanSpace ℝ (Fin n))}
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : H => TangentSpace (𝓡 n) x)}
  {gM : ∀ i, ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M i => TangentSpace (𝓡 n) x)}

/-- **Convergence jointly in the index and the time.** If the coefficients are eventually those of
coordinate flows converging with all space derivatives uniformly on compact pieces of space-time,
then they converge near each point as the index tends to infinity and the time to `t`, and the
coefficients of the limit are continuous in time in the same sense. -/
theorem tendstoNear_chartMetric_slices (hI : I.OrdConnected) (hI' : I.Nontrivial)
    (hg : IsRicciFlowOn g I) {a : κ} (ha : e a ∈ atlas (EuclideanSpace ℝ (Fin n)) H)
    {G : ℕ → ℝ → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hflow : ∀ b T, b < T → Icc b T ⊆ I →
      ∀ᶠ i in atTop, Coord.IsFlowOn (G i) (Icc b T) (e a).target)
    (hread : ∀ b T, b < T → Icc b T ⊆ I → ∀ᶠ i in atTop, ∀ t ∈ Icc b T,
      EqOn (chartMetric (gM i t).inner (ψ i a).symm) (G i t) (e a).target)
    (hu : ∀ b T, b < T → Icc b T ⊆ I → ∀ K ⊆ (e a).target, IsCompact K → ∀ l,
      TendstoUniformlyOn (fun k (p : ℝ × EuclideanSpace ℝ (Fin n)) =>
          iteratedFDeriv ℝ l (G k p.1) p.2)
        (fun p => iteratedFDeriv ℝ l (chartMetric (g p.1).inner (e a)) p.2) atTop (Icc b T ×ˢ K))
    {t : ℝ} (ht : t ∈ I) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ (e a).target) :
    TendstoNear (atTop ×ˢ 𝓝[I] t)
        (fun q : ℕ × ℝ => chartMetric (gM q.1 q.2).inner (ψ q.1 a).symm)
        (chartMetric (g t).inner (e a)) z ∧
      TendstoNear (𝓝[I] t) (fun s => chartMetric (g s).inner (e a))
        (chartMetric (g t).inner (e a)) z := by
  have hc : ∀ l, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
      iteratedFDeriv ℝ l (chartMetric (g p.1).inner (e a)) p.2) (I ×ˢ (e a).target) := fun l =>
    (SmoothLimit.contDiffOn_iteratedFDeriv_slice (f := fun s => chartMetric (g s).inner (e a))
      (by
        obtain ⟨p, hp, q, hq, hpq⟩ := hI'.exists_lt
        exact uniqueDiffOn_convex hI.convex ((nonempty_Ioo.2 hpq).mono (interior_maximal
          (Ioo_subset_Icc_self.trans (hI.out hp hq)) isOpen_Ioo)))
      (e a).open_target (hg.contDiffOn_chartMetric (e a) ha) l).continuousOn
  obtain ⟨h1, h2⟩ := SmoothLimit.tendstoNear_slices (f := G) hI hI' (e a).open_target
    (fun b T hbT hsub => (hflow b T hbT hsub).mono fun i hi => hi.contDiffOn)
    (fun s _ => (isMetricOn_chartMetric (g s) ha).contDiffOn) hc hu ht hz
  refine ⟨h1.congr ((e a).open_target.mem_nhds hz) ?_ fun _ _ => rfl, h2⟩
  obtain ⟨b, T, hbT, -, hsub, hmem⟩ := SmoothLimit.exists_Icc_mem_nhdsWithin hI hI' ht
  filter_upwards [prod_mem_prod (hread b T hbT hsub) hmem] with q hq
  exact hq.1 q.2 hq.2

variable (he : ∀ a, e a ∈ IsManifold.maximalAtlas (𝓡 n) ∞ H)
  (hcov : ⋃ a, (e a).source = univ)
  (hψ : ∀ i a, (ψ i a).symm ∈ IsManifold.maximalAtlas (𝓡 n) ∞ (M i))
  (hsrc : ∀ b, ∀ z ∈ (e b).target, ∀ᶠ p in atTop ×ˢ 𝓝 z, p.2 ∈ (ψ p.1 b).source)
  (hτ : ∀ a b x, x ∈ (e a).source → x ∈ (e b).source →
    (∀ᶠ p in atTop ×ˢ 𝓝 (e b x), ψ p.1 b p.2 ∈ (ψ p.1 a).target) ∧
      TendstoNear atTop (fun i w => (ψ i a).symm (ψ i b w)) (e a ∘ (e b).symm) (e b x))
  (hsep : ∀ a c, ∀ z ∈ (e a).target, ∀ z' ∈ (e c).target, (e a).symm z ≠ (e c).symm z' →
    ∀ᶠ p in atTop ×ˢ 𝓝 (z, z'), ψ p.1 a p.2.1 ≠ ψ p.1 c p.2.2)
  (hG : ∀ a, ∀ t ∈ I, ∀ z ∈ (e a).target, TendstoNear (atTop ×ˢ 𝓝[I] t)
    (fun q : ℕ × ℝ => chartMetric (gM q.1 q.2).inner (ψ q.1 a).symm)
    (chartMetric (g t).inner (e a)) z)
  (hgc : ∀ (y : H), ∀ t ∈ I, TendstoNear (𝓝[I] t)
    (fun s => chartMetric (g s).inner (chartAt (EuclideanSpace ℝ (Fin n)) y))
    (chartMetric (g t).inner (chartAt (EuclideanSpace ℝ (Fin n)) y))
    (chartAt (EuclideanSpace ℝ (Fin n)) y y))

include he hψ hG in
/-- In every chart the pulled-back metrics converge as the index tends to infinity and the time to
`t`. -/
theorem tendstoNear_comapForm_slices {F : ∀ i, H → M i} {a : κ} {x : H}
    (hF : IsChartApproxAt atTop ψ e F a x) (hx : x ∈ (e a).source) {t : ℝ} (ht : t ∈ I)
    {c : OpenPartialHomeomorph H (EuclideanSpace ℝ (Fin n))}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 n) ∞ H) (hxc : x ∈ c.source) :
    TendstoNear (atTop ×ˢ 𝓝[I] t)
      (fun q : ℕ × ℝ => chartMetric (comapForm (F q.1) (gM q.1 q.2)) c)
      (chartMetric (g t).inner c) (c x) :=
  tendstoNear_chartMetric_comapForm (M := fun q : ℕ × ℝ => M q.1) (g t)
    (fun q => gM q.1 q.2) (hF.comp_tendsto tendsto_fst) (he a) hx (fun q => hψ q.1 a)
    (hG a t ht _ ((e a).map_source hx)) hc hxc

include he hψ hG hgc in
/-- The pulled-back metrics converge relative to those of the limit, uniformly on compact sets and
closed intervals of times. -/
theorem eventually_abs_comapForm_sub_le {F : ∀ i, H → M i} {K : Set H} (hK : IsCompact K)
    (hF : ∀ x ∈ K, ∃ a, x ∈ (e a).source ∧ IsChartApproxAt atTop ψ e F a x) {b T : ℝ}
    (hsub : Icc b T ⊆ I) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ t ∈ Icc b T, ∀ x ∈ K, ∀ v : TangentSpace (𝓡 n) x,
      |Global.comapForm (gM i t) (F i) x v v - (g t).inner x v v| ≤
        ε * (g t).inner x v v := by
  refine isCompact_Icc.induction_on (p := fun S => ∀ᶠ i in atTop, ∀ t ∈ S, ∀ x ∈ K,
      ∀ v : TangentSpace (𝓡 n) x,
        |Global.comapForm (gM i t) (F i) x v v - (g t).inner x v v| ≤ ε * (g t).inner x v v)
    (Eventually.of_forall fun _ t ht => absurd ht (notMem_empty t))
    (fun S S' hSS h => h.mono fun i hi t ht => hi t (hSS ht))
    (fun S S' hS hS' => by
      filter_upwards [hS, hS'] with i hi hi' t ht
      exact ht.elim (hi t) (hi' t)) fun t ht => ?_
  set η := min (1 / 2) (ε / 4)
  have hη : 0 < η := lt_min (by norm_num) (by linarith)
  have h1 := eventually_abs_form_sub_le (g t)
    (fun q : ℕ × ℝ => comapForm (F q.1) (gM q.1 q.2)) (l := atTop ×ˢ 𝓝[I] t) hK (fun x hx => by
      obtain ⟨a, ha, hFa⟩ := hF x hx
      exact tendstoNear_comapForm_slices he hψ hG hFa ha (hsub ht)
        (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source _ x)) hη
  have h2 := eventually_abs_form_sub_le (g t) (fun s : ℝ => (g s).inner) (l := 𝓝[I] t) hK
    (fun x hx => hgc x t (hsub ht)) hη
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.1 h1
  refine ⟨{s | pb s} ∩ {s | ∀ x ∈ K, ∀ v : TangentSpace (𝓡 n) x,
    |(g s).inner x v v - (g t).inner x v v| ≤ η * (g t).inner x v v},
    (nhdsWithin_mono t hsub) (inter_mem hpb h2), hpa.mono fun i hi s hs x hx v => ?_⟩
  have a1 : |Global.comapForm (gM i s) (F i) x v v - (g t).inner x v v| ≤
      η * (g t).inner x v v := hp hi hs.1 x hx v
  have a2 := hs.2 x hx v
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hη2 : η ≤ ε / 4 := min_le_right _ _
  have hg0 : 0 ≤ (g t).inner x v v := Global.inner_apply_self_nonneg x v
  rw [abs_le] at a1 a2 ⊢
  have b1 := mul_le_mul_of_nonneg_right hη1 hg0
  have b2 := mul_le_mul_of_nonneg_right hη2 hg0
  have b3 : ε * ((g t).inner x v v / 2) ≤ ε * (g s).inner x v v :=
    mul_le_mul_of_nonneg_left (by linarith) hε.le
  constructor <;> linarith

include he hcov hψ hsrc hτ hsep hG hgc in
/-- **The embeddings of a limit flow.** Maps `F i : H → M i` carrying `p` to the base points pull
the metrics back to ones that converge with all derivatives jointly in the index and the time and
relative to the limit uniformly on closed intervals of times, and exhibit `H` as the pointed limit
at each time at which it is complete. -/
theorem exists_limitEmbeddings [T2Space H] [SigmaCompactSpace H] [∀ i, T2Space (M i)] {o : κ}
    {p : H} (hp : p ∈ (e o).source) {x : ∀ i, M i}
    (hbase : ∀ᶠ i in atTop, ψ i o (e o p) = x i) :
    ∃ F : ∀ i, H → M i,
      (∀ t ∈ I, IsComplete (g t) → IsPointedLimit atTop (fun i => gM i t) x (g t) p F) ∧
      (∀ (y : H), ∀ t ∈ I, ∀ c ∈ IsManifold.maximalAtlas (𝓡 n) ∞ H, y ∈ c.source →
        TendstoNear (atTop ×ˢ 𝓝[I] t)
          (fun q : ℕ × ℝ => chartMetric (comapForm (F q.1) (gM q.1 q.2)) c)
          (chartMetric (g t).inner c) (c y)) ∧
      ∀ K, IsCompact K → ∀ b T, Icc b T ⊆ I → ∀ ε > 0, ∀ᶠ i in atTop, ∀ t ∈ Icc b T, ∀ y ∈ K,
        ∀ v : TangentSpace (𝓡 n) y,
          |Global.comapForm (gM i t) (F i) y v v - (g t).inner y v v| ≤
            ε * (g t).inner y v v := by
  have : Nonempty H := ⟨p⟩
  have : ∀ i, Nonempty (M i) := fun i => ⟨ψ i o (e o p)⟩
  have : LocallyCompactSpace H :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) H
  obtain ⟨F, hFp, hF⟩ := exists_isChartApproxAt_univ (l := atTop) (ψ := ψ)
    (fun b => contMDiffOn_of_mem_maximalAtlas (he b)) hsrc hτ hcov hp
  have hFex : ∀ y : H, ∃ a, y ∈ (e a).source ∧ IsChartApproxAt atTop ψ e F a y := fun y => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hcov.symm ▸ mem_univ y : y ∈ ⋃ b, (e b).source)
    exact ⟨a, ha, hF y a ha⟩
  have hsm : ∀ K, IsCompact K → ∀ᶠ i in atTop, InjOn (F i) K ∧ ∀ y ∈ K,
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ (F i) y ∧ Bijective (mfderiv (𝓡 n) (𝓡 n) (F i) y) := fun K hK =>
    (eventually_injOn_of_isChartApproxAt he hψ hsep hK fun y _ => hFex y).and
      (eventually_bijective_mfderiv_of_isChartApproxAt he hψ hK fun y _ => hFex y)
  have hjoint : ∀ (y : H), ∀ t ∈ I, ∀ c ∈ IsManifold.maximalAtlas (𝓡 n) ∞ H, y ∈ c.source →
      TendstoNear (atTop ×ˢ 𝓝[I] t)
        (fun q : ℕ × ℝ => chartMetric (comapForm (F q.1) (gM q.1 q.2)) c)
        (chartMetric (g t).inner c) (c y) := fun y t ht c hc hyc => by
    obtain ⟨a, ha, hFa⟩ := hFex y
    exact tendstoNear_comapForm_slices he hψ hG hFa ha ht hc hyc
  have hclose : ∀ K, IsCompact K → ∀ b T, Icc b T ⊆ I → ∀ ε > 0, ∀ᶠ i in atTop,
      ∀ t ∈ Icc b T, ∀ y ∈ K, ∀ v : TangentSpace (𝓡 n) y,
        |Global.comapForm (gM i t) (F i) y v v - (g t).inner y v v| ≤
          ε * (g t).inner y v v := fun K hK b T hsub ε hε =>
    eventually_abs_comapForm_sub_le he hψ hG hgc hK (fun y _ => hFex y) hsub hε
  refine ⟨F, fun t ht hcpl => ⟨hbase.mono fun i hi => (hFp i).trans hi,
    fun K hK => (hsm K hK).mono fun i hi y hy => (hi.2 y hy).1,
    fun K hK => (hsm K hK).mono fun i hi => hi.1, fun y => ?_, fun R => ?_⟩, hjoint, hclose⟩
  · exact (hjoint y t ht _ (IsManifold.chart_mem_maximalAtlas y) (mem_chart_source _ y)).comp_tendsto
      (σ := fun i : ℕ => (i, t))
      (tendsto_id.prodMk (tendsto_const_pure.mono_right (pure_le_nhdsWithin ht)))
      (Eventually.of_forall fun _ => rfl)
  let _ : RiemannianBundle (fun x : H => TangentSpace (𝓡 n) x) := ⟨(g t).toRiemannianMetric⟩
  set r := 2 * max R 0 + 1
  set K := {y | Manifold.riemannianEDist (𝓡 n) p y ≤ ENNReal.ofReal r} with hKdef
  have hK : IsCompact K := isCompact_setOf_riemannianEDist_le (g t) hcpl p r
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  refine ⟨K, hK, ?_⟩
  filter_upwards [hsm L hL, hclose L hL t t
    (by rw [Icc_self]; exact singleton_subset_iff.2 ht) (1 / 2) (by norm_num), hbase]
    with i hi hlow hb
  obtain ⟨Φ, hΦs, hΦF, hΦsm⟩ := exists_openPartialHomeomorph_interior hi.1
    (fun y hy => (hi.2 y hy).1) fun y hy => (hi.2 y hy).2
  intro z hz
  have hrR : ENNReal.ofReal R ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith [le_max_left R 0])
  obtain ⟨q, hq, hqz⟩ := exists_preimage_of_riemannianEDist_lt (g := g t) (h := gM i t) (Φ := Φ)
    (p := p) (R := ENNReal.ofReal r) hΦsm (by norm_num : (0 : ℝ) < 1 / 2)
    (fun y hy v => by
      have h1 := (abs_le.1 (hlow t ⟨le_rfl, le_rfl⟩ y (interior_subset (hΦs ▸ hy)) v)).1
      have h2 : 0 ≤ (g t).inner y v v := Global.inner_apply_self_nonneg y v
      rw [hΦF]
      linarith)
    hK (hΦs ▸ hKL) (fun y hy => hy.le) (z := z) (by
      rw [hΦF, hFp i, hb]
      exact lt_of_lt_of_le hz hrR)
  exact ⟨q, hq.le, hΦF ▸ hqz⟩

end Riemannian

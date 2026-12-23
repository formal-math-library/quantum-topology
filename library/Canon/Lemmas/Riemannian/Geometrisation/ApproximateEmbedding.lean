/-
Approximate maps are eventually embeddings of compact sets.
-/
import Canon.Lemmas.Gauge.Patching.Bootstrap
import Canon.Lemmas.Riemannian.Geometrisation.ApproximateGlue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Approximate maps are embeddings

Maps that approximate a chart `e b` of the limit, read in parametrisations `ψ i b` of manifolds `M i`, are
eventually local diffeomorphisms near the point, uniformly. If distinct points of the limit have
parametrised images that stay apart, they are eventually injective on compact sets.

* `SmoothConvergence.TendstoNearM.comp_chart_symm`: convergence read in another chart.
* `SmoothConvergence.IsChartApproxAt.exists_nhds_injOn`: the local statement.
* `SmoothConvergence.eventually_bijective_mfderiv_of_isChartApproxAt`,
  `eventually_injOn_of_isChartApproxAt`: local diffeomorphisms and injectivity on compact sets.
-/

open Filter Set Metric Function
open scoped Topology ContDiff Manifold

namespace SmoothConvergence

variable {ι κ : Type*} {l : Filter ι} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] [ChartedSpace E H]
  [IsManifold 𝓘(ℝ, E) ∞ H]

/-- Convergence near a point, read in any chart of the maximal atlas at the point. -/
theorem TendstoNearM.comp_chart_symm {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G]
    {f : ι → H → G} {g : H → G} {x : H} (h : TendstoNearM 𝓘(ℝ, E) l f g x)
    {c : OpenPartialHomeomorph H E} (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ H)
    (hx : x ∈ c.source) :
    TendstoNear l (fun i => f i ∘ c.symm) (g ∘ c.symm) (c x) := by
  set φ := extChartAt 𝓘(ℝ, E) x
  set O : Set E := c.target ∩ c.symm ⁻¹' φ.source
  have hO : IsOpen O := c.isOpen_inter_preimage_symm (isOpen_extChartAt_source x)
  have hzO : c x ∈ O := ⟨c.map_source hx, by
    rw [mem_preimage, c.left_inv hx]; exact mem_extChartAt_source x⟩
  have hχ : ContDiffOn ℝ ∞ (φ ∘ c.symm) O := by
    refine contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (x := x)).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hc).mono inter_subset_left) fun z hz => ?_)
    rw [← extChartAt_source 𝓘(ℝ, E)]
    exact hz.2
  have hpt : (φ ∘ c.symm) (c x) = φ x := by rw [comp_apply, c.left_inv hx]
  have h1 : TendstoNear l (fun i => f i ∘ φ.symm) (g ∘ φ.symm) ((φ ∘ c.symm) (c x)) := hpt ▸ h
  refine (h1.comp_right hO hzO hχ).congr (hO.mem_nhds hzO)
    (Eventually.of_forall fun i z hz => ?_) fun z hz => ?_
  · simp only [comp_apply, φ.left_inv hz.2]
  · simp only [comp_apply, φ.left_inv hz.2]

variable {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  {ψ : ∀ i, κ → OpenPartialHomeomorph E (M i)} {e : κ → OpenPartialHomeomorph H E}
  {F : ∀ i, H → M i} {b : κ} {x : H}

omit [∀ i, ChartedSpace E (M i)] in
/-- An approximate map, read in the chart and in the parametrisations, tends to the identity. -/
theorem IsChartApproxAt.tendstoNear_id (h : IsChartApproxAt l ψ e F b x)
    (he : e b ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ H) (hx : x ∈ (e b).source) :
    TendstoNear l (fun i z => (ψ i b).symm (F i ((e b).symm z))) id (e b x) :=
  (h.2.comp_chart_symm he hx).congr ((e b).open_target.mem_nhds ((e b).map_source hx))
    (Eventually.of_forall fun _ _ _ => rfl) fun _ hz => ((e b).right_inv hz).symm

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ H] in
/-- A member of the maximal atlas is differentiable with differentiable inverse. -/
theorem mdifferentiable_of_mem_maximalAtlas {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    {c : OpenPartialHomeomorph X E} (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) :
    c.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
  ⟨(contMDiffOn_of_mem_maximalAtlas hc).mdifferentiableOn (by simp),
    (contMDiffOn_symm_of_mem_maximalAtlas hc).mdifferentiableOn (by simp)⟩

/-- **Approximate maps are uniformly local diffeomorphisms.** -/
theorem IsChartApproxAt.exists_nhds_injOn (h : IsChartApproxAt l ψ e F b x)
    (he : e b ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ H) (hx : x ∈ (e b).source)
    (hψ : ∀ i, (ψ i b).symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ (M i)) :
    ∃ O, IsOpen O ∧ x ∈ O ∧ O ⊆ (e b).source ∧ ∀ᶠ i in l, InjOn (F i) O ∧ ∀ y ∈ O,
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (F i) y ∧
        Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F i) y) := by
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.1 h.1
  obtain ⟨O₁, hO₁, hO₁o, hxO₁⟩ := eventually_nhds_iff.1 hpb
  obtain ⟨V, hV, hxV, huV, -, hd⟩ := h.tendstoNear_id he hx
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV _ hxV
  set z₀ := e b x
  refine ⟨(e b).source ∩ e b ⁻¹' ball z₀ r ∩ O₁,
    ((e b).isOpen_inter_preimage isOpen_ball).inter hO₁o, ⟨⟨hx, mem_ball_self hr⟩, hxO₁⟩,
    fun y hy => hy.1.1, ?_⟩
  filter_upwards [hpa, huV, hd 1 1 le_rfl (1 / 2) (by norm_num)] with i hpai hui hd1
  set u : E → E := fun z => (ψ i b).symm (F i ((e b).symm z))
  -- the derivative is near the identity
  have hbound : ∀ z ∈ ball z₀ r, DifferentiableAt ℝ u z ∧
      ‖fderiv ℝ u z - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 := fun z hz => by
    have hdz : DifferentiableAt ℝ u z :=
      (hui.contDiffAt (hV.mem_nhds (hrV hz))).differentiableAt (by simp)
    refine ⟨hdz, ?_⟩
    have h1 := hd1 z (hrV hz)
    rw [norm_iteratedFDeriv_one, fderiv_sub hdz differentiableAt_id, fderiv_id] at h1
    exact h1.le
  have huinj : InjOn u (ball z₀ r) := fun z hz z' hz' heq => by
    have h1 := (convex_ball z₀ r).norm_image_sub_le_of_norm_fderiv_le'
      (fun w hw => (hbound w hw).1) (fun w hw => (hbound w hw).2) hz hz'
    rw [← heq, sub_self, zero_sub, norm_neg, ContinuousLinearMap.id_apply] at h1
    have h2 : ‖z' - z‖ = 0 := by linarith [norm_nonneg (z' - z)]
    exact (sub_eq_zero.1 (norm_eq_zero.1 h2)).symm
  have hubij : ∀ z ∈ ball z₀ r, Bijective (fderiv ℝ u z) := fun z hz => by
    have hi : Injective (fderiv ℝ u z) := (injective_iff_map_eq_zero _).2 fun v hv => by
      have h1 := ((fderiv ℝ u z - ContinuousLinearMap.id ℝ E).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hbound z hz).2 (norm_nonneg v))
      rw [sub_apply, hv, zero_sub, norm_neg, ContinuousLinearMap.id_apply] at h1
      exact norm_eq_zero.1 (by linarith [norm_nonneg v])
    exact ⟨hi, LinearMap.surjective_of_injective (f := (fderiv ℝ u z).toLinearMap) hi⟩
  refine ⟨fun y hy y' hy' heq => ?_, fun y hy => ?_⟩
  · refine (e b).injOn hy.1.1 hy'.1.1 (huinj hy.1.2 hy'.1.2 ?_)
    simp only [u, (e b).left_inv hy.1.1, (e b).left_inv hy'.1.1, heq]
  · have hψd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (ψ i b) (ψ i b).source :=
      contMDiffOn_symm_of_mem_maximalAtlas (hψ i)
    have hes : ∀ w ∈ (e b).source, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (e b) w := fun w hw =>
      contMDiffAt_of_mem_maximalAtlas he hw
    have hmem : ∀ w ∈ (e b).source ∩ e b ⁻¹' ball z₀ r ∩ O₁,
        u (e b w) ∈ (ψ i b).source ∧ ψ i b (u (e b w)) = F i w := fun w hw => by
      have h1 : F i w ∈ (ψ i b).target := hp hpai (hO₁ w hw.2)
      simp only [u, (e b).left_inv hw.1.1]
      exact ⟨(ψ i b).map_target h1, (ψ i b).right_inv h1⟩
    have hev : F i =ᶠ[𝓝 y] ψ i b ∘ (u ∘ e b) := by
      filter_upwards [(((e b).isOpen_inter_preimage isOpen_ball).inter hO₁o).mem_nhds hy] with w hw
      exact (hmem w hw).2.symm
    have hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ u (e b y) :=
      (hui.contDiffAt (hV.mem_nhds (hrV hy.1.2))).contMDiffAt
    have hψy := hψd.contMDiffAt ((ψ i b).open_source.mem_nhds (hmem y hy).1)
    have hue := hu.comp y (hes y hy.1.1)
    refine ⟨(hψy.comp y hue).congr_of_eventuallyEq hev, ?_⟩
    rw [hev.mfderiv_eq, mfderiv_comp y (hψy.mdifferentiableAt (by simp))
      (hue.mdifferentiableAt (by simp)), mfderiv_comp y (hu.mdifferentiableAt (by simp))
      ((hes y hy.1.1).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact ((mdifferentiable_of_mem_maximalAtlas (hψ i)).symm.mfderiv_bijective
      (hmem y hy).1).comp ((hubij _ hy.1.2).comp
        ((mdifferentiable_of_mem_maximalAtlas he).mfderiv_bijective hy.1.1))

/-- On a compact set of approximation the maps are eventually smooth with bijective
differentials. -/
theorem eventually_bijective_mfderiv_of_isChartApproxAt
    (he : ∀ a, e a ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ H)
    (hψ : ∀ i a, (ψ i a).symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ (M i)) {K : Set H}
    (hK : IsCompact K) (hF : ∀ x ∈ K, ∃ b, x ∈ (e b).source ∧ IsChartApproxAt l ψ e F b x) :
    ∀ᶠ i in l, ∀ x ∈ K, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (F i) x ∧
      Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F i) x) := by
  refine hK.induction_on (p := fun S => ∀ᶠ i in l, ∀ x ∈ S,
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (F i) x ∧ Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F i) x))
    (Eventually.of_forall fun _ x hx => absurd hx (notMem_empty x))
    (fun s t hst ht => ht.mono fun i hi x hx => hi x (hst hx))
    (fun s t hs ht => by
      filter_upwards [hs, ht] with i hi hi' x hx
      exact hx.elim (hi x) (hi' x)) fun x hxK => ?_
  obtain ⟨b, hx, h⟩ := hF x hxK
  obtain ⟨O, hO, hxO, -, hev⟩ := h.exists_nhds_injOn (he b) hx fun i => hψ i b
  exact ⟨O, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO), hev.mono fun i hi => hi.2⟩

/-- **Approximate maps are eventually injective on compact sets**, if parametrised images of
distinct points stay apart. -/
theorem eventually_injOn_of_isChartApproxAt
    (he : ∀ a, e a ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ H)
    (hψ : ∀ i a, (ψ i a).symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ (M i))
    (hsep : ∀ a c, ∀ z ∈ (e a).target, ∀ z' ∈ (e c).target, (e a).symm z ≠ (e c).symm z' →
      ∀ᶠ p in l ×ˢ 𝓝 (z, z'), ψ p.1 a p.2.1 ≠ ψ p.1 c p.2.2)
    {K : Set H} (hK : IsCompact K)
    (hF : ∀ x ∈ K, ∃ b, x ∈ (e b).source ∧ IsChartApproxAt l ψ e F b x) :
    ∀ᶠ i in l, InjOn (F i) K := by
  suffices h : ∀ᶠ i in l, ∀ q ∈ K ×ˢ K, F i q.1 = F i q.2 → q.1 = q.2 from
    h.mono fun i hi y hy y' hy' heq => hi (y, y') ⟨hy, hy'⟩ heq
  refine (hK.prod hK).induction_on
    (p := fun S => ∀ᶠ i in l, ∀ q ∈ S, F i q.1 = F i q.2 → q.1 = q.2)
    (Eventually.of_forall fun _ q hq => absurd hq (notMem_empty q))
    (fun s t hst ht => ht.mono fun i hi q hq => hi q (hst hq))
    (fun s t hs ht => by
      filter_upwards [hs, ht] with i hi hi' q hq
      exact hq.elim (hi q) (hi' q)) ?_
  rintro ⟨x, y⟩ ⟨hxK, hyK⟩
  obtain ⟨a, hxa, hFa⟩ := hF x hxK
  obtain ⟨c, hyc, hFc⟩ := hF y hyK
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨O, hO, hxO, -, hev⟩ := hFa.exists_nhds_injOn (he a) hxa fun i => hψ i a
    exact ⟨O ×ˢ O, mem_nhdsWithin_of_mem_nhds ((hO.prod hO).mem_nhds ⟨hxO, hxO⟩),
      hev.mono fun i hi q hq heq => hi.1 hq.1 hq.2 heq⟩
  · have hsep' := hsep a c _ ((e a).map_source hxa) _ ((e c).map_source hyc)
      (by rwa [(e a).left_inv hxa, (e c).left_inv hyc])
    have h1 : Tendsto (fun p : ι × H × H => (p.1, p.2.1)) (l ×ˢ 𝓝 (x, y)) (l ×ˢ 𝓝 x) :=
      tendsto_fst.prodMk ((continuous_fst.tendsto (x, y)).comp tendsto_snd)
    have h2 : Tendsto (fun p : ι × H × H => (p.1, p.2.2)) (l ×ˢ 𝓝 (x, y)) (l ×ˢ 𝓝 y) :=
      tendsto_fst.prodMk ((continuous_snd.tendsto (x, y)).comp tendsto_snd)
    have hread : Tendsto (fun p : ι × H × H =>
        (p.1, (ψ p.1 a).symm (F p.1 p.2.1), (ψ p.1 c).symm (F p.1 p.2.2)))
        (l ×ˢ 𝓝 (x, y)) (l ×ˢ 𝓝 (e a x, e c y)) := by
      rw [nhds_prod_eq (x := e a x)]
      exact tendsto_fst.prodMk ((tendsto_snd.comp (hFa.tendsto_prod.comp h1)).prodMk
        (tendsto_snd.comp (hFc.tendsto_prod.comp h2)))
    obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.1
      (((hread.eventually hsep').and (h1.eventually hFa.1)).and (h2.eventually hFc.1))
    refine ⟨{q | pb q}, mem_nhdsWithin_of_mem_nhds hpb, hpa.mono fun i hi q hq heq => ?_⟩
    obtain ⟨⟨hne, hta⟩, htc⟩ := hp hi hq
    refine absurd ?_ hne
    simp only [(ψ i a).right_inv hta, (ψ i c).right_inv htc]
    exact heq

end SmoothConvergence

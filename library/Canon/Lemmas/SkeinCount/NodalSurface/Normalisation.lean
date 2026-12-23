/-
Smooth maps of nodal surfaces are nodal maps.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.BorderedOrientation
import Canon.Lemmas.RiemannSurface.FilledPoints
import Canon.Lemmas.SkeinCount.NodalSurface.Branches
import Canon.Lemmas.SkeinCount.NodalSurface.Domain

/-!
# The normalisation of a nodal surface

A smooth map of a compact nodal surface comes from a nodal map: if the branches of the nodes are
taken apart, the surface becomes a compact Riemann surface with boundary.

## Main result

* `SkeinsOnBranes.IsNodalSurface.exists_nodalMap`.
-/

open EuclideanHalfSpace Filter Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SkeinsOnBranes

/-- Charts of nodes give branches. -/
theorem exists_isBranchSystem {J Z : Type} [TopologicalSpace Z] [T2Space Z] [Finite J]
    {k : J → NodeKind} {pt : J → Z} (hpt : Function.Injective pt)
    {ξ : ∀ d, OpenPartialHomeomorph Z (k d).model} (hs : ∀ d, pt d ∈ (ξ d).source)
    (h0 : ∀ d, (ξ d (pt d) : ℂ × ℂ) = 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ β : J → Bool → ℂ → Z, IsBranchSystem k β ∧ ∀ d i, ∀ t ∈ (k d).disc,
      β d i t ∈ (ξ d).source ∧ (ξ d (β d i t) : ℂ × ℂ) = (r * t : ℂ) • (k d).dir i := by
  obtain ⟨V, hV, hVd⟩ := (finite_range pt).t2_separation
  have hex (d i t) : ∃ w : (k d).model, t ∈ (k d).half → (w : ℂ × ℂ) = t • (k d).dir i := by
    by_cases ht : t ∈ (k d).half
    exacts [⟨⟨_, NodeKind.mem_model_iff.2 ⟨i, t, ht, rfl⟩⟩, fun _ => rfl⟩,
      ⟨ξ d (pt d), fun h => (ht h).elim⟩]
  choose w hw using hex
  have hwc (d i) : ContinuousOn (w d i) (k d).half := IsInducing.subtypeVal.continuousOn_iff.2
    (ContinuousOn.congr (by fun_prop) fun t ht => hw d i t ht)
  have hz (d) : (0 : ℂ) ∈ (k d).half := fun _ => le_rfl
  have hw0 (d i) : w d i 0 = ξ d (pt d) := Subtype.ext (by rw [hw d i 0 (hz d), h0, zero_smul])
  -- a common scale
  have h1 (d i) : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t ∈ (k d).disc, w d i (r * t) ∈ (ξ d).target ∧
      (ξ d).symm (w d i (r * t)) ∈ V (pt d) := by
    have h2 : (ξ d).target ∩ (ξ d).symm ⁻¹' V (pt d) ∈ 𝓝 (w d i 0) := by
      rw [hw0]
      refine ((ξ d).isOpen_inter_preimage_symm (hV _).2).mem_nhds ⟨(ξ d).map_source (hs d), ?_⟩
      rw [mem_preimage, (ξ d).left_inv (hs d)]
      exact (hV _).1
    obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhdsWithin_iff.1 (hwc d i 0 (hz d) h2)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hδ)] with r hr hrδ t ht
    have hr : 0 < r := hr
    have ht1 := mem_closedBall_zero_iff.1 ht.2
    refine h3 ⟨?_, fun h => ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      nlinarith [norm_nonneg t]
    · rw [Complex.im_ofReal_mul]
      exact mul_nonneg hr.le (ht.1 h)
  obtain ⟨r, h2, hr⟩ := ((eventually_all.2 fun d => eventually_all.2 (h1 d)).and
    self_mem_nhdsWithin).exists
  have hr : 0 < r := hr
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hrt {d t} (ht : t ∈ (k d).half) : (r * t : ℂ) ∈ (k d).half := fun h => by
    rw [Complex.im_ofReal_mul]
    exact mul_nonneg hr.le (ht h)
  have h3 (d i t) (ht : t ∈ (k d).disc) : (ξ d).symm (w d i (r * t)) ∈ (ξ d).source ∧
      (ξ d ((ξ d).symm (w d i (r * t))) : ℂ × ℂ) = (r * t : ℂ) • (k d).dir i := by
    rw [(ξ d).right_inv (h2 d i t ht).1, hw d i _ (hrt ht.1)]
    exact ⟨(ξ d).map_target (h2 d i t ht).1, rfl⟩
  refine ⟨r, hr, fun d i t => (ξ d).symm (w d i (r * t)), ⟨fun d i => ?_,
    fun d i s hs d' j t ht => ?_, fun d ρ hρ => ?_⟩, h3⟩
  · exact (ξ d).continuousOn_symm.comp ((hwc d i).comp (by fun_prop) fun t ht => hrt ht.1)
      fun t ht => (h2 d i t ht).1
  · refine ⟨fun h => ?_, ?_⟩
    · obtain rfl : d = d' := hpt (hVd.elim_set (mem_range_self d) (mem_range_self d') _
        (h2 d i s hs).2 (h ▸ (h2 d' j t ht).2))
      have h4 := congrArg (fun z => (ξ d z : ℂ × ℂ)) h
      simp only [(h3 d i s hs).2, (h3 d j t ht).2, NodeKind.smul_dir_eq_iff, mul_eq_zero, hr0,
        mul_right_inj' hr0, false_or] at h4
      exact ⟨rfl, h4⟩
    · rintro ⟨rfl, rfl, h4⟩
      refine (ξ d).injOn (h3 d i s hs).1 (h3 d j s ht).1 (Subtype.ext ?_)
      rw [(h3 d i s hs).2, (h3 d j s ht).2, NodeKind.smul_dir_eq_iff]
      exact ⟨rfl, h4.imp_left fun h => by rw [h, mul_zero]⟩
  · convert (ξ d).isOpen_inter_preimage (s := {w | ‖(k d).coord w‖ < r * ρ})
      (isOpen_lt (by fun_prop) continuous_const) using 1
    ext z
    constructor
    · rintro ⟨i, t, ht, ht1, rfl⟩
      have h4 := h3 d i t ⟨ht, mem_closedBall_zero_iff.2 (ht1.le.trans hρ)⟩
      refine ⟨h4.1, ?_⟩
      rw [mem_preimage, mem_ofPred_eq, h4.2, NodeKind.coord_smul_dir, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      exact mul_lt_mul_of_pos_left ht1 hr
    · rintro ⟨hz, hz1⟩
      obtain ⟨i, t, ht, hzt⟩ := NodeKind.mem_model_iff.1 (ξ d z).2
      rw [mem_preimage, mem_ofPred_eq, ← hzt, NodeKind.coord_smul_dir] at hz1
      have h4 : (r * (t / r) : ℂ) = t := mul_div_cancel₀ _ hr0
      refine ⟨i, t / r, fun h => ?_, ?_, ?_⟩
      · rw [Complex.div_ofReal_im]
        exact div_nonneg (ht h) hr.le
      · rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_iff₀' hr]
      · rw [h4, show w d i t = ξ d z from Subtype.ext ((hw d i t ht).trans hzt), (ξ d).left_inv hz]

open BorderedRiemannSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {R S Z : Type} [TopologicalSpace R] [ChartedSpace (EuclideanHalfSpace 2) R]
  [TopologicalSpace S] [TopologicalSpace Z] {ι : R → Z} {f : Z → X} {d : Z} {k : NodeKind}
  {ξ : OpenPartialHomeomorph Z k.model}

/-- **The end of a branch of a node** has a chart of a Riemann surface with boundary, if the branch
`γ` is in a space over the nodal surface. -/
theorem IsNodeChart.exists_isChartOver [T2Space S] (h : IsNodeChart E ι f d k ξ) {ν : S → Z}
    {γ : ℂ → S} {i : Bool} {r : ℝ} (hr : 0 < r) (hγ : ContinuousOn γ k.disc)
    (hγξ : ∀ t ∈ k.disc, ν (γ t) ∈ ξ.source ∧ (ξ (ν (γ t)) : ℂ × ℂ) = (r * t : ℂ) • k.dir i)
    (hn : γ '' (k.half ∩ closedBall 0 (1 / 2)) ∈ 𝓝 (γ 0)) {j : R → S} (hj : ∀ x, ν (j x) = ι x) :
    ∃ φ : OpenPartialHomeomorph S (EuclideanHalfSpace 2), γ 0 ∈ φ.source ∧ IsChartOver j φ ∧
      (0 < (toComplex (φ (γ 0))).im ↔ k ≠ .hyperbolic) ∧ ∀ s ∈ φ.source,
        toComplex (φ s) - toComplex (φ (γ 0)) ∈ k.half ∧ ν s ∈ ξ.source ∧ (ξ (ν s) : ℂ × ℂ) =
          (r * (toComplex (φ s) - toComplex (φ (γ 0))) : ℂ) • k.dir i := by
  obtain ⟨c, hc, hc0, hck⟩ : ∃ c : ℂ, 0 ≤ c.im ∧ (0 < c.im ↔ k ≠ .hyperbolic) ∧
      ∀ z : ℂ, ‖z - c‖ ≤ 1 → (z - c ∈ k.half ↔ 0 ≤ z.im) := by
    by_cases hk : k = .hyperbolic
    · exact ⟨0, le_rfl, by simp [hk], fun z _ => by simp [NodeKind.half, hk]⟩
    · refine ⟨Complex.I, by simp, by simp [hk], fun z hz => ?_⟩
      have h1 := (abs_le.1 ((Complex.abs_im_le_norm _).trans hz)).1
      rw [Complex.sub_im, Complex.I_im] at h1
      exact iff_of_true (fun h => (hk h).elim) (by linarith)
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  let K : Set (EuclideanHalfSpace 2) := {v | ‖toComplex v - c‖ ≤ 1 / 2}
  have hK {v : EuclideanHalfSpace 2} (hv : v ∈ K) : toComplex v - c ∈ k.disc := by
    have h1 : ‖toComplex v - c‖ ≤ 1 := le_trans hv (by norm_num)
    exact ⟨(hck _ h1).2 v.2, mem_closedBall_zero_iff.2 h1⟩
  have hKc : IsCompact K := by
    have h1 : K = ofComplex '' ({z | 0 ≤ z.im} ∩ closedBall c (1 / 2)) := by
      ext v
      constructor
      · exact fun hv => ⟨toComplex v, ⟨v.2, mem_closedBall_iff_norm.2 hv⟩, ofComplex_toComplex v⟩
      · rintro ⟨z, ⟨hz, hzc⟩, rfl⟩
        rw [mem_ofPred_eq, toComplex_ofComplex hz]
        exact mem_closedBall_iff_norm.1 hzc
    rw [h1]
    exact ((isCompact_closedBall c _).inter_left (isClosed_le continuous_const
      Complex.continuous_im)).image continuous_ofComplex
  let ψ : EuclideanHalfSpace 2 → S := fun v => γ (toComplex v - c)
  have hψ : ContinuousOn ψ K := hγ.comp (continuous_toComplex.sub continuous_const).continuousOn
    fun v hv => hK hv
  have hψi : InjOn ψ K := fun v hv w hw hvw => by
    have h1 := congrArg (fun s => k.coord (ξ (ν s))) hvw
    simp only [ψ, (hγξ _ (hK hv)).2, (hγξ _ (hK hw)).2, NodeKind.coord_smul_dir,
      mul_right_inj' hr0, sub_left_inj] at h1
    exact toComplex_injective h1
  have hv₀ : toComplex (ofComplex c) = c := toComplex_ofComplex hc
  have hψ0 : ψ (ofComplex c) = γ 0 := by simp only [ψ, hv₀, sub_self]
  obtain ⟨φ, hφ0, hφK, hφ⟩ := SimplePolyhedron.exists_openPartialHomeomorph hKc hψ hψi
    (c := ofComplex c) (by
      have h1 : ‖toComplex (ofComplex c) - c‖ < 1 / 2 := by simp [hv₀]
      filter_upwards [(continuous_toComplex.sub
        continuous_const).norm.continuousAt.eventually_lt_const h1] with v hv using hv.le) (by
      rw [hψ0]
      refine Filter.mem_of_superset hn ?_
      rintro _ ⟨t, ⟨ht, ht1⟩, rfl⟩
      have ht1 := mem_closedBall_zero_iff.1 ht1
      have h1 : toComplex (ofComplex (t + c)) = t + c := toComplex_ofComplex
        ((hck _ (by rw [add_sub_cancel_right]; linarith)).1 (by rwa [add_sub_cancel_right]))
      exact ⟨ofComplex (t + c), by simpa [K, h1] using ht1,
        by simp only [ψ, h1, add_sub_cancel_right]⟩)
  have hφc : toComplex (φ.symm (γ 0)) = c := by
    rw [← hψ0, ← hφ, φ.left_inv hφ0, hv₀]
  have h1 {s : S} (hs : s ∈ φ.target) : toComplex (φ.symm s) - c ∈ k.half ∧ ν s ∈ ξ.source ∧
      (ξ (ν s) : ℂ × ℂ) = (r * (toComplex (φ.symm s) - c) : ℂ) • k.dir i := by
    have h2 := hK (hφK (φ.map_target hs))
    have h3 : γ (toComplex (φ.symm s) - c) = s := (hφ _).symm.trans (φ.right_inv hs)
    have h4 := hγξ _ h2
    rw [h3] at h4
    exact ⟨h2.1, h4⟩
  have h2 {s : S} (hs : s ∈ φ.target) : toComplex (φ.symm s) = k.coord (ξ (ν s)) / r + c := by
    rw [(h1 hs).2.2, NodeKind.coord_smul_dir, mul_div_cancel_left₀ _ hr0, sub_add_cancel]
  refine ⟨φ.symm, ?_, ⟨fun e he => ?_, fun x hx hxs => ?_⟩, ?_, fun s hs => ?_⟩
  · rw [← hψ0, ← hφ]
    exact φ.map_source hφ0
  · refine DifferentiableOn.congr (f := fun z => k.coord (ξ (ι (e.symm (ofComplex z)))) / r + c)
      (((k.coord.differentiable.comp_differentiableOn ((h.differentiableOn e he).mono ?_)).div_const
        _).add_const _) ?_
    · rintro z ⟨hz, hze, hzs⟩
      exact ⟨hz, hze, hj _ ▸ (h1 hzs).2.1⟩
    · rintro z ⟨-, -, hzs⟩
      rw [← hj]
      exact h2 hzs
  · have h3 := h1 hxs
    rw [hj] at h3
    obtain ⟨rfl, h4⟩ := h.im_eq_zero x hx h3.2.1
    have h5 : c.im = 0 := le_antisymm (not_lt.1 fun h => hc0.1 h rfl) hc
    rw [h2 hxs, hj, Complex.add_im, h5, add_zero, Complex.div_ofReal_im]
    exact div_eq_zero_iff.2 (.inl h4)
  · rwa [hφc]
  · rw [hφc]
    exact h1 hs

/-- **Every smooth map of a compact nodal surface comes from a nodal map**, a map of its
normalisation. -/
theorem IsNodalSurface.exists_nodalMap [CompactSpace Z] [T2Space Z] [BorderedRiemannSurface R]
    (h : IsNodalSurface E ι f) : ∃ (u : NodalMap E X) (e : u.Domain ≃ₜ Z) (j : R → u.carrier),
      (∀ p, f (e (u.toDomain p)) = u.toFun p) ∧ IsOpenEmbedding j ∧ IsHolomorphic j ∧
        range j = u.overNodesᶜ ∧ ∀ x, e (u.toDomain (j x)) = ι x := by
  classical
  have := h.finite_compl_range.to_subtype
  have := Fintype.ofFinite ↥(range ι)ᶜ
  choose k ξ hξ using fun d : ↥(range ι)ᶜ => h.exists_isNodeChart d d.2
  obtain ⟨r, hr, β, hβ, hβξ⟩ := exists_isBranchSystem Subtype.val_injective
    (fun d => (hξ d).mem_source) fun d => (hξ d).apply_eq
  have h0 (d) : (0 : ℂ) ∈ (k d).disc := ⟨fun _ => le_rfl, by simp⟩
  obtain ⟨S, _, ν, γ, _, _, hν, hνs, hγ, hγβ, hγ0, hfib, hγn⟩ := hβ.exists_normalisation
  have hν0 (d i) : ν (γ d i 0) = d := by
    rw [hγβ d i 0 (h0 d)]
    refine (ξ d).injOn (hβξ d i 0 (h0 d)).1 (hξ d).mem_source (Subtype.ext ?_)
    rw [(hβξ d i 0 (h0 d)).2, (hξ d).apply_eq, mul_zero, zero_smul]
  -- the points of `R`
  choose j hj using fun x => hνs (ι x)
  have hju {s x} (hs : ν s = ι x) : s = j x := by
    rcases hfib s (j x) (hs.trans (hj x).symm) with h1 | ⟨d, i, i', h1, h2⟩
    · exact h1
    · exact (d.2 ⟨x, by rw [← hj, h2, hν0]⟩).elim
  have hjr : range j = ν ⁻¹' range ι := by
    ext s
    exact ⟨fun ⟨x, hx⟩ => ⟨x, hx ▸ (hj x).symm⟩, fun ⟨x, hx⟩ => ⟨x, (hju hx.symm).symm⟩⟩
  have hjc : Continuous j := continuous_iff_isClosed.2 fun C hC => by
    have h1 : j ⁻¹' C = ι ⁻¹' (ν '' C) := by
      ext x
      exact ⟨fun hx => ⟨_, hx, hj x⟩, fun ⟨s, hs, hsx⟩ => mem_preimage.2 (hju hsx ▸ hs)⟩
    exact h1 ▸ (hν.isClosedMap C hC).preimage h.isOpenEmbedding.continuous
  have hjo : IsOpenEmbedding j := ⟨.of_comp hjc hν ((funext hj : ν ∘ j = ι) ▸
    h.isOpenEmbedding.isEmbedding), hjr ▸ h.isOpenEmbedding.isOpen_range.preimage hν⟩
  have hnode {s} : s ∉ range j ↔ ∃ d i, s = γ d i 0 := by
    rw [hjr]
    constructor
    · intro hs
      rcases hfib s (γ ⟨ν s, hs⟩ false 0) (hν0 ⟨ν s, hs⟩ _).symm with h1 | ⟨d, i, i', h1, -⟩
      exacts [⟨_, _, h1⟩, ⟨d, i, h1⟩]
    · rintro ⟨d, i, rfl⟩
      rw [mem_preimage, hν0]
      exact d.2
  -- the charts
  choose φ hφ0 hφ hφk hφξ using fun d i => (hξ d).exists_isChartOver hr (hγ d i)
    (fun t ht => by rw [hγβ d i t ht]; exact hβξ d i t ht) (hγn d i) hj
  have hfin : (range j)ᶜ.Finite := (finite_range fun q : ↥(range ι)ᶜ × Bool => γ q.1 q.2 0).subset
    fun s hs => by
      obtain ⟨d, i, rfl⟩ := hnode.1 hs
      exact ⟨(d, i), rfl⟩
  obtain ⟨_, _, hat⟩ := exists_atlas_eq hjo hfin fun s hs => by
    obtain ⟨d, i, rfl⟩ := hnode.1 hs
    exact ⟨φ d i, hφ0 d i, hφ d i⟩
  have hφa (d i) : φ d i ∈ atlas (EuclideanHalfSpace 2) S := hat ▸ hφ d i
  have hint (d i) : γ d i 0 ∈ (𝓡∂ 2).interior S ↔ k d ≠ .hyperbolic :=
    (isInteriorPoint_iff (hφa d i) (hφ0 d i)).trans (hφk d i)
  have hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (f ∘ ν) := fun s => by
    by_cases hs : s ∈ range j
    · obtain ⟨x, rfl⟩ := hs
      refine contMDiffAt_of_comp hjo hat ?_
      rw [Function.comp_assoc, (funext hj : ν ∘ j = ι)]
      exact h.contMDiff x
    · obtain ⟨d, i, rfl⟩ := hnode.1 hs
      obtain ⟨g, hg, hgf⟩ := (hξ d).exists_contMDiffWithinAt i
      let m : ℂ → ℂ := fun z => r * (z - toComplex (φ d i (γ d i 0)))
      have hm : ContDiff ℝ ∞ m := by fun_prop
      let w : S → ℂ := fun s => m (toComplex (φ d i s))
      have hw : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ w (γ d i 0) :=
        hm.contMDiff.contMDiffAt.comp _ (contMDiffAt_toComplex (hφa d i) (hφ0 d i))
      have hw0 : w (γ d i 0) = 0 := by simp [w, m]
      have hφn := (φ d i).open_source.mem_nhds (hφ0 d i)
      have h1 {s} (hs : s ∈ (φ d i).source) : w s ∈ (k d).half := fun hk => by
        rw [Complex.im_ofReal_mul]
        exact mul_nonneg hr.le ((hφξ d i s hs).1 hk)
      refine ((ContMDiffWithinAt.comp _ (hw0.symm ▸ hg) hw.contMDiffWithinAt fun s hs =>
        h1 hs).contMDiffAt hφn).congr_of_eventuallyEq ?_
      filter_upwards [hφn] with s hs using hgf _ (hφξ d i s hs).2.1 _ (h1 hs) (hφξ d i s hs).2.2
  -- the nodes
  let N : Finset (Sym2 S) := Finset.univ.image fun d => s(γ d false 0, γ d true 0)
  have hN {p q} : s(p, q) ∈ N ↔ ∃ d i, p = γ d i 0 ∧ q = γ d (!i) 0 := by
    simp [N, eq_comm]
  have hd {d d' i i'} (h : γ d i 0 = γ d' i' 0) : d = d' :=
    Subtype.ext ((hν0 d i).symm.trans (h ▸ hν0 d' i'))
  let u : NodalMap E X :=
    { carrier := S
      orientation := SkeinCount.BorderedRiemannSurface.orientation S
      orientation_eq := fun _ => rfl
      toFun := f ∘ ν
      contMDiff_toFun := hf
      nodes := N
      isNodeSet := by
        intro p q hpq
        obtain ⟨d, i, rfl, rfl⟩ := hN.1 hpq
        refine ⟨by simp only [Function.comp_apply, hν0], by rw [hint, hint], fun h1 => ?_,
          fun q' hq' => ?_⟩
        · rw [hint, ((hγ0 d i _).1 h1).resolve_right (by simp)]
          exact NodeKind.noConfusion
        · obtain ⟨d', i', h1, rfl⟩ := hN.1 hq'
          obtain rfl := hd h1
          rw [hγ0] at h1 ⊢
          exact h1.imp_right fun h => by rw [h] }
  have hu {p q : u.carrier} : u.toDomain p = u.toDomain q ↔ ν p = ν q := by
    rw [u.toDomain_eq_iff]
    constructor
    · rintro (rfl | h1)
      · rfl
      · obtain ⟨d, i, rfl, rfl⟩ := hN.1 h1
        rw [hν0, hν0]
    · intro h1
      rcases hfib p q h1 with h1 | ⟨d, i, i', rfl, rfl⟩
      · exact .inl h1
      · by_cases hi : i' = i
        · exact .inl (by rw [hi])
        · exact .inr (hN.2 ⟨d, i, rfl, by rw [Bool.eq_not_of_ne hi]⟩)
  let g : u.Domain → Z := Quot.lift ν fun p q h1 => hu.1 (Quot.sound h1)
  have hg : Function.Bijective g := by
    refine ⟨?_, fun z => (hνs z).imp' u.toDomain fun _ => id⟩
    rintro ⟨p⟩ ⟨q⟩ h1
    exact hu.2 h1
  have := u.isQuotientMap_toDomain.surjective.compactSpace u.isQuotientMap_toDomain.continuous
  have hgc : Continuous (Equiv.ofBijective g hg) := u.isQuotientMap_toDomain.continuous_iff.2 hν
  refine ⟨u, hgc.homeoOfEquivCompactToT2, j, fun _ => rfl, hjo, ⟨hjc, fun e he e' he' =>
    (hat.subset he' : IsChartOver j e').isHolomorphicInside e he⟩, ?_, hj⟩
  refine compl_injective (Set.ext fun s => ?_)
  rw [compl_compl, mem_compl_iff, hnode]
  constructor
  · rintro ⟨d, i, rfl⟩
    exact ⟨_, hN.2 ⟨d, i, rfl, rfl⟩, Sym2.mem_mk_left _ _⟩
  · rintro ⟨n, hn, q, rfl⟩
    obtain ⟨d, i, h1, -⟩ := hN.1 hn
    exact ⟨d, i, h1⟩

end SkeinsOnBranes

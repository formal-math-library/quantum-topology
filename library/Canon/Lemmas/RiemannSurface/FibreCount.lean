/-
The number of preimages under a holomorphic map to the sphere.
-/
import Canon.Lemmas.RiemannSurface.OpenMapping
import Canon.Lemmas.RiemannSurface.SphereCharts
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The number of preimages under a holomorphic map to the sphere

A point is simple for a map when the map is injective near it.  For a holomorphic map of a compact
Riemann surface all but finitely many values have simple preimages only, and near such a value the
number of preimages does not change.  So for a map to the sphere it is the same for all these
values.

## Main results

* `RiemannSurfaceFibre.finite_not_simple_value`: the values with a preimage that is not simple.
* `RiemannSurfaceFibre.eventually_ncard_preimage_eq`: near a value with simple preimages.
* `RiemannSurfaceFibre.finite_ncard_preimage_ne`: the number of preimages for maps to the sphere.
-/

open Set Filter Topology
open scoped Manifold

namespace RiemannSurfaceFibre

/-- Near a point an analytic function is constant, or it is injective near every other point. -/
theorem eventually_eq_or_eventually_injOn {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    (∀ᶠ w in 𝓝 z, f w = f z) ∨ ∀ᶠ w in 𝓝[≠] z, ∃ U ∈ 𝓝 w, InjOn f U := by
  rcases hf.deriv.eventually_eq_zero_or_eventually_ne_zero with h | h
  · left
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h.and hf.eventually_analyticAt)
    filter_upwards [Metric.ball_mem_nhds z hr] with w hw
    exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z r).isPreconnected
      (fun u hu => (hb u hu).2.differentiableAt.differentiableWithinAt) (fun u hu => (hb u hu).1)
      hw (Metric.mem_ball_self hr)
  · right
    filter_upwards [h, hf.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with w hw hfw
    have hs := hfw.hasStrictDerivAt.hasStrictFDerivAt_equiv hw
    exact ⟨_, (hs.toOpenPartialHomeomorph f).open_source.mem_nhds
      hs.mem_toOpenPartialHomeomorph_source, (hs.toOpenPartialHomeomorph f).injOn⟩

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] {f : X → Y}

/-- Near a point a holomorphic map is constant, or it is injective near every other point. -/
theorem eventually_eq_or_simple (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (x : X) :
    (∀ᶠ y in 𝓝 x, f y = f x) ∨ ∀ᶠ y in 𝓝[≠] x, ∃ U ∈ 𝓝 y, InjOn f U := by
  have hx := mem_chart_source ℂ x
  have hfx := mem_chart_source ℂ (f x)
  have hV : IsOpen ((chartAt ℂ x).source ∩ f ⁻¹' (chartAt ℂ (f x)).source) :=
    (chartAt ℂ x).open_source.inter ((chartAt ℂ (f x)).open_source.preimage hf.continuous)
  have hg := (mdifferentiableOn_iff_of_mem_maximalAtlas' (IsManifold.chart_mem_maximalAtlas x)
    (IsManifold.chart_mem_maximalAtlas (f x)) inter_subset_left fun _ h => h.2).1
      (hf.mdifferentiableOn (s := (chartAt ℂ x).source ∩ f ⁻¹' (chartAt ℂ (f x)).source))
  simp only [mfld_simps] at hg
  have ha := hg.analyticAt
    (((chartAt ℂ x).isOpen_image_of_subset_source hV inter_subset_left).mem_nhds
      (mem_image_of_mem _ ⟨hx, hfx⟩))
  have hval : ∀ y ∈ (chartAt ℂ x).source,
      (chartAt ℂ (f x) ∘ f ∘ (chartAt ℂ x).symm) (chartAt ℂ x y) = chartAt ℂ (f x) (f y) :=
    fun y hy => by simp [(chartAt ℂ x).left_inv hy]
  refine (eventually_eq_or_eventually_injOn ha).imp (fun h => ?_) fun h => ?_
  · filter_upwards [((chartAt ℂ x).continuousAt hx).eventually h, hV.mem_nhds ⟨hx, hfx⟩]
      with y hy hyV
    rw [hval y hyV.1, hval x hx] at hy
    exact (chartAt ℂ (f x)).injOn hyV.2 hfx hy
  · have ht : Tendsto (chartAt ℂ x) (𝓝[≠] x) (𝓝[≠] (chartAt ℂ x x)) :=
      tendsto_nhdsWithin_iff.2 ⟨((chartAt ℂ x).continuousAt hx).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds ((chartAt ℂ x).open_source.mem_nhds hx)] with y hy hys h
        exact hy ((chartAt ℂ x).injOn hys hx h)⟩
    filter_upwards [ht.eventually h, nhdsWithin_le_nhds (hV.mem_nhds ⟨hx, hfx⟩)]
      with y ⟨U, hU, hinj⟩ hyV
    refine ⟨_, inter_mem (hV.mem_nhds hyV)
      (((chartAt ℂ x).continuousAt hyV.1).preimage_mem_nhds hU),
      fun a ha b hb hab => (chartAt ℂ x).injOn ha.1.1 hb.1.1 (hinj ha.2 hb.2 ?_)⟩
    rw [hval a ha.1.1, hval b hb.1.1, hab]

/-- **All but finitely many values have simple preimages only.** -/
theorem finite_not_simple_value [CompactSpace X] (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    {q | ∃ x, f x = q ∧ ∀ U ∈ 𝓝 x, ¬ InjOn f U}.Finite := by
  have hloc : ∀ x : X, ∃ U ∈ 𝓝 x, (f '' (U ∩ {x | ∀ U ∈ 𝓝 x, ¬ InjOn f U})).Subsingleton := by
    intro x
    rcases eventually_eq_or_simple hf x with h | h
    · exact ⟨_, h, by rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩; exact hy.1.trans hz.1.symm⟩
    · refine ⟨_, mem_nhdsWithin_iff_eventually.1 h, ?_⟩
      rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
      have key : ∀ w ∈ {y | y ∈ ({x}ᶜ : Set X) → ∃ U ∈ 𝓝 y, InjOn f U} ∩
          {x | ∀ U ∈ 𝓝 x, ¬ InjOn f U}, w = x := fun w hw => by
        by_contra hne
        obtain ⟨U, hU, hi⟩ := hw.1 hne
        exact hw.2 U hU hi
      rw [key y hy, key z hz]
  choose U hU hsub using hloc
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover U hU
  refine (t.finite_toSet.biUnion fun x _ => (hsub x).finite).subset ?_
  rintro _ ⟨x, rfl, hx⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht.symm.subset (mem_univ x))
  exact mem_iUnion₂.2 ⟨y, hy, mem_image_of_mem f ⟨hxy, hx⟩⟩

/-- **Near a value with simple preimages the number of preimages does not change.** -/
theorem eventually_ncard_preimage_eq [CompactSpace X] [T2Space X] [T2Space Y]
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {q : Y} (hq : ∀ x, f x = q → ∃ U ∈ 𝓝 x, InjOn f U) :
    ∀ᶠ p in 𝓝 q, (f ⁻¹' {p}).ncard = (f ⁻¹' {q}).ncard := by
  have hfin : (f ⁻¹' {q}).Finite := by
    refine (isClosed_singleton.preimage hf.continuous).isCompact.finite
      (isDiscrete_iff_nhdsWithin.2 fun x hx => ?_)
    obtain ⟨U, hU, hinj⟩ := hq x hx
    refine le_antisymm (le_pure_iff.2 ?_) (pure_le_nhdsWithin hx)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hU] with y hy hyU
    exact hinj hyU (mem_of_mem_nhds hU) (hy.trans hx.symm)
  obtain ⟨O, hO, hdisj⟩ := hfin.t2_separation
  have hloc : ∀ x ∈ f ⁻¹' {q}, ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ O x ∧ InjOn f U := fun x hx => by
    obtain ⟨U, hU, hinj⟩ := hq x hx
    exact ⟨interior U ∩ O x, isOpen_interior.inter (hO x).2, ⟨mem_interior_iff_mem_nhds.2 hU,
      (hO x).1⟩, inter_subset_right, hinj.mono (inter_subset_left.trans interior_subset)⟩
  choose! U hUo hxU hUO hinj using hloc
  have himg : ∀ x ∈ f ⁻¹' {q}, f '' U x ∈ 𝓝 q := fun x hx =>
    (RiemannSurfaceOpenMapping.isOpen_image_of_mdifferentiableOn_of_injOn (hUo x hx)
      hf.mdifferentiableOn (hinj x hx)).mem_nhds ⟨x, hxU x hx, hx⟩
  have hclosed : IsClosed (f '' (⋃ x ∈ f ⁻¹' {q}, U x)ᶜ) :=
    ((isOpen_biUnion hUo).isClosed_compl.isCompact.image hf.continuous).isClosed
  have hnot : q ∉ f '' (⋃ x ∈ f ⁻¹' {q}, U x)ᶜ := by
    rintro ⟨x, hx, hxq⟩
    exact hx (mem_biUnion hxq (hxU x hxq))
  filter_upwards [(biInter_mem hfin).2 himg, hclosed.isOpen_compl.mem_nhds hnot] with p hp hp'
  choose! g hgU hgp using fun x hx => mem_iInter₂.1 hp x hx
  rw [← InjOn.ncard_image (f := g) (s := f ⁻¹' {q}) fun x hx y hy hxy => ?_]
  · congr 1
    ext y
    refine ⟨fun hy => ?_, ?_⟩
    · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (not_not.1 fun h => hp' ⟨y, h, hy⟩)
      exact ⟨x, hx, hinj x hx (hgU x hx) hyx ((hgp x hx).trans hy.symm)⟩
    · rintro ⟨x, hx, rfl⟩
      exact hgp x hx
  · by_contra hne
    exact disjoint_left.1 (hdisj hx hy hne) (hUO x hx (hgU x hx)) (hUO y hy (hxy ▸ hgU y hy))

open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold

/-- **All but finitely many points of the sphere have equally many preimages** under a holomorphic
map, as many as any point with simple preimages. -/
theorem finite_ncard_preimage_ne [CompactSpace X] [T2Space X] {f : X → OnePoint ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {q : OnePoint ℂ}
    (hq : ∀ x, f x = q → ∃ U ∈ 𝓝 x, InjOn f U) :
    {p | (f ⁻¹' {p}).ncard ≠ (f ⁻¹' {q}).ncard}.Finite := by
  set B := {q | ∃ x, f x = q ∧ ∀ U ∈ 𝓝 x, ¬ InjOn f U} with hBdef
  have hB : B.Finite := finite_not_simple_value hf
  have hsimple : ∀ p ∉ B, ∀ x, f x = p → ∃ U ∈ 𝓝 x, InjOn f U := fun p hp x hx => by
    by_contra! h
    exact hp ⟨x, hx, h⟩
  have hS : IsPreconnected (((↑) ⁻¹' B)ᶜ : Set ℂ) :=
    ((hB.preimage OnePoint.coe_injective.injOn).countable.isConnected_compl_of_one_lt_rank
      (by simp)).isPreconnected
  have hcont : ContinuousOn (fun z : ℂ => (f ⁻¹' {(z : OnePoint ℂ)}).ncard)
      (((↑) ⁻¹' B)ᶜ : Set ℂ) := fun z hz => ContinuousAt.continuousWithinAt <|
    (continuousAt_const (y := (f ⁻¹' {(z : OnePoint ℂ)}).ncard)).congr <|
      (OnePoint.continuous_coe.continuousAt.eventually
        (eventually_ncard_preimage_eq hf (hsimple _ hz))).mono fun _ h => h.symm
  -- a point near `q` outside `B`
  obtain ⟨O, hOsub, hO, hqO⟩ := eventually_nhds_iff.1 (eventually_ncard_preimage_eq hf hq)
  obtain ⟨_, ⟨hzO, hzB⟩, z, rfl⟩ := mem_closure_iff.1 (OnePoint.denseRange_coe q) (O \ B)
    (hO.sdiff hB.isClosed) ⟨hqO, fun ⟨x, hx, h⟩ => let ⟨U, hU, hi⟩ := hq x hx; h U hU hi⟩
  refine (hB.insert OnePoint.infty).subset fun p hp => ?_
  induction p using OnePoint.rec with
  | infty => exact mem_insert _ _
  | coe w => exact .inr (by_contra fun hw => hp ((hS.constant hcont hw hzB).trans (hOsub _ hzO)))

end RiemannSurfaceFibre

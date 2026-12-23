/-
Proper holomorphic functions with one simple value.
-/
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Proper holomorphic functions of degree one

A holomorphic function on a connected open set of a Riemann surface that maps it properly to the
plane and takes some value exactly once, injectively nearby, is injective: the values taken once
and simply form a set that is open and closed in the connected complement of the countably many
critical values.

## Main results

* `RiemannSurface.DegreeOne.exists_injOn_of_deriv_ne_zero`.
* `RiemannSurface.DegreeOne.nhds_le_map_nhds`.
* `RiemannSurface.DegreeOne.injOn`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace RiemannSurface.DegreeOne

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {O : Set X} {h : X → ℂ}

/-- The function is injective near `x`. -/
def IsSimpleAt (O : Set X) (h : X → ℂ) (x : X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧ InjOn h U

/-- The function read in the chart at `z` is analytic. -/
theorem analyticAt_comp_symm (hO : IsOpen O) (hh : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h O) (z : X)
    {y : ℂ} (hy : y ∈ (chartAt ℂ z).target) (hyO : (chartAt ℂ z).symm y ∈ O) :
    AnalyticAt ℂ (h ∘ (chartAt ℂ z).symm) y := by
  set φ := chartAt ℂ z
  have hV : IsOpen (φ.target ∩ φ.symm ⁻¹' O) :=
    φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hO
  refine DifferentiableOn.analyticAt (fun w hw => ?_) (hV.mem_nhds ⟨hy, hyO⟩)
  have := ((hh _ hw.2).mdifferentiableAt (hO.mem_nhds hw.2)).comp w
    (mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) (chart_mem_atlas ℂ z) hw.1)
  exact (mdifferentiableAt_iff_differentiableAt.1 this).differentiableWithinAt

/-- Where the derivative in a chart does not vanish the function is injective nearby. -/
theorem exists_injOn_of_deriv_ne_zero (hO : IsOpen O) (hh : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h O)
    (z : X) {x : X} (hx : x ∈ (chartAt ℂ z).source) (hxO : x ∈ O)
    (hd : deriv (h ∘ (chartAt ℂ z).symm) (chartAt ℂ z x) ≠ 0) : IsSimpleAt O h x := by
  set φ := chartAt ℂ z
  have hg : AnalyticAt ℂ (h ∘ φ.symm) (φ x) :=
    analyticAt_comp_symm hO hh z (φ.map_source hx) (by rwa [φ.left_inv hx])
  obtain ⟨W, hWsub, hW, hxW⟩ :=
    _root_.mem_nhds_iff.1 (hg.hasStrictDerivAt.eventually_left_inverse hd)
  refine ⟨(φ.source ∩ φ ⁻¹' W) ∩ O,
    (φ.continuousOn.isOpen_inter_preimage φ.open_source hW).inter hO,
    ⟨⟨hx, hxW⟩, hxO⟩, inter_subset_right, fun a ha b hb hab => ?_⟩
  refine φ.injOn ha.1.1 hb.1.1 ?_
  have ea := hWsub ha.1.2
  have eb := hWsub hb.1.2
  simp only [mem_ofPred_eq, Function.comp_apply, φ.left_inv ha.1.1, φ.left_inv hb.1.1] at ea eb
  rw [← ea, ← eb, hab]

/-- Near a point where the function is not locally constant the other points are simple. -/
theorem eventually_isSimpleAt (hO : IsOpen O) (hh : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h O) {z : X}
    (hz : z ∈ O) (hne : ¬ ∀ᶠ y in 𝓝 z, h y = h z) : ∀ᶠ y in 𝓝[≠] z, IsSimpleAt O h y := by
  set φ := chartAt ℂ z
  have hzs : z ∈ φ.source := mem_chart_source ℂ z
  have hg : AnalyticAt ℂ (h ∘ φ.symm) (φ z) :=
    analyticAt_comp_symm hO hh z (φ.map_source hzs) (by rwa [φ.left_inv hzs])
  rcases hg.deriv.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem h0 (hg.eventually_analyticAt))
    have hconst : ∀ w ∈ ball (φ z) r, (h ∘ φ.symm) w = (h ∘ φ.symm) (φ z) := fun w hw =>
      isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
        (fun v hv => (hball hv).2.differentiableAt.differentiableWithinAt)
        (fun v hv => by
          have e : deriv (h ∘ φ.symm) v = 0 := (hball hv).1
          ext
          simpa using e)
        hw (mem_ball_self hr)
    refine absurd ?_ hne
    filter_upwards [φ.open_source.mem_nhds hzs,
      (φ.continuousAt hzs).preimage_mem_nhds (ball_mem_nhds _ hr)] with y hy hy'
    simpa [φ.left_inv hy, φ.left_inv hzs] using hconst (φ y) hy'
  · have hmap : Tendsto φ (𝓝[≠] z) (𝓝[≠] φ z) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(φ.continuousAt hzs).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds hzs)] with y hy hys he
      exact hy (φ.injOn hys hzs he)
    filter_upwards [hmap.eventually h0,
      mem_nhdsWithin_of_mem_nhds ((φ.open_source.inter hO).mem_nhds ⟨hzs, hz⟩)] with y hd hy
    exact exists_injOn_of_deriv_ne_zero hO hh z hy.1 hy.2 hd

/-- Where the function is not locally constant it is open. -/
theorem nhds_le_map_nhds (hO : IsOpen O) (hh : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h O) {z : X}
    (hz : z ∈ O) (hne : ¬ ∀ᶠ y in 𝓝 z, h y = h z) : 𝓝 (h z) ≤ map h (𝓝 z) := by
  set φ := chartAt ℂ z
  have hzs : z ∈ φ.source := mem_chart_source ℂ z
  have hg : AnalyticAt ℂ (h ∘ φ.symm) (φ z) :=
    analyticAt_comp_symm hO hh z (φ.map_source hzs) (by rwa [φ.left_inv hzs])
  have he : (h ∘ φ.symm) ∘ φ =ᶠ[𝓝 z] h := by
    filter_upwards [φ.open_source.mem_nhds hzs] with y hy
    simp [φ.left_inv hy]
  rcases hg.eventually_constant_or_nhds_le_map_nhds with h0 | h0
  · refine absurd ?_ hne
    filter_upwards [(φ.continuousAt hzs).eventually h0, φ.open_source.mem_nhds hzs] with y hy hys
    simpa [φ.left_inv hys, φ.left_inv hzs] using hy
  · refine (le_of_eq ?_).trans (h0.trans (le_of_eq ?_))
    · simp [φ.left_inv hzs]
    · rw [← φ.map_nhds_eq hzs, Filter.map_map]
      exact Filter.map_congr he

omit [IsManifold 𝓘(ℂ) 1 X] in
/-- A simple point has no constant neighbourhood. -/
theorem IsSimpleAt.not_eventually_const {x : X} (hx : IsSimpleAt O h x) :
    ¬ ∀ᶠ y in 𝓝 x, h y = h x := fun hc => by
  obtain ⟨U, hU, hxU, -, hinj⟩ := hx
  set φ := chartAt ℂ x
  have hxs : x ∈ φ.source := mem_chart_source ℂ x
  have h1 : ∀ᶠ y in 𝓝 x, y = x := by
    filter_upwards [hc, hU.mem_nhds hxU] with y hy hyU
    exact hinj hyU hxU hy
  have h2 : Tendsto φ.symm (𝓝 (φ x)) (𝓝 x) := by
    simpa [φ.left_inv hxs] using (φ.continuousAt_symm (φ.map_source hxs)).tendsto
  have h3 : ∀ᶠ w in 𝓝[≠] (φ x), False := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (h2.eventually h1),
      mem_nhdsWithin_of_mem_nhds (φ.open_target.mem_nhds (φ.map_source hxs)),
      self_mem_nhdsWithin] with w hw hwt hne
    exact hne (by rw [← φ.right_inv hwt, show φ.symm w = x from hw]; rfl)
  exact (NeBot.ne inferInstance) (eventually_false_iff_eq_bot.1 h3)

variable [T2Space X]

/-- **A proper holomorphic function with one value taken once and simply is injective.** -/
theorem injOn (hO : IsOpen O) (hOc : IsPreconnected O) (hh : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h O)
    (hsurj : SurjOn h O univ) (hprop : ∀ R : ℝ, IsCompact (O ∩ h ⁻¹' closedBall 0 R)) {z₀ : X}
    (hz₀ : z₀ ∈ O) (hs : IsSimpleAt O h z₀) (huniq : ∀ z ∈ O, h z = h z₀ → z = z₀) :
    InjOn h O ∧ ∀ z ∈ O, 𝓝 (h z) ≤ map h (𝓝 z) := by
  -- the function is nowhere locally constant
  have hne : ∀ z ∈ O, ¬ ∀ᶠ y in 𝓝 z, h y = h z := by
    have hA : IsOpen {z ∈ O | ∀ᶠ y in 𝓝 z, h y = h z} := by
      refine isOpen_iff_mem_nhds.2 fun z ⟨hz, hc⟩ => ?_
      filter_upwards [hO.mem_nhds hz, hc.eventually_nhds] with y hy hyc
      exact ⟨hy, hyc.mono fun x hx => hx.trans hyc.self_of_nhds.symm⟩
    have hB : IsOpen {z ∈ O | ¬ ∀ᶠ y in 𝓝 z, h y = h z} := by
      refine isOpen_iff_mem_nhds.2 fun z ⟨hz, hc⟩ => ?_
      have := eventually_isSimpleAt hO hh hz hc
      rw [eventually_nhdsWithin_iff] at this
      filter_upwards [hO.mem_nhds hz, this] with y hy hys
      refine ⟨hy, ?_⟩
      by_cases hyz : y = z
      · exact hyz ▸ hc
      · exact (hys hyz).not_eventually_const
    intro z hz hc
    obtain ⟨y, -, hy, hy'⟩ := hOc _ _ hA hB
      (fun y hy => (em _).imp (fun e => ⟨hy, e⟩) fun e => ⟨hy, e⟩) ⟨z, hz, hz, hc⟩
      ⟨z₀, hz₀, hz₀, hs.not_eventually_const⟩
    exact hy'.2 hy.2
  have hopen : ∀ z ∈ O, 𝓝 (h z) ≤ map h (𝓝 z) := fun z hz =>
    nhds_le_map_nhds hO hh hz (hne z hz)
  have hcont : ∀ z ∈ O, ContinuousAt h z := fun z hz =>
    (hh.continuousOn.continuousAt (hO.mem_nhds hz))
  -- the critical values
  set B := {z ∈ O | ¬ IsSimpleAt O h z}
  have hfin : ∀ R : ℝ, (B ∩ h ⁻¹' closedBall 0 R).Finite := fun R => by
    have : ∀ z ∈ O ∩ h ⁻¹' closedBall 0 R, {y | y ∈ B → y = z} ∈ 𝓝 z := fun z hz => by
      filter_upwards [eventually_nhdsWithin_iff.1 (eventually_isSimpleAt hO hh hz.1 (hne z hz.1))]
        with y hy hyB
      exact by_contra fun e => hyB.2 (hy e)
    obtain ⟨t, -, ht⟩ := (hprop R).elim_nhds_subcover (fun z => {y | y ∈ B → y = z}) this
    refine t.finite_toSet.subset fun y hy => ?_
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht ⟨hy.1.1, hy.2⟩)
    exact (hyz hy.1) ▸ hz
  set C := h '' B
  have hC : C.Countable := by
    refine Set.Countable.image (Set.Countable.mono ?_ (countable_iUnion fun n : ℕ =>
      (hfin n).countable)) h
    intro y hy
    obtain ⟨n, hn⟩ := exists_nat_ge ‖h y‖
    exact mem_iUnion.2 ⟨n, hy, by simpa using hn⟩
  have hWc : IsPreconnected Cᶜ :=
    (hC.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
      ).isPreconnected
  have hdense : Dense Cᶜ := hC.dense_compl ℝ
  -- the values taken once, and those taken twice
  set G := {w : ℂ | ∃ z ∈ O, h z = w ∧ IsSimpleAt O h z ∧ ∀ z' ∈ O, h z' = w → z' = z}
  set T := {w : ℂ | ∃ z ∈ O, ∃ z' ∈ O, z ≠ z' ∧ h z = w ∧ h z' = w}
  have hT : IsOpen T := by
    refine isOpen_iff_mem_nhds.2 fun w ⟨z, hz, z', hz', hzz, e, e'⟩ => ?_
    obtain ⟨V, V', hV, hV', hzV, hzV', hd⟩ := t2_separation hzz
    have i1 := hopen z hz (image_mem_map (inter_mem (hV.mem_nhds hzV) (hO.mem_nhds hz)))
    have i2 := hopen z' hz' (image_mem_map (inter_mem (hV'.mem_nhds hzV') (hO.mem_nhds hz')))
    rw [e] at i1
    rw [e'] at i2
    filter_upwards [i1, i2]
    rintro v ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact ⟨a, ha.2, b, hb.2, fun e => Set.disjoint_left.1 hd ha.1 (e ▸ hb.1), rfl, hab⟩
  have hG : IsOpen G := by
    refine isOpen_iff_mem_nhds.2 fun w ⟨z, hz, e, ⟨U, hU, hzU, hUO, hinj⟩, hu⟩ => ?_
    have hK : IsCompact (h '' ((O ∩ h ⁻¹' closedBall 0 (‖w‖ + 1)) \ U)) :=
      ((hprop _).diff hU).image_of_continuousOn fun x hx => (hcont x hx.1.1).continuousWithinAt
    have hw : w ∉ h '' ((O ∩ h ⁻¹' closedBall 0 (‖w‖ + 1)) \ U) := by
      rintro ⟨x, ⟨⟨hxO, -⟩, hxU⟩, hxw⟩
      exact hxU (hu x hxO hxw ▸ hzU)
    have i1 := hopen z hz (image_mem_map (hU.mem_nhds hzU))
    rw [e] at i1
    filter_upwards [i1, hK.isClosed.isOpen_compl.mem_nhds hw, ball_mem_nhds w one_pos]
    rintro v ⟨a, ha, rfl⟩ hv hv'
    refine ⟨a, hUO ha, rfl, ⟨U, hU, ha, hUO, hinj⟩, fun b hb hab => ?_⟩
    by_cases hbU : b ∈ U
    · exact hinj hbU ha hab
    · refine absurd ⟨b, ⟨⟨hb, ?_⟩, hbU⟩, hab⟩ hv
      rw [mem_preimage, hab, mem_closedBall, dist_zero_right]
      have := mem_ball.1 hv'
      rw [dist_eq_norm] at this
      linarith [norm_le_norm_add_norm_sub' (h a) w]
  have hcover : Cᶜ ⊆ G ∪ T := fun w hw => by
    obtain ⟨z, hz, e⟩ := hsurj (mem_univ w)
    have hsz : IsSimpleAt O h z := by_contra fun hn => hw ⟨z, ⟨hz, hn⟩, e⟩
    by_cases hu : ∀ z' ∈ O, h z' = w → z' = z
    · exact Or.inl ⟨z, hz, e, hsz, hu⟩
    · push Not at hu
      obtain ⟨z', hz', e', hne'⟩ := hu
      exact Or.inr ⟨z, hz, z', hz', hne'.symm, e, e'⟩
  have hdis : G ∩ T = ∅ := eq_empty_iff_forall_notMem.2 fun w ⟨⟨z, _, _, _, hu⟩,
    ⟨a, ha, b, hb, hab, ea, eb⟩⟩ => hab ((hu a ha ea).trans (hu b hb eb).symm)
  have hnT : ∀ w ∈ Cᶜ, w ∉ T := by
    intro w hw hwT
    have h₀ : h z₀ ∈ Cᶜ ∩ G := ⟨fun ⟨x, hx, e⟩ => hx.2 (huniq x hx.1 e ▸ hs),
      z₀, hz₀, rfl, hs, huniq⟩
    obtain ⟨y, -, hy⟩ := hWc G T hG hT hcover ⟨_, h₀⟩ ⟨w, hw, hwT⟩
    exact eq_empty_iff_forall_notMem.1 hdis y hy
  refine ⟨fun a ha b hb hab => by_contra fun hne' => ?_, hopen⟩
  have hmem : h a ∈ T := ⟨a, ha, b, hb, hne', rfl, hab.symm⟩
  obtain ⟨v, hv, hvT⟩ := hdense.exists_mem_open hT ⟨_, hmem⟩
  exact hnT v hv hvT

end RiemannSurface.DegreeOne

end

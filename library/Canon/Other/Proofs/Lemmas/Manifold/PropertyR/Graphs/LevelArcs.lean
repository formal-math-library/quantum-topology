import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.Charts
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.LevelCurves
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain

/-!
# The arcs of a regular level between fat vertices

A regular zero set in the sphere that runs in rays inside finitely many disjoint chart discs, and
is closed away from their centres, pairs the rays: from each ray a smooth arc of the zero set runs
to another one, outside the open unit discs. Along an arc the function is positive on one side, so
the two ends see opposite signs.

## Main definitions

* `Canon.PropertyR.RayLevel`: the data.

## Main results

* `Canon.PropertyR.RayLevel.exists_arcs`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped ContDiff RealInnerProductSpace

namespace Canon.PropertyR

/-- Space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- Four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- A continuous injection of an open set of the plane into the sphere is open. -/
theorem isOpen_image_sphere {g : ℂ → Sphere2} {U : Set ℂ} (hU : IsOpen U)
    (hc : ContinuousOn g U) (hi : InjOn g U) : IsOpen (g '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨w, hw, rfl⟩
  set x := g w with hx
  set φ := Sphere2.complexChart (-x) with hφ
  have hxs : x ∈ φ.source := by
    rw [hφ, Sphere2.complexChart_source]; exact ne_neg_of_mem_unit_sphere ℝ x
  set W := U ∩ g ⁻¹' φ.source
  have hWo : IsOpen W := hc.isOpen_inter_preimage hU φ.open_source
  have hopen := isOpen_image_of_continuousOn_injOn hWo
    (φ.continuousOn.comp (hc.mono inter_subset_left) fun z hz => hz.2)
    fun a ha b hb e => hi ha.1 hb.1 (φ.injOn ha.2 hb.2 e)
  refine Filter.mem_of_superset ((φ.continuousOn.isOpen_inter_preimage φ.open_source hopen).mem_nhds
    ⟨hxs, w, ⟨hw, hxs⟩, rfl⟩) ?_
  rintro y ⟨hys, z, hz, hzy⟩
  exact ⟨z, hz.1, φ.injOn hz.2 hys hzy⟩

/-- A punctured level that runs in rays in chart discs about the points left out. -/
structure RayLevel (V D : Type*) [Fintype V] extends PuncturedLevel V where
  /-- The chart discs. -/
  chart : V → ℂ → Sphere2
  centre_eq : ∀ v, centre v = chart v 0
  contDiffOn_chart : ∀ v, ContDiffOn ℝ ∞ (fun w => (chart v w).1) (ball 0 2)
  injOn_chart : ∀ v, InjOn (chart v) (ball 0 2)
  chartDet_pos : ∀ v, ∀ w ∈ ball (0 : ℂ) 2, 0 < chartDet (chart v) w
  disjoint_chart : Pairwise fun v v' => Disjoint (chart v '' ball 0 2) (chart v' '' ball 0 2)
  /-- The vertex of a ray. -/
  base : D → V
  /-- The direction of a ray. -/
  point : D → ℂ
  norm_point : ∀ d, ‖point d‖ = 1
  eq_of_point_eq : ∀ {d e}, base d = base e → point d = point e → d = e
  mem_zeros_iff : ∀ v, ∀ w ∈ ball (0 : ℂ) 2, chart v w ∈ toPuncturedLevel.zeros ↔
    ∃ d r, base d = v ∧ r ∈ Ioo (0 : ℝ) 2 ∧ w = (r : ℂ) * point d

namespace RayLevel

variable {V D : Type*} [Fintype V] (Z : RayLevel V D)

/-- A point of a ray in the chart. -/
def rayPoint (d : D) (r : ℝ) : Sphere2 := Z.chart (Z.base d) ((r : ℂ) * Z.point d)

/-- A point of a ray in the lift. -/
def ray (d : D) (r : ℝ) : E₄ := Z.lift (Z.rayPoint d r).1

theorem rayPoint_mem_ball (d : D) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 2) :
    (r : ℂ) * Z.point d ∈ ball (0 : ℂ) 2 := by
  simp [Z.norm_point, abs_of_pos hr.1, hr.2]

theorem rayPoint_mem (d : D) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 2) :
    Z.rayPoint d r ∈ Z.zeros :=
  (Z.mem_zeros_iff _ _ (Z.rayPoint_mem_ball d hr)).2 ⟨d, r, rfl, hr, rfl⟩

theorem ray_mem (d : D) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 2) : Z.ray d r ∈ Z.curves :=
  mem_image_of_mem _ (Z.rayPoint_mem d hr)

theorem continuousOn_chart (v : V) : ContinuousOn (Z.chart v) (ball 0 2) :=
  IsInducing.subtypeVal.continuousOn_iff.2 (Z.contDiffOn_chart v).continuousOn

theorem continuousOn_rayPoint (d : D) : ContinuousOn (Z.rayPoint d) (Ioo 0 2) :=
  (Z.continuousOn_chart _).comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
    fun _ hr => Z.rayPoint_mem_ball d hr

theorem continuousOn_ray (d : D) : ContinuousOn (Z.ray d) (Ioo 0 2) :=
  Z.continuousOn_lift.comp (Z.continuousOn_rayPoint d) fun _ hr => Z.rayPoint_mem d hr

/-- The rays are apart. -/
theorem eq_of_ray_eq {d e : D} {r s : ℝ} (hr : r ∈ Ioo (0 : ℝ) 2) (hs : s ∈ Ioo (0 : ℝ) 2)
    (h : Z.ray d r = Z.ray e s) : d = e ∧ r = s := by
  have h1 : Z.rayPoint d r = Z.rayPoint e s :=
    Subtype.ext (by simpa [ray] using congrArg PuncturedLevel.flatten h)
  have hb : Z.base d = Z.base e := Z.disjoint_chart.eq fun hd => hd.ne_of_mem
    (mem_image_of_mem _ (Z.rayPoint_mem_ball d hr))
    (mem_image_of_mem _ (Z.rayPoint_mem_ball e hs)) h1
  rw [rayPoint, rayPoint, ← hb] at h1
  have h2 := Z.injOn_chart _ (Z.rayPoint_mem_ball d hr) (Z.rayPoint_mem_ball e hs) h1
  have hn := congrArg (fun w : ℂ => ‖w‖) h2
  simp [Z.norm_point, abs_of_pos hr.1, abs_of_pos hs.1] at hn
  subst hn
  exact ⟨Z.eq_of_point_eq hb (mul_left_cancel₀ (by exact_mod_cast hr.1.ne') h2), rfl⟩

/-- No compact set holds the inner part of a ray. -/
theorem not_isCompact_of_ray (d : D) {K : Set E₄} (hK : IsCompact K) :
    ¬ Z.ray d '' Ioc 0 1 ⊆ K := by
  intro hsub
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (PiLp.continuous_apply 2 _ 3).continuousOn
  have h0 : Tendsto (fun r : ℝ => Z.depth (Z.rayPoint d r).1) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun r : ℝ => Z.depth (Z.rayPoint d r).1) 0 := by
        refine (Z.contDiff_depth.continuous.comp continuous_subtype_val).continuousAt.comp ?_
        refine ContinuousAt.comp (f := fun r : ℝ => (r : ℂ) * Z.point d)
          ((Z.continuousOn_chart _).continuousAt (isOpen_ball.mem_nhds (by simp))) (by fun_prop)
      have hz : Z.depth (Z.rayPoint d 0).1 = 0 :=
        (Z.depth_eq_zero_iff _).2 ⟨Z.base d, by simp [rayPoint, Z.centre_eq]⟩
      exact (hz ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_two (α := ℝ))] with r hr
      exact Z.depth_pos (Z.rayPoint_mem d hr)
  obtain ⟨r, hr, hr1⟩ := (((tendsto_inv_nhdsGT_zero.comp h0).eventually_gt_atTop M).and
    (Ioc_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
  have h := hM _ (hsub (mem_image_of_mem _ hr1))
  rw [Real.norm_eq_abs, ray, PuncturedLevel.lift_three] at h
  exact (lt_of_lt_of_le hr ((le_abs_self _).trans h)).false

/-- Times on an injective curve of unit speed follow a continuous path on it continuously. -/
theorem continuousOn_time {γ : ℝ → E₄} (hγ : IsUnitCurve Z.curves γ univ) (hi : Injective γ)
    {X : Type*} [TopologicalSpace X] {f : X → E₄} {A : Set X} (hf : ContinuousOn f A)
    (hfγ : ∀ x ∈ A, f x ∈ range γ) : ContinuousOn (fun x => invFun γ (f x)) A := by
  intro x hx
  obtain ⟨t, ht⟩ := hfγ x hx
  obtain ⟨U, τ, hU, htU, hτc, -, hτ⟩ :=
    hγ.exists_local_inverse Z.isSubmanifold_curves t one_pos
  rw [ht] at htU
  have hev : ∀ᶠ y in 𝓝[A] x, f y ∈ U ∧ y ∈ A :=
    ((hf x hx).eventually (hU.mem_nhds htU)).and self_mem_nhdsWithin
  have key : ∀ y, f y ∈ U → y ∈ A → invFun γ (f y) = τ (f y) := fun y hy hyA => by
    obtain ⟨s, hs⟩ := hfγ y hyA
    exact hi ((invFun_eq ⟨s, hs⟩).trans (hτ _ ⟨hs ▸ hγ.mapsTo (mem_univ s), hy⟩).2.symm)
  refine ContinuousWithinAt.congr_of_eventuallyEq
    ((hτc.continuousOn.continuousAt (hU.mem_nhds htU)).comp_continuousWithinAt (hf x hx))
    (hev.mono fun y hy => key y hy.1 hy.2) (key x htU hx)

/-- The curve through a ray, run outwards at unit speed from the point at radius one. -/
theorem exists_curve (d : D) : ∃ (γ : ℝ → E₄) (τ : ℝ → ℝ), IsUnitCurve Z.curves γ univ ∧
    Injective γ ∧ τ 1 = 0 ∧ StrictMonoOn τ (Ioo 0 2) ∧
    (∀ r ∈ Ioo (0 : ℝ) 2, γ (τ r) = Z.ray d r) ∧ Iic 0 ⊆ τ '' Ioc 0 1 ∧
    ContinuousOn τ (Ioo 0 2) := by
  have hS := Z.isSubmanifold_curves
  have h1 : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := ⟨one_pos, one_lt_two⟩
  obtain ⟨γ, hγ, hγ0⟩ := hS.exists_isUnitCurve Z.isClosed_curves (Z.ray_mem d h1)
  have hrange : ∀ r ∈ Ioo (0 : ℝ) 2, Z.ray d r ∈ range γ := fun r hr => by
    rw [hγ.range_eq_connectedComponentIn hS 0, hγ0]
    exact (isPreconnected_Ioo.image _ (Z.continuousOn_ray d)).subset_connectedComponentIn
      (mem_image_of_mem _ h1) (by rintro _ ⟨s, hs, rfl⟩; exact Z.ray_mem d hs)
      (mem_image_of_mem _ hr)
  have hinj : Injective γ := by
    rcases hγ.periodic_or_injective hS with h | ⟨T, hT, hper, -⟩
    · exact h
    · refine absurd ?_ (Z.not_isCompact_of_ray d
        (isCompact_Icc.image (hγ.continuous) : IsCompact (γ '' Icc 0 (0 + T))))
      rw [hper.image_Icc hT 0]
      exact image_subset_iff.2 fun r hr => hrange r ⟨hr.1, hr.2.trans_lt one_lt_two⟩
  set τ := fun r => invFun γ (Z.ray d r)
  have hτγ : ∀ r ∈ Ioo (0 : ℝ) 2, γ (τ r) = Z.ray d r := fun r hr => invFun_eq (hrange r hr)
  have hτc : ContinuousOn τ (Ioo 0 2) :=
    Z.continuousOn_time hγ hinj (Z.continuousOn_ray d) hrange
  have hτi : InjOn τ (Ioo 0 2) := fun r hr s hs h =>
    (Z.eq_of_ray_eq hr hs (by rw [← hτγ r hr, h, hτγ s hs])).2
  have hτ1 : τ 1 = 0 := by
    show invFun γ (Z.ray d 1) = 0
    rw [← hγ0, leftInverse_invFun hinj]
  -- orient the curve outwards
  suffices key : ∀ (γ : ℝ → E₄) (τ : ℝ → ℝ), IsUnitCurve Z.curves γ univ → Injective γ →
      ContinuousOn τ (Ioo 0 2) → StrictMonoOn τ (Ioo 0 2) → τ 1 = 0 →
      (∀ r ∈ Ioo (0 : ℝ) 2, γ (τ r) = Z.ray d r) → Iic 0 ⊆ τ '' Ioc 0 1 by
    rcases hτc.strictMonoOn_of_injOn_Ioo zero_lt_two hτi with hm | hm
    · exact ⟨γ, τ, hγ, hinj, hτ1, hm, hτγ, key γ τ hγ hinj hτc hm hτ1 hτγ, hτc⟩
    · have hn : IsUnitCurve Z.curves (fun t => γ (-t)) univ := hγ.comp_neg isOpen_univ
      have hi' : Injective fun t => γ (-t) := hinj.comp neg_injective
      have h' : ∀ r ∈ Ioo (0 : ℝ) 2, γ (- -τ r) = Z.ray d r := fun r hr => by
        rw [neg_neg]; exact hτγ r hr
      exact ⟨_, fun r => -τ r, hn, hi', by simp [hτ1],
        fun a ha b hb hab => neg_lt_neg (hm ha hb hab),
        h', key _ _ hn hi' hτc.neg (fun a ha b hb hab => neg_lt_neg (hm ha hb hab))
          (by simp [hτ1]) h',
        hτc.neg⟩
  intro γ τ hγ hinj hτc hm hτ1 hτγ t ht
  have hex : ∃ r ∈ Ioc (0 : ℝ) 1, τ r ≤ t := by
    by_contra! hlt
    refine Z.not_isCompact_of_ray d (isCompact_Icc.image (hγ.continuous) :
      IsCompact (γ '' Icc t 0)) ?_
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨τ r, ⟨(hlt r hr).le, hτ1 ▸ hm.monotoneOn ⟨hr.1, hr.2.trans_lt one_lt_two⟩
      ⟨one_pos, one_lt_two⟩ hr.2⟩, hτγ r ⟨hr.1, hr.2.trans_lt one_lt_two⟩⟩
  obtain ⟨r, hr, hrt⟩ := hex
  obtain ⟨s, hs, hst⟩ := intermediate_value_Icc hr.2
    (hτc.mono fun s hs => ⟨hr.1.trans_le hs.1, hs.2.trans_lt one_lt_two⟩) ⟨hrt, hτ1 ▸ ht⟩
  exact ⟨s, ⟨hr.1.trans_le hs.1, hs.2⟩, hst⟩

/-- The curve through a ray. -/
def curve (d : D) : ℝ → E₄ := (Z.exists_curve d).choose

/-- The time of a point of a ray. -/
def time (d : D) : ℝ → ℝ := (Z.exists_curve d).choose_spec.choose

theorem curve_spec (d : D) : IsUnitCurve Z.curves (Z.curve d) univ ∧ Injective (Z.curve d) ∧
    Z.time d 1 = 0 ∧ StrictMonoOn (Z.time d) (Ioo 0 2) ∧
    (∀ r ∈ Ioo (0 : ℝ) 2, Z.curve d (Z.time d r) = Z.ray d r) ∧
    Iic 0 ⊆ Z.time d '' Ioc 0 1 ∧ ContinuousOn (Z.time d) (Ioo 0 2) :=
  (Z.exists_curve d).choose_spec.choose_spec

theorem isUnitCurve_curve (d : D) : IsUnitCurve Z.curves (Z.curve d) univ := (Z.curve_spec d).1

theorem injective_curve (d : D) : Injective (Z.curve d) := (Z.curve_spec d).2.1

theorem curve_zero (d : D) : Z.curve d 0 = Z.ray d 1 := by
  rw [← (Z.curve_spec d).2.2.1]
  exact (Z.curve_spec d).2.2.2.2.1 1 ⟨one_pos, one_lt_two⟩

theorem exists_curve_eq_ray (d : D) {t : ℝ} (ht : t ≤ 0) :
    ∃ r ∈ Ioc (0 : ℝ) 1, Z.curve d t = Z.ray d r := by
  obtain ⟨r, hr, rfl⟩ := (Z.curve_spec d).2.2.2.2.2.1 ht
  exact ⟨r, hr, (Z.curve_spec d).2.2.2.2.1 r ⟨hr.1, hr.2.trans_lt one_lt_two⟩⟩

theorem eq_of_curve_nonpos {d e : D} {s t : ℝ} (hs : s ≤ 0) (ht : t ≤ 0)
    (h : Z.curve d s = Z.curve e t) : d = e := by
  obtain ⟨r, hr, h1⟩ := Z.exists_curve_eq_ray d hs
  obtain ⟨r', hr', h2⟩ := Z.exists_curve_eq_ray e ht
  exact (Z.eq_of_ray_eq ⟨hr.1, hr.2.trans_lt one_lt_two⟩ ⟨hr'.1, hr'.2.trans_lt one_lt_two⟩
    (h1.symm.trans (h.trans h2))).1

theorem range_curve_eq {d e : D} {s t : ℝ} (h : Z.curve d s = Z.curve e t) :
    range (Z.curve d) = range (Z.curve e) := by
  rw [(Z.isUnitCurve_curve d).range_eq_connectedComponentIn Z.isSubmanifold_curves s,
    (Z.isUnitCurve_curve e).range_eq_connectedComponentIn Z.isSubmanifold_curves t, h]

/-- Two curves with one image run in opposite directions. -/
theorem exists_reverse {d e : D} (hne : d ≠ e) (h : range (Z.curve d) = range (Z.curve e)) :
    ∃ g : ℝ → ℝ, Continuous g ∧ StrictAnti g ∧ (∀ t, Z.curve e (g t) = Z.curve d t) ∧
      ∃ T, 0 < T ∧ g T = 0 := by
  set g := fun t => invFun (Z.curve e) (Z.curve d t)
  have hg : ∀ t, Z.curve e (g t) = Z.curve d t := fun t =>
    invFun_eq (h.subset (mem_range_self t))
  have hgc : Continuous g := continuousOn_univ.1 <|
    Z.continuousOn_time (Z.isUnitCurve_curve e) (Z.injective_curve e)
      (Z.isUnitCurve_curve d).contDiffOn.continuousOn fun t _ => h.subset (mem_range_self t)
  have hgi : Injective g := fun a b hab => Z.injective_curve d (by rw [← hg a, hab, hg b])
  obtain ⟨T, hT⟩ : ∃ T, g T = 0 := by
    obtain ⟨T, hT⟩ := h.symm.subset (mem_range_self 0)
    exact ⟨T, Z.injective_curve e (by rw [hg, hT])⟩
  have hanti : StrictAnti g := by
    refine (hgc.strictMono_of_inj hgi).resolve_left fun hmono => hne ?_
    exact Z.eq_of_curve_nonpos (min_le_left 0 T)
      ((hmono.monotone (min_le_right 0 T)).trans hT.le) (hg _).symm
  refine ⟨g, hgc, hanti, hg, T, lt_of_not_ge fun hle => hne ?_, hT⟩
  exact Z.eq_of_curve_nonpos hle le_rfl (by rw [← hT, hg])

/-- At most one other ray has the same curve. -/
theorem eq_of_range_eq {d e f : D} (he : d ≠ e) (hf : d ≠ f)
    (h₁ : range (Z.curve d) = range (Z.curve e)) (h₂ : range (Z.curve d) = range (Z.curve f)) :
    e = f := by
  obtain ⟨g, -, hga, hg, T, -, hT⟩ := Z.exists_reverse he h₁
  obtain ⟨k, -, hka, hk, T', -, hT'⟩ := Z.exists_reverse hf h₂
  exact Z.eq_of_curve_nonpos (hT ▸ hga.antitone (le_max_left T T'))
    (hT' ▸ hka.antitone (le_max_right T T')) ((hg _).trans (hk _).symm)

/-- The other ray on the curve through a ray. -/
theorem exists_partner (d : D) :
    ∃ e, d ≠ e ∧ range (Z.curve d) = range (Z.curve e) := by
  set O := ⋃ v, Z.chart v '' ball 0 1
  have hO : IsOpen O := isOpen_iUnion fun v => isOpen_image_sphere isOpen_ball
    ((Z.continuousOn_chart v).mono (ball_subset_ball one_le_two))
    ((Z.injOn_chart v).mono (ball_subset_ball one_le_two))
  have hC : IsCompact (Z.zeros \ O) := by
    have h : Z.zeros \ O = (Z.zeros ∪ range Z.centre) \ O := by
      refine (sdiff_subset_sdiff_left subset_union_left).antisymm ?_
      rintro x ⟨hx | ⟨v, rfl⟩, hxO⟩
      · exact ⟨hx, hxO⟩
      · exact absurd (show Z.centre v ∈ O from
          mem_iUnion.2 ⟨v, (0 : ℂ), mem_ball_self one_pos, (Z.centre_eq v).symm⟩) hxO
    rw [h]
    exact (Z.isClosed_union.sdiff hO).isCompact
  -- late times are in the open discs
  have htend : Tendsto (Z.curve d) atTop (cocompact E₄) :=
    ((Z.isUnitCurve_curve d).tendsto_cocompact Z.isSubmanifold_curves Z.isClosed_curves
      (Z.injective_curve d)).mono_left (cocompact_eq_atBot_atTop (α := ℝ) ▸ le_sup_right)
  obtain ⟨t, ht, ht0⟩ := ((htend.eventually ((hC.image_of_continuousOn
    (Z.continuousOn_lift.mono sdiff_subset)).compl_mem_cocompact)).and
      (eventually_gt_atTop 0)).exists
  obtain ⟨x, hx, hxt⟩ := (Z.isUnitCurve_curve d).mapsTo (mem_univ t)
  obtain ⟨v, w, hw, rfl⟩ : ∃ v, x ∈ Z.chart v '' ball (0 : ℂ) 1 := mem_iUnion.1 (show x ∈ O by
    by_contra hxO
    exact ht (mem_image_of_mem _ (show x ∈ Z.zeros \ O from ⟨hx, hxO⟩) |> fun h => hxt ▸ h))
  obtain ⟨e, r, rfl, hr, rfl⟩ := (Z.mem_zeros_iff v w (ball_subset_ball one_le_two hw)).1 hx
  have hr1 : r < 1 := by
    simpa [Z.norm_point, abs_of_pos hr.1] using hw
  have he : Z.curve d t = Z.curve e (Z.time e r) := by
    rw [(Z.curve_spec e).2.2.2.2.1 r hr, ← hxt]; rfl
  refine ⟨e, fun hde => ?_, Z.range_curve_eq he⟩
  subst hde
  have h1 := (Z.curve_spec d).2.2.2.1 hr ⟨one_pos, one_lt_two⟩ hr1
  rw [(Z.curve_spec d).2.2.1, ← Z.injective_curve d he] at h1
  linarith

/-- A moving point of a curve, seen in space. -/
def track (d : D) (t : ℝ) : E₃ := PuncturedLevel.flatten (Z.curve d t)

theorem exists_track_eq (d : D) (t : ℝ) :
    ∃ x ∈ Z.zeros, Z.track d t = x.1 ∧ Z.curve d t 3 * Z.depth x.1 = 1 :=
  (Z.mem_curves_iff _).1 ((Z.isUnitCurve_curve d).mapsTo (mem_univ t))

theorem track_mem_sphere (d : D) (t : ℝ) : Z.track d t ∈ sphere (0 : E₃) 1 := by
  obtain ⟨x, -, hx, -⟩ := Z.exists_track_eq d t
  exact hx ▸ x.2

theorem contDiff_track (d : D) : ContDiff ℝ ∞ (Z.track d) :=
  PuncturedLevel.flatten.contDiff.comp (contDiffOn_univ.1 (Z.isUnitCurve_curve d).contDiffOn)

theorem hasDerivAt_track (d : D) (t : ℝ) : HasDerivAt (Z.track d) (deriv (Z.track d) t) t :=
  ((Z.contDiff_track d).differentiable (by simp) t).hasDerivAt

/-- The velocity is tangent to the sphere and to the level, and is not zero. -/
theorem track_velocity (d : D) (t : ℝ) : ⟪Z.track d t, deriv (Z.track d) t⟫ = 0 ∧
    fderiv ℝ Z.level (Z.track d t) (deriv (Z.track d) t) = 0 ∧ deriv (Z.track d) t ≠ 0 := by
  obtain ⟨x, hx, hxt, hmul⟩ := Z.exists_track_eq d t
  have hd := Z.hasDerivAt_track d t
  refine ⟨?_, ?_, fun h0 => ?_⟩
  · have h1 := hd.inner ℝ hd
    have h2 : HasDerivAt (fun s => ⟪Z.track d s, Z.track d s⟫) 0 t :=
      (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq <| Eventually.of_forall fun s => by
        show ⟪Z.track d s, Z.track d s⟫ = 1
        rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 (Z.track_mem_sphere d s),
          one_pow]
    have := h1.unique h2
    linarith [real_inner_comm (Z.track d t) (deriv (Z.track d) t)]
  · have hG := ((Z.contDiffOn.differentiableOn (by simp)).differentiableAt
      (Z.isOpen_dom.mem_nhds (hxt ▸ hx.1))).hasFDerivAt.comp_hasDerivAt t hd
    refine hG.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <|
      Eventually.of_forall fun s => ?_)
    obtain ⟨y, hy, hys, -⟩ := Z.exists_track_eq d s
    simp [hys, hy.2]
  · -- the height is a function of the point, so it would stand still too
    have hc : HasDerivAt (Z.curve d) (deriv (Z.curve d) t) t :=
      ((Z.isUnitCurve_curve d).differentiableAt isOpen_univ (mem_univ t)).hasDerivAt
    have hf : PuncturedLevel.flatten (deriv (Z.curve d) t) = 0 :=
      ((PuncturedLevel.flatten.hasFDerivAt.comp_hasDerivAt t hc).unique hd).trans h0
    have h3 := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) 3).hasFDerivAt.comp_hasDerivAt t hc).mul
      (((Z.contDiff_depth.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t hd)
    have h4 := h3.unique <| (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq <|
      Eventually.of_forall fun s => by
        obtain ⟨y, -, hys, hmul⟩ := Z.exists_track_eq d s
        simpa [hys] using hmul
    have hne : Z.depth (Z.track d t) ≠ 0 := by rw [hxt]; exact (Z.depth_pos hx).ne'
    simp [h0, hne] at h4
    have he := congrFun (congrArg WithLp.ofLp hf)
    have k0 := he 0
    have k1 := he 1
    have k2 := he 2
    simp [PuncturedLevel.flatten_apply] at k0 k1 k2
    have : deriv (Z.curve d) t = 0 := by
      ext i
      fin_cases i <;> simp [k0, k1, k2, h4]
    simpa [this] using (Z.isUnitCurve_curve d).norm_deriv t (mem_univ t)

/-- The derivative of the function towards the left of a moving point. -/
def leftSlope (d : D) (t : ℝ) : ℝ :=
  fderiv ℝ Z.level (Z.track d t) (normalVector (Z.track d t) (deriv (Z.track d) t))

theorem continuous_leftSlope (d : D) : Continuous (Z.leftSlope d) := by
  have hn : Continuous fun q : E₃ × E₃ => normalVector q.1 q.2 := by
    simp only [normalVector, cross_apply]
    fun_prop
  have hx := (Z.contDiff_track d).continuous
  refine ((Z.contDiffOn.continuousOn_fderiv_of_isOpen Z.isOpen_dom (by simp)).comp_continuous hx
    fun t => ?_).clm_apply
      (hn.comp (hx.prodMk ((Z.contDiff_track d).continuous_deriv (by simp))))
  obtain ⟨x, hx, hxt, -⟩ := Z.exists_track_eq d t
  exact hxt ▸ hx.1

theorem leftSlope_ne_zero (d : D) (t : ℝ) : Z.leftSlope d t ≠ 0 := by
  obtain ⟨x, hx, hxt, -⟩ := Z.exists_track_eq d t
  obtain ⟨hperp, htan, hne⟩ := Z.track_velocity d t
  intro h0
  rw [leftSlope] at h0
  rw [hxt] at hperp htan h0
  set a := deriv (Z.track d) t
  have hx0 : x.1 ≠ 0 := ne_zero_of_mem_unit_sphere x
  have hna : ∀ c : ℝ, a ≠ c • x.1 := fun c hc => hne <| by
    have : c = 0 := by simpa [hc, inner_smul_right, real_inner_self_eq_norm_sq] using hperp
    rw [hc, this, zero_smul]
  have hi : LinearIndependent ℝ ![x.1, a, normalVector x.1 a] := by
    refine Fintype.linearIndependent_iff.2 fun k hk => ?_
    rw [Fin.sum_univ_three] at hk
    obtain ⟨h0, h1, h2⟩ := frame_independent hx0 hna hk
    intro i; fin_cases i <;> assumption
  refine Z.regular x hx.1 hx.2 (ContinuousLinearMap.coe_injective
    (LinearMap.ext_on (hi.span_eq_top_of_card_eq_finrank (by simp)) ?_))
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · simpa using Z.fderiv_level_self hx.1
  · simpa using htan
  · simpa using h0

/-- The derivative of the function across a ray at radius one, anticlockwise in the chart. -/
def raySlope (d : D) : ℝ :=
  fderiv ℝ Z.level (Z.chart (Z.base d) (Z.point d)).1
    (fderiv ℝ (fun w => (Z.chart (Z.base d) w).1) (Z.point d) (Complex.I * Z.point d))

/-- Where a curve leaves a disc along a ray its left is the anticlockwise side. -/
theorem leftSlope_crossing {d f : D} {T : ℝ} {k : ℝ → ℝ} (hk : ContinuousAt k 1) (hk1 : k 1 = T)
    (heq : ∀ r ∈ Ioo (0 : ℝ) 2, Z.curve f (k r) = Z.ray d r) :
    ((∀ᶠ r in 𝓝[>] 1, T < k r) → 0 < Z.leftSlope f T * Z.raySlope d) ∧
      ((∀ᶠ r in 𝓝[>] 1, k r < T) → Z.leftSlope f T * Z.raySlope d < 0) := by
  set p := Z.point d
  set x := Z.chart (Z.base d) p
  set C := fderiv ℝ (fun w => (Z.chart (Z.base d) w).1) p
  set a := C p
  set b := C (Complex.I * p)
  have hp2 : p ∈ ball (0 : ℂ) 2 := by simp [p, Z.norm_point]
  have hd : DifferentiableAt ℝ (fun w => (Z.chart (Z.base d) w).1) p :=
    ((Z.contDiffOn_chart _).differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hp2)
  have hxT : Z.track f T = x.1 := by
    rw [track, ← hk1, heq 1 ⟨one_pos, one_lt_two⟩]
    simp [ray, rayPoint, x, p]
  have hxZ : x ∈ Z.zeros := by
    simpa [rayPoint, x, p] using Z.rayPoint_mem d ⟨one_pos, one_lt_two⟩
  have hxa : ⟪x.1, a⟫ = 0 := inner_fderiv_sphere hd p
  have hxb : ⟪x.1, b⟫ = 0 := inner_fderiv_sphere hd _
  have hdet : 0 < Link.frameDet x.1 a b := by
    have h1 : ∀ w : ℂ, C w = w.re • C 1 + w.im • C Complex.I := fun w => by
      conv_lhs => rw [← Complex.re_add_im w]
      rw [map_add, show (w.re : ℂ) = w.re • (1 : ℂ) by simp [Complex.real_smul],
        show (w.im : ℂ) * Complex.I = w.im • Complex.I by simp [Complex.real_smul], map_smul,
        map_smul]
    have h2 : Link.frameDet x.1 a b =
        (p.re ^ 2 + p.im ^ 2) * chartDet (Z.chart (Z.base d)) p := by
      show Link.frameDet x.1 (C p) (C (Complex.I * p)) = _
      rw [h1 p, h1 (Complex.I * p)]
      simp [Link.frameDet, chartDet, Matrix.det_fin_three, C, x]
      ring
    rw [h2, show p.re ^ 2 + p.im ^ 2 = 1 by
      rw [← one_pow 2, ← Z.norm_point d, Complex.sq_norm, Complex.normSq_apply]; ring, one_mul]
    exact Z.chartDet_pos _ _ hp2
  have ha : fderiv ℝ Z.level x.1 a = 0 := by
    have hγ : HasDerivAt (fun r : ℝ => (Z.rayPoint d r).1) a 1 := by
      have h := HasFDerivAt.comp_hasDerivAt_of_eq (f := fun r : ℝ => (r : ℂ) * p) 1 hd.hasFDerivAt
        (by simpa using ((hasDerivAt_id (1 : ℝ)).ofReal_comp).mul_const p) (by simp)
      exact h
    have hG := HasFDerivAt.comp_hasDerivAt_of_eq 1
      ((Z.contDiffOn.differentiableOn (by simp)).differentiableAt
        (Z.isOpen_dom.mem_nhds hxZ.1)).hasFDerivAt hγ (by simp [rayPoint, x, p])
    refine hG.unique ((hasDerivAt_const 1 (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds one_pos one_lt_two] with r hr
    exact (Z.rayPoint_mem d hr).2
  obtain ⟨g, hg0, hxg, hg⟩ := Z.exists_tangent_ne hxZ
  have hx0 : x.1 ≠ 0 := ne_zero_of_mem_unit_sphere x
  -- the tangent plane is spanned by the derivatives along and across the ray
  have hspan : ∀ w, ⟪x.1, w⟫ = 0 → ∃ α β : ℝ, w = α • a + β • b := fun w hw => by
    have hi : LinearIndependent ℝ ![x.1, a, b] := by
      refine Fintype.linearIndependent_iff.2 fun k hk i => ?_
      have h0 : Matrix.vecMul k (Matrix.of ![x.1.ofLp, a.ofLp, b.ofLp]) = 0 := funext fun j => by
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using
          congrArg (fun u : E₃ => u j) hk
      exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hdet.ne' h0) i
    obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
      ((hi.span_eq_top_of_card_eq_finrank (by simp)).symm ▸ Submodule.mem_top :
        w ∈ Submodule.span ℝ (range ![x.1, a, b]))
    rw [Fin.sum_univ_three] at hk
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hk
    have h0 : k 0 = 0 := by
      have := congrArg (fun u => ⟪x.1, u⟫) hk
      simpa [inner_add_right, inner_smul_right, hw, hxa, hxb, real_inner_self_eq_norm_sq] using this
    exact ⟨k 1, k 2, by rw [← hk, h0, zero_smul, zero_add]⟩
  -- the velocity is along the ray
  obtain ⟨hperp, htan, hne⟩ := Z.track_velocity f T
  rw [hxT] at hperp htan
  have hb : fderiv ℝ Z.level x.1 b ≠ 0 := fun h0 => hg0 <| by
    obtain ⟨α, β, hαβ⟩ := hspan g hxg
    have : ⟪g, g⟫ = 0 := by rw [← hg g, hαβ, map_add, map_smul, map_smul, ha, h0]; simp
    simpa using this
  obtain ⟨c, β, hcβ⟩ := hspan _ hperp
  obtain rfl : β = 0 := by
    rw [hcβ, map_add, map_smul, map_smul, ha] at htan
    simpa [hb] using htan
  rw [zero_smul, add_zero] at hcβ
  have hc : c ≠ 0 := fun h => hne (by rw [hcβ, h, zero_smul])
  have hna : ∀ s : ℝ, a ≠ s • x.1 := fun s hs => hdet.ne' (by
    rw [hs]; simp [Link.frameDet, Matrix.det_fin_three]; ring)
  obtain ⟨α, ν, hν⟩ := hspan (normalVector x.1 a) (by
    simp [normalVector, cross_apply, PiLp.inner_apply, Fin.sum_univ_three]; ring)
  have hνpos : 0 < ν := by
    have h := Link.frameDet_normalVector_pos hx0 hna
    rw [hν, Link.frameDet_add_smul, show Link.frameDet x.1 a a = 0 by
      simp [Link.frameDet, Matrix.det_fin_three]; ring, mul_zero, zero_add] at h
    exact (pos_iff_pos_of_mul_pos h).2 hdet
  have hval : Z.leftSlope f T * Z.raySlope d = c * ν * fderiv ℝ Z.level x.1 b ^ 2 := by
    have hn : normalVector x.1 (c • a) = c • normalVector x.1 a := by
      ext i; fin_cases i <;> simp [normalVector, cross_apply]
    rw [leftSlope, hxT, hcβ, hn, hν, map_smul, map_add, map_smul, map_smul, ha, raySlope]
    simp [x, b, C, p, sq]
    ring
  have hpos : 0 < ν * fderiv ℝ Z.level x.1 b ^ 2 := mul_pos hνpos (sq_pos_of_ne_zero hb)
  -- compare the projections on the direction of the ray
  have hu : HasDerivAt (fun r : ℝ => ⟪a, (Z.rayPoint d r).1⟫) (⟪a, a⟫) 1 := by
    have h := HasFDerivAt.comp_hasDerivAt_of_eq (f := fun r : ℝ => (r : ℂ) * p) 1 hd.hasFDerivAt
      (by simpa using ((hasDerivAt_id (1 : ℝ)).ofReal_comp).mul_const p) (by simp)
    exact ((hasDerivAt_const 1 a).inner ℝ h).congr_deriv (by simp [a, C])
  have hw : HasDerivAt (fun t => ⟪a, Z.track f t⟫) (c * ⟪a, a⟫) T :=
    ((hasDerivAt_const T a).inner ℝ (Z.hasDerivAt_track f T)).congr_deriv (by
      simp [hcβ, inner_smul_right])
  have ha0 : 0 < ⟪a, a⟫ := real_inner_self_pos.2 fun h => hna 0 (by simp [h])
  have hur : ∀ᶠ r in 𝓝[>] (1 : ℝ), ⟪a, Z.track f T⟫ < ⟪a, Z.track f (k r)⟫ := by
    have hs := ((hasDerivAt_iff_tendsto_slope.1 hu).mono_left
      (nhdsWithin_mono _ fun r (hr : 1 < r) => hr.ne')).eventually_const_lt ha0
    filter_upwards [hs, self_mem_nhdsWithin, Ioo_mem_nhdsGT one_lt_two] with r hr hr1 hr2
    have hr1' : 1 < r := hr1
    rw [slope_def_field, lt_div_iff₀ (sub_pos.2 hr1'), zero_mul, sub_pos] at hr
    have e1 : Z.track f (k r) = (Z.rayPoint d r).1 := by
      rw [track, heq r ⟨zero_lt_one.trans hr1', hr2.2⟩, ray, PuncturedLevel.flatten_lift]
    rw [hxT, e1]
    simpa [rayPoint, x, p] using hr
  have hside : ∀ (c' : ℝ), 0 < c' * (c * ⟪a, a⟫) →
      ∀ᶠ t in 𝓝[≠] T, 0 < c' * ((⟪a, Z.track f t⟫ - ⟪a, Z.track f T⟫) / (t - T)) := fun c' hc' => by
    have hs := ((hasDerivAt_iff_tendsto_slope.1 hw).const_mul c').eventually_const_lt hc'
    filter_upwards [hs] with t ht
    rwa [slope_def_field] at ht
  have hktend : Tendsto k (𝓝[>] 1) (𝓝 T) := (hk1 ▸ hk.tendsto).mono_left nhdsWithin_le_nhds
  have hkne : ∀ {P : ℝ → Prop}, (∀ t, P t → t ≠ T) → (∀ᶠ r in 𝓝[>] 1, P (k r)) →
      Tendsto k (𝓝[>] 1) (𝓝[≠] T) := fun hP h =>
    tendsto_nhdsWithin_iff.2 ⟨hktend, h.mono fun r hr => hP _ hr⟩
  constructor <;> intro hdir
  · rw [hval, mul_assoc]
    refine mul_pos (lt_of_le_of_ne ?_ hc.symm) hpos
    by_contra! hneg
    have h := (hkne (fun t (ht : T < t) => ht.ne') hdir).eventually
      (hside (-1) (by nlinarith))
    obtain ⟨r, ⟨h1, h2⟩, h3⟩ := ((h.and hur).and hdir).exists
    have := mul_pos h1 (sub_pos.2 h3)
    rw [mul_assoc, div_mul_cancel₀ _ (sub_pos.2 h3).ne'] at this
    linarith
  · rw [hval, mul_assoc]
    refine mul_neg_of_neg_of_pos (lt_of_le_of_ne ?_ hc) hpos
    by_contra! hgt
    have h := (hkne (fun t (ht : t < T) => ht.ne) hdir).eventually
      (hside 1 (by nlinarith))
    obtain ⟨r, ⟨h1, h2⟩, h3⟩ := ((h.and hur).and hdir).exists
    rw [one_mul] at h1
    have := mul_neg_of_pos_of_neg h1 (sub_neg.2 h3)
    rw [div_mul_cancel₀ _ (sub_neg.2 h3).ne] at this
    linarith

theorem raySlope_ne_zero (d : D) : Z.raySlope d ≠ 0 := by
  intro h0
  have h := (Z.leftSlope_crossing (f := d) ((Z.curve_spec d).2.2.2.2.2.2.continuousAt
    (Ioo_mem_nhds one_pos one_lt_two)) (Z.curve_spec d).2.2.1 (Z.curve_spec d).2.2.2.2.1).1 ?_
  · simp [h0] at h
  · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT one_lt_two] with r hr1 hr2
    rw [← (Z.curve_spec d).2.2.1]
    exact (Z.curve_spec d).2.2.2.1 ⟨one_pos, one_lt_two⟩ ⟨zero_lt_one.trans hr1, hr2.2⟩ hr1

/-- The two ends of one curve see the function with opposite signs. -/
theorem raySlope_pos_iff {d e : D} (hne : d ≠ e) (h : range (Z.curve d) = range (Z.curve e)) :
    0 < Z.raySlope e ↔ Z.raySlope d < 0 := by
  obtain ⟨g, hgc, hga, hg, T, hT, hgT⟩ := Z.exists_reverse hne h
  have hstart : 0 < Z.leftSlope d 0 * Z.raySlope d := by
    refine (Z.leftSlope_crossing ((Z.curve_spec d).2.2.2.2.2.2.continuousAt
      (Ioo_mem_nhds one_pos one_lt_two)) (Z.curve_spec d).2.2.1 (Z.curve_spec d).2.2.2.2.1).1 ?_
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT one_lt_two] with r hr1 hr2
    rw [← (Z.curve_spec d).2.2.1]
    exact (Z.curve_spec d).2.2.2.1 ⟨one_pos, one_lt_two⟩ ⟨zero_lt_one.trans hr1, hr2.2⟩ hr1
  have hend : Z.leftSlope d T * Z.raySlope e < 0 := by
    have hmem : ∀ r ∈ Ioo (0 : ℝ) 2, Z.ray e r ∈ range (Z.curve d) := fun r hr => by
      rw [h, ← (Z.curve_spec e).2.2.2.2.1 r hr]; exact mem_range_self _
    have hkey : ∀ r ∈ Ioo (0 : ℝ) 2,
        g (invFun (Z.curve d) (Z.ray e r)) = Z.time e r := fun r hr =>
      Z.injective_curve e (by
        rw [hg, invFun_eq (hmem r hr), (Z.curve_spec e).2.2.2.2.1 r hr])
    refine (Z.leftSlope_crossing (k := fun r => invFun (Z.curve d) (Z.ray e r))
      ((Z.continuousOn_time (Z.isUnitCurve_curve d) (Z.injective_curve d) (Z.continuousOn_ray e)
        hmem).continuousAt (Ioo_mem_nhds one_pos one_lt_two)) ?_
      fun r hr => invFun_eq (hmem r hr)).2 ?_
    · refine hga.injective ?_
      rw [hkey 1 ⟨one_pos, one_lt_two⟩, hgT, (Z.curve_spec e).2.2.1]
    · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT one_lt_two] with r hr1 hr2
      refine hga.lt_iff_gt.1 ?_
      rw [hgT, hkey r ⟨zero_lt_one.trans hr1, hr2.2⟩, ← (Z.curve_spec e).2.2.1]
      exact (Z.curve_spec e).2.2.2.1 ⟨one_pos, one_lt_two⟩ ⟨zero_lt_one.trans hr1, hr2.2⟩ hr1
  rcases le_or_gt (Z.leftSlope d 0) 0 with h0 | h0
  · have hT0 : Z.leftSlope d T < 0 := by
      by_contra! hge
      obtain ⟨s, -, hs⟩ := intermediate_value_Icc hT.le (Z.continuous_leftSlope d).continuousOn
        ⟨h0, hge⟩
      exact Z.leftSlope_ne_zero d s hs
    have hd : Z.raySlope d < 0 := by nlinarith
    exact iff_of_true (by nlinarith) hd
  · have hT0 : 0 < Z.leftSlope d T := by
      by_contra! hle
      obtain ⟨s, -, hs⟩ := intermediate_value_Icc' hT.le (Z.continuous_leftSlope d).continuousOn
        ⟨hle, h0.le⟩
      exact Z.leftSlope_ne_zero d s hs
    exact iff_of_false (by nlinarith) (by nlinarith)

/-- The zero set off the curves through the rays is compact: it runs in circles. -/
theorem isCompact_circles [Finite D] :
    IsCompact (Z.zeros \ ⋃ d, (fun x : Sphere2 => Z.lift x.1) ⁻¹' range (Z.curve d)) := by
  set O := ⋃ v, Z.chart v '' ball (0 : ℂ) 1
  have hO : IsOpen O := isOpen_iUnion fun v => isOpen_image_sphere isOpen_ball
    ((Z.continuousOn_chart v).mono (ball_subset_ball one_le_two))
    ((Z.injOn_chart v).mono (ball_subset_ball one_le_two))
  have hinO : ∀ x ∈ Z.zeros, x ∈ O → ∃ d, Z.lift x.1 ∈ range (Z.curve d) := fun x hx hxO => by
    obtain ⟨v, w, hw, rfl⟩ := mem_iUnion.1 hxO
    obtain ⟨d, r, rfl, hr, rfl⟩ := (Z.mem_zeros_iff v w (ball_subset_ball one_le_two hw)).1 hx
    exact ⟨d, Z.time d r, (Z.curve_spec d).2.2.2.2.1 r hr⟩
  choose U hUo hU hUs using fun (d : D) (s : ℝ) =>
    (Z.isUnitCurve_curve d).exists_isOpen_inter_subset Z.isSubmanifold_curves s one_pos
  set W := ⋃ d, ⋃ s, U d s
  have hW : IsOpen W := isOpen_iUnion fun d => isOpen_iUnion fun s => hUo d s
  have hC : IsCompact (Z.zeros \ O) := by
    have h : Z.zeros \ O = (Z.zeros ∪ range Z.centre) \ O := by
      refine (sdiff_subset_sdiff_left subset_union_left).antisymm ?_
      rintro x ⟨hx | ⟨v, rfl⟩, hxO⟩
      · exact ⟨hx, hxO⟩
      · exact absurd (show Z.centre v ∈ O from
          mem_iUnion.2 ⟨v, (0 : ℂ), mem_ball_self one_pos, (Z.centre_eq v).symm⟩) hxO
    rw [h]
    exact (Z.isClosed_union.sdiff hO).isCompact
  have heq : Z.zeros \ ⋃ d, (fun x : Sphere2 => Z.lift x.1) ⁻¹' range (Z.curve d) =
      (Z.zeros \ O) ∩ (fun x : Sphere2 => Z.lift x.1) ⁻¹' Wᶜ := by
    ext x
    constructor
    · rintro ⟨hx, hxu⟩
      refine ⟨⟨hx, fun hxO => hxu (mem_iUnion.2 (hinO x hx hxO))⟩, fun hW => hxu ?_⟩
      obtain ⟨d, hd⟩ := mem_iUnion.1 hW
      obtain ⟨s, hs⟩ := mem_iUnion.1 hd
      exact mem_iUnion.2 ⟨d, image_subset_range _ _ (hUs d s ⟨mem_image_of_mem _ hx, hs⟩)⟩
    · rintro ⟨⟨hx, -⟩, hW⟩
      refine ⟨hx, fun hxu => hW ?_⟩
      obtain ⟨d, s, hs⟩ := mem_iUnion.1 hxu
      exact mem_iUnion.2 ⟨d, mem_iUnion.2 ⟨s, hs ▸ hU d s⟩⟩
  rw [heq]
  exact hC.of_isClosed_subset ((Z.continuousOn_lift.mono sdiff_subset).preimage_isClosed_of_isClosed
    hC.isClosed hW.isClosed_compl) inter_subset_left

/-- **The arcs.** The rays are paired by smooth arcs of the zero set outside the open unit discs,
and the signs across the rays are opposite at the two ends of an arc. -/
theorem exists_arcs [Finite D] : ∃ (flip : Equiv.Perm D) (arc : D → ℝ → Sphere2),
    (∀ d, flip (flip d) = d) ∧ (∀ d, flip d ≠ d) ∧
    (∀ d, ContinuousOn (arc d) (Icc 0 1)) ∧
    (∀ d, ContDiff ℝ ∞ fun t => (arc d t).1) ∧
    (∀ d t, deriv (fun s => (arc d s).1) t ≠ 0) ∧
    (∀ d, InjOn (arc d) (Icc 0 1)) ∧
    (∀ d, arc d 0 = Z.chart (Z.base d) (Z.point d)) ∧
    (∀ d t, arc (flip d) t = arc d (1 - t)) ∧
    (∀ d e s t, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → arc d s = arc e t →
      e = d ∨ e = flip d) ∧
    (∀ d t, arc d t ∈ Z.zeros) ∧
    (∀ d, ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, arc d t ∉ Z.chart v '' ball 0 1) ∧
    (∀ v, ∀ w ∈ ball (0 : ℂ) 2, Z.chart v w ∈ ⋃ d, arc d '' Icc 0 1 ↔
      ∃ d r, Z.base d = v ∧ r ∈ Ico (1 : ℝ) 2 ∧ w = (r : ℂ) * Z.point d) ∧
    IsClosed (Z.zeros \ ((⋃ v, Z.chart v '' closedBall 0 1) ∪ ⋃ d, arc d '' Icc 0 1)) ∧
    (∀ d, Z.raySlope d ≠ 0) ∧ ∀ d, 0 < Z.raySlope (flip d) ↔ Z.raySlope d < 0 := by
  classical
  choose partner hne hrange using Z.exists_partner
  have huniq : ∀ {d e}, d ≠ e → range (Z.curve d) = range (Z.curve e) → e = partner d :=
    fun he h => Z.eq_of_range_eq he (hne _) h (hrange _)
  have hpp : ∀ d, partner (partner d) = d := fun d =>
    (huniq (hne d).symm (hrange d).symm).symm
  let rk : D → Fin (Nat.card D) := Finite.equivFin D
  have hrk : ∀ {d e}, rk d = rk e → d = e := fun h => (Finite.equivFin D).injective h
  -- the time to the other end
  have hT : ∀ d, ∃ T, 0 < T ∧ Z.curve d T = Z.ray (partner d) 1 ∧
      ∀ t, T ≤ t → ∃ r ∈ Ioc (0 : ℝ) 1, Z.curve d t = Z.ray (partner d) r := fun d => by
    obtain ⟨g, -, hga, hg, T, hT, hgT⟩ := Z.exists_reverse (hne d) (hrange d)
    refine ⟨T, hT, by rw [← hg, hgT, Z.curve_zero], fun t ht => ?_⟩
    rw [← hg]
    exact Z.exists_curve_eq_ray _ (hgT ▸ hga.antitone ht)
  choose T hTpos hTray hTtail using hT
  let base : D → ℝ → Sphere2 := fun d t => ⟨Z.track d (T d * t), Z.track_mem_sphere d _⟩
  let arc : D → ℝ → Sphere2 := fun d t =>
    if rk d < rk (partner d) then base d t else base (partner d) (1 - t)
  have hcases : ∀ d, (∀ t, arc d t = base d t) ∧ (∀ t, arc (partner d) t = base d (1 - t)) ∨
      (∀ t, arc d t = base (partner d) (1 - t)) ∧
        (∀ t, arc (partner d) t = base (partner d) t) := fun d => by
    by_cases h : rk d < rk (partner d)
    · exact .inl ⟨fun t => by simp [arc, h], fun t => by simp [arc, hpp, h.not_gt]⟩
    · have h' : rk (partner d) < rk d :=
        (not_lt.1 h).lt_of_ne fun e => hne d (hrk e).symm
      exact .inr ⟨fun t => by simp [arc, h], fun t => by simp [arc, hpp, h']⟩
  -- every arc is an affine run along one curve
  have hform : ∀ d, ∃ f s c, (f = d ∨ f = partner d) ∧ s ≠ 0 ∧
      (∀ t, (arc d t).1 = Z.track f (s * t + c)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, s * t + c ∈ Icc 0 (T f) := fun d => by
    rcases hcases d with ⟨h, -⟩ | ⟨h, -⟩
    · refine ⟨d, T d, 0, .inl rfl, (hTpos d).ne', fun t => by simp [h, base], fun t ht => ?_⟩
      exact ⟨by nlinarith [ht.1, hTpos d], by nlinarith [ht.2, hTpos d]⟩
    · refine ⟨partner d, -T (partner d), T (partner d), .inr rfl,
        neg_ne_zero.2 (hTpos _).ne', fun t => ?_, fun t ht => ?_⟩
      · rw [h]; simp only [base]; ring_nf
      · exact ⟨by nlinarith [ht.2, hTpos (partner d)], by nlinarith [ht.1, hTpos (partner d)]⟩
  have hsm : ∀ d, ContDiff ℝ ∞ fun t => (arc d t).1 := fun d => by
    obtain ⟨f, s, c, -, -, h, -⟩ := hform d
    simp only [h]
    exact (Z.contDiff_track f).comp (by fun_prop)
  have hmemZ : ∀ d t, arc d t ∈ Z.zeros := fun d t => by
    obtain ⟨f, s, c, -, -, h, -⟩ := hform d
    obtain ⟨x, hx, hxt, -⟩ := Z.exists_track_eq f (s * t + c)
    rwa [show arc d t = x from Subtype.ext ((h t).trans hxt)]
  -- a point of an arc in the lift
  have hlift : ∀ {d f : D} {s c t : ℝ}, (arc d t).1 = Z.track f (s * t + c) →
      Z.curve f (s * t + c) = Z.lift (arc d t).1 := fun {d f s c t} h => by
    obtain ⟨x, hx, hxt⟩ := (Z.isUnitCurve_curve f).mapsTo (mem_univ (s * t + c))
    have : (arc d t).1 = x.1 := by
      rw [h, track, ← hxt, PuncturedLevel.flatten_lift]
    rw [this, ← hxt]
  have hzero : ∀ d, arc d 0 = Z.chart (Z.base d) (Z.point d) := fun d => by
    refine Subtype.ext ?_
    rcases hcases d with ⟨h, -⟩ | ⟨h, -⟩
    · simp [h, base, track, Z.curve_zero, ray, rayPoint]
    · simp [h, base, track, hTray, hpp, ray, rayPoint]
  have hout : ∀ d, ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, arc d t ∉ Z.chart v '' ball 0 1 := fun d t ht v => by
    rintro ⟨w, hw, hwe⟩
    obtain ⟨e, r, rfl, hr, rfl⟩ :=
      (Z.mem_zeros_iff v w (ball_subset_ball one_le_two hw)).1 (hwe.symm ▸ hmemZ d t)
    have hr1 : r < 1 := by
      simpa [Z.norm_point, abs_of_pos hr.1] using hw
    obtain ⟨f, s, c, -, -, h, hI⟩ := hform d
    have heq : Z.curve f (s * t + c) = Z.curve e (Z.time e r) := by
      rw [hlift (h t), (Z.curve_spec e).2.2.2.2.1 r hr, ← hwe]; rfl
    have hneg : Z.time e r < 0 := (Z.curve_spec e).2.2.1 ▸
      (Z.curve_spec e).2.2.2.1 hr ⟨one_pos, one_lt_two⟩ hr1
    by_cases hfe : f = e
    · subst hfe
      linarith [Z.injective_curve f heq, (hI t ht).1]
    · obtain ⟨g, -, hga, hg, T', -, hgT⟩ := Z.exists_reverse hfe (Z.range_curve_eq heq)
      have h1 : g (s * t + c) = Z.time e r := Z.injective_curve e ((hg _).trans heq)
      have hTT : T' = T f := Z.injective_curve f (by
        rw [hTray, ← hg, hgT, Z.curve_zero, huniq hfe (Z.range_curve_eq heq)])
      have := hga.antitone (hI t ht).2
      rw [← hTT, hgT, h1] at this
      linarith
  have heq' : ∀ d e s t, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → arc d s = arc e t →
      e = d ∨ e = partner d := fun d e s t _ _ he => by
    obtain ⟨f, a, c, hf, -, h, -⟩ := hform d
    obtain ⟨f', a', c', hf', -, h', -⟩ := hform e
    have hr : range (Z.curve f) = range (Z.curve f') :=
      Z.range_curve_eq ((hlift (h s)).trans (by rw [he, hlift (h' t)]))
    have hd : range (Z.curve d) = range (Z.curve f) := by
      rcases hf with rfl | rfl
      exacts [rfl, hrange d]
    have he : range (Z.curve e) = range (Z.curve f') := by
      rcases hf' with rfl | rfl
      exacts [rfl, hrange e]
    by_cases hed : e = d
    · exact .inl hed
    · exact .inr (huniq (Ne.symm hed) (hd.trans (hr.trans he.symm)))
  have hball : closedBall (0 : ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball one_lt_two
  have hcircles : Z.zeros \ ((⋃ v, Z.chart v '' closedBall 0 1) ∪ ⋃ d, arc d '' Icc 0 1) =
      Z.zeros \ ⋃ d, (fun x : Sphere2 => Z.lift x.1) ⁻¹' range (Z.curve d) := by
    ext x
    refine and_congr_right fun hx => not_congr ⟨?_, fun hxu => ?_⟩
    · rintro (h | h)
      · obtain ⟨v, w, hw, rfl⟩ := mem_iUnion.1 h
        obtain ⟨d, r, rfl, hr, rfl⟩ := (Z.mem_zeros_iff v w (hball hw)).1 hx
        exact mem_iUnion.2 ⟨d, Z.time d r, (Z.curve_spec d).2.2.2.2.1 r hr⟩
      · obtain ⟨d, t, -, rfl⟩ := mem_iUnion.1 h
        obtain ⟨f, s, c, -, -, h, -⟩ := hform d
        exact mem_iUnion.2 ⟨f, _, hlift (h t)⟩
    · obtain ⟨d, hlt, u, hu⟩ :
          ∃ d, (∀ t, arc d t = base d t) ∧ Z.lift x.1 ∈ range (Z.curve d) := by
        obtain ⟨d, hd⟩ := mem_iUnion.1 hxu
        rcases hcases d with ⟨h, -⟩ | ⟨-, h⟩
        · exact ⟨d, h, hd⟩
        · exact ⟨partner d, h, (hrange d).subset hd⟩
      -- inside the discs before and after the arc
      have hdisc : ∀ (e : D) {r : ℝ}, r ∈ Ioc (0 : ℝ) 1 → Z.lift x.1 = Z.ray e r →
          x ∈ ⋃ v, Z.chart v '' closedBall 0 1 := fun e r hr he => by
        refine mem_iUnion.2 ⟨Z.base e, (r : ℂ) * Z.point e, ?_, Subtype.ext ?_⟩
        · simpa [Z.norm_point, abs_of_pos hr.1] using hr.2
        · simpa [ray, rayPoint] using congrArg PuncturedLevel.flatten he.symm
      rcases le_or_gt u 0 with h0 | h0
      · obtain ⟨r, hr, he⟩ := Z.exists_curve_eq_ray d h0
        exact .inl (hdisc d hr (hu.symm.trans he))
      rcases le_or_gt (T d) u with h1 | h1
      · obtain ⟨r, hr, he⟩ := hTtail d u h1
        exact .inl (hdisc _ hr (hu.symm.trans he))
      refine .inr ?_
      have hb : base d (u / T d) = x := Subtype.ext (by
        simp only [base]
        rw [mul_div_cancel₀ _ (hTpos d).ne', track, hu, PuncturedLevel.flatten_lift])
      have hI : u / T d ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg h0.le (hTpos d).le, (div_le_one (hTpos d)).2 h1.le⟩
      exact mem_iUnion.2 ⟨d, _, hI, (hlt _).trans hb⟩
  refine ⟨⟨partner, partner, hpp, hpp⟩, arc, hpp, fun d => (hne d).symm,
    fun d => (IsInducing.subtypeVal.continuous_iff.2 (hsm d).continuous).continuousOn, hsm,
    fun d t => ?_, fun d x _ y _ hxy => ?_, hzero, fun d t => ?_, heq', hmemZ, hout,
    fun v w hw => ⟨fun hmem => ?_, ?_⟩, hcircles ▸ (Z.isCompact_circles).isClosed,
    Z.raySlope_ne_zero,
    fun d => Z.raySlope_pos_iff (hne d) (hrange d)⟩
  · obtain ⟨f, s, c, -, hs, h, -⟩ := hform d
    have hd : HasDerivAt (fun u => (arc d u).1) (s • deriv (Z.track f) (s * t + c)) t := by
      simp only [h]
      exact (Z.hasDerivAt_track f _).scomp t
        (by simpa using ((hasDerivAt_id t).const_mul s).add_const c)
    rw [hd.deriv]
    exact smul_ne_zero hs (Z.track_velocity f _).2.2
  · obtain ⟨f, s, c, -, hs, h, -⟩ := hform d
    have := Z.injective_curve f ((hlift (h x)).trans (by rw [hxy, hlift (h y)]))
    exact mul_left_cancel₀ hs (by linarith)
  · rcases hcases d with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact (h' t).trans (h _).symm
    · rw [h]
      exact (h' t).trans (by rw [sub_sub_cancel])
  · obtain ⟨d, t, ht, hdt⟩ := mem_iUnion.1 hmem
    obtain ⟨e, r, rfl, hr, rfl⟩ := (Z.mem_zeros_iff v w hw).1 (hdt ▸ hmemZ d t)
    refine ⟨e, r, rfl, ⟨le_of_not_gt fun hlt => hout d t ht (Z.base e)
      ⟨(r : ℂ) * Z.point e, ?_, hdt.symm⟩, hr.2⟩, rfl⟩
    simp [Z.norm_point, abs_of_pos hr.1, hlt]
  · rintro ⟨e, r, rfl, hr, rfl⟩
    have hr02 : r ∈ Ioo (0 : ℝ) 2 := ⟨zero_lt_one.trans_le hr.1, hr.2⟩
    have h0 : 0 ≤ Z.time e r := (Z.curve_spec e).2.2.1 ▸
      (Z.curve_spec e).2.2.2.1.monotoneOn ⟨one_pos, one_lt_two⟩ hr02 hr.1
    have hTle : Z.time e r ≤ T e := le_of_not_gt fun hlt => by
      obtain ⟨r', hr', h'⟩ := hTtail e _ hlt.le
      rw [(Z.curve_spec e).2.2.2.2.1 r hr02] at h'
      exact hne e (Z.eq_of_ray_eq hr02 ⟨hr'.1, hr'.2.trans_lt one_lt_two⟩ h').1
    refine mem_iUnion.2 ⟨e, ?_⟩
    have hval : ∀ u, T e * u = Z.time e r → base e u = Z.chart (Z.base e) ((r : ℂ) * Z.point e) :=
      fun u hu => Subtype.ext (by
        show Z.track e (T e * u) = _
        rw [hu, track, (Z.curve_spec e).2.2.2.2.1 r hr02, ray, PuncturedLevel.flatten_lift]
        rfl)
    set u := Z.time e r / T e
    have hu : T e * u = Z.time e r := mul_div_cancel₀ _ (hTpos e).ne'
    have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg h0 (hTpos e).le, (div_le_one (hTpos e)).2 hTle⟩
    rcases hcases e with ⟨h, -⟩ | ⟨h, h'⟩
    · exact ⟨u, hu01, (h u).trans (hval u hu)⟩
    · -- the arc runs along the curve of the partner
      obtain ⟨g, -, hga, hg, T', -, hgT⟩ :=
        Z.exists_reverse (hne (partner e)) (hrange (partner e))
      rw [hpp] at hg
      obtain ⟨s, hs⟩ := (hrange e).subset (mem_range_self (Z.time e r))
      refine ⟨1 - s / T (partner e), ?_, (h _).trans (Subtype.ext ?_)⟩
      · have hs1 : g s = Z.time e r := Z.injective_curve e ((hg s).trans hs)
        have hTT : T' = T (partner e) := Z.injective_curve (partner e) (by
          rw [hTray, hpp, ← hg, hgT, Z.curve_zero])
        have hsT : s ≤ T (partner e) := hga.le_iff_ge.1 (by rw [← hTT, hgT, hs1]; exact h0)
        have hs0 : 0 ≤ s := le_of_not_gt fun hlt => by
          obtain ⟨r', hr', h''⟩ := Z.exists_curve_eq_ray (partner e) hlt.le
          rw [hs, (Z.curve_spec e).2.2.2.2.1 r hr02] at h''
          exact hne e (Z.eq_of_ray_eq hr02 ⟨hr'.1, hr'.2.trans_lt one_lt_two⟩ h'').1
        have := (div_le_one (hTpos (partner e))).2 hsT
        have := div_nonneg hs0 (hTpos (partner e)).le
        exact ⟨by linarith, by linarith⟩
      · show Z.track (partner e) _ = _
        rw [sub_sub_cancel, mul_div_cancel₀ _ (hTpos _).ne', track, hs,
          (Z.curve_spec e).2.2.2.2.1 r hr02, ray, PuncturedLevel.flatten_lift]
        rfl

end RayLevel

end Canon.PropertyR

end

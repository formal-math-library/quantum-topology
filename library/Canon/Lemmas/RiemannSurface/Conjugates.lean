/-
Harmonic conjugates on Riemann surfaces, and countable bases.
-/
import Canon.Lemmas.FloerAnalysis.NICE.SurfaceHarmonic

/-!
# Harmonic functions and countable bases

A connected Riemann surface with a non-constant harmonic function has a countable basis.  The
harmonic function is the real part of a holomorphic one on the covering whose points are the germs
of its conjugates, and the theorem of Poincaré and Volterra applies to this function.

## Main definitions

* `RiemannSurface.IsConjugateAt`: harmonic conjugates.
* `RiemannSurface.Conjugates`: the covering.

## Main results

* `RiemannSurface.secondCountableTopology_of_harmonicInCharts`: the countable basis.
-/

open Set Filter Topology Metric Complex InnerProductSpace TopologicalSpace FloerAnalysis

namespace RiemannSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {u g g' : S → ℝ} {x : S}

/-- The function `g` is a **harmonic conjugate** of `u` near `x`: the function `u + i g` is
holomorphic there. -/
def IsConjugateAt (u g : S → ℝ) (x : S) : Prop :=
  AnalyticAt ℂ (fun z => (⟨u ((chartAt ℂ x).symm z), g ((chartAt ℂ x).symm z)⟩ : ℂ))
    (chartAt ℂ x x)

theorem IsConjugateAt.add_const (h : IsConjugateAt u g x) (t : ℝ) :
    IsConjugateAt u (fun y => g y + t) x := by
  refine (AnalyticAt.add h (analyticAt_const (v := (⟨0, t⟩ : ℂ)))).congr
    (Eventually.of_forall fun z => ?_)
  simp [Complex.ext_iff]

theorem IsConjugateAt.continuousAt (h : IsConjugateAt u g x) :
    ContinuousAt (fun y => (⟨u y, g y⟩ : ℂ)) x := by
  refine (AnalyticAt.continuousAt h).comp_of_eq
    ((chartAt ℂ x).continuousAt (mem_chart_source ℂ x)) rfl |>.congr ?_
  filter_upwards [(chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy
  simp [(chartAt ℂ x).left_inv hy]

/-- A holomorphic function with constant real part is constant near a point. -/
theorem eventually_eq_of_re_eq {F : ℂ → ℂ} {z : ℂ} (hF : AnalyticAt ℂ F z) {c : ℝ}
    (h : ∀ᶠ w in 𝓝 z, (F w).re = c) : ∀ᶠ w in 𝓝 z, F w = F z :=
  hF.eventually_constant_or_nhds_le_map_nhds.resolve_right fun hle =>
    infinite_of_mem_nhds _ (mem_of_superset (isOpenMap_re.image_mem_nhds
      (hle (show F ⁻¹' (re ⁻¹' {c}) ∈ 𝓝 z from h))) (image_preimage_subset _ _))
        (finite_singleton c)

/-- Two conjugates differ by a constant near a point. -/
theorem IsConjugateAt.eventually_sub_eq (h : IsConjugateAt u g x) (h' : IsConjugateAt u g' x) :
    ∀ᶠ y in 𝓝 x, g y - g' y = g x - g' x := by
  have h1 := eventually_eq_of_re_eq (AnalyticAt.fun_sub h h') (c := 0)
    (Eventually.of_forall fun z => by simp)
  filter_upwards [((chartAt ℂ x).continuousAt (mem_chart_source ℂ x)).eventually h1,
    (chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy hyx
  simpa [(chartAt ℂ x).left_inv hyx] using congrArg im hy

/-- A harmonic function on a connected surface that is constant near a point is constant. -/
theorem eq_of_eventually_eq [PreconnectedSpace S] (hu : HarmonicInCharts u univ)
    (h : ∀ᶠ y in 𝓝 x, u y = u x) (y : S) : u y = u x := by
  have hE : IsClopen {x' | ∀ᶠ y in 𝓝 x', u y = u x} := by
    refine ⟨isClosed_of_closure_subset fun x' hx' => ?_, isOpen_setOfPred_eventually_nhds⟩
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (hu x' trivial).eventually
    obtain ⟨F, hF, hFe⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
      (show HarmonicOnNhd _ (ball (chartAt ℂ x' x') ε) from fun y hy => hsub hy)
    have h1 : ∀ᶠ y in 𝓝 x', y ∈ (chartAt ℂ x').source ∧ chartAt ℂ x' y ∈ ball (chartAt ℂ x' x') ε :=
      Filter.inter_mem (chart_source_mem_nhds ℂ x')
        ((chartAt ℂ x').continuousAt (mem_chart_source ℂ x') (ball_mem_nhds _ hε))
    obtain ⟨y, ⟨hyx, hy⟩, hyE⟩ := mem_closure_iff_nhds.1 hx' _ h1
    have h2 : ∀ᶠ w in 𝓝 (chartAt ℂ x' y), (F w).re = u x := by
      filter_upwards [isOpen_ball.mem_nhds hy, (chartAt ℂ x').tendsto_symm hyx hyE] with w hw hw'
      exact (hFe hw).trans hw'
    have h3 := hF.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball _ ε).isPreconnected hy (eventually_eq_of_re_eq (hF _ hy) h2)
    filter_upwards [h1] with z hz
    have h4 := hFe hz.2
    simp only [(chartAt ℂ x').left_inv hz.1, h3 hz.2] at h4
    rw [← h4, h2.self_of_nhds]
  exact (hE.eq_univ ⟨x, h⟩ ▸ mem_univ y : y ∈ {x' | ∀ᶠ y in 𝓝 x', u y = u x}).self_of_nhds

theorem exists_isConjugateAt (h : HarmonicInCharts u {x}) (t : ℝ) :
    ∃ g, IsConjugateAt u g x ∧ g x = t := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (h x rfl).eventually
  obtain ⟨F, hF, hFe⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
    (show HarmonicOnNhd _ (ball (chartAt ℂ x x) ε) from fun y hy => hsub hy)
  refine ⟨fun y => (F (chartAt ℂ x y)).im - (F (chartAt ℂ x x)).im + t, ?_, by simp⟩
  refine ((hF _ (mem_ball_self hε)).fun_add
    (analyticAt_const (v := (⟨0, t - (F (chartAt ℂ x x)).im⟩ : ℂ)))).congr ?_
  filter_upwards [ball_mem_nhds _ hε, chart_target_mem_nhds ℂ x] with z hz hzt
  refine Complex.ext ?_ ?_
  · simpa using hFe hz
  · simp only [add_im, (chartAt ℂ x).right_inv hzt]
    ring

/-- The points of the surface together with the values of conjugates of `u` there. -/
@[ext]
structure Conjugates (u : S → ℝ) where
  /-- The point. -/
  point : S
  /-- The value. -/
  value : ℝ

theorem exists_isConjugateAt_eq (hu : HarmonicInCharts u univ) (p : Conjugates u) :
    ∃ g, IsConjugateAt u g p.point ∧ p = ⟨p.point, g p.point⟩ := by
  obtain ⟨g, hg, h⟩ := exists_isConjugateAt (hu.mono (subset_univ {p.point})) p.value
  exact ⟨g, hg, Conjugates.ext rfl h.symm⟩

variable [RiemannSurface S]

theorem IsConjugateAt.eventually (h : IsConjugateAt u g x) : ∀ᶠ y in 𝓝 x, IsConjugateAt u g y := by
  filter_upwards [((chartAt ℂ x).continuousAt (mem_chart_source ℂ x)).eventually
    (AnalyticAt.eventually_analyticAt h),
    (chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy hyx
  have hyy := (chartAt ℂ y).left_inv (mem_chart_source ℂ y)
  have hT := analyticAt_chartAt_comp_symm y x (mem_chart_target ℂ y) (by rwa [hyy])
  refine (AnalyticAt.fun_comp_of_eq hy hT (by rw [hyy])).congr ?_
  filter_upwards [(chartAt ℂ y).tendsto_symm (mem_chart_source ℂ y)
    ((chartAt ℂ x).open_source.mem_nhds hyx)] with w hw
  rw [(chartAt ℂ x).left_inv hw]

/-! ### The covering -/

/-- The graphs of the conjugates are open. -/
instance : TopologicalSpace (Conjugates u) where
  IsOpen U := ∀ g x, IsConjugateAt u g x → ⟨x, g x⟩ ∈ U → ∀ᶠ y in 𝓝 x, ⟨y, g y⟩ ∈ U
  isOpen_univ _ _ _ _ := Eventually.of_forall fun _ => mem_univ _
  isOpen_inter _ _ h h' g x hg hx := (h g x hg hx.1).and (h' g x hg hx.2)
  isOpen_sUnion _ h g x hg := fun ⟨U, hU, hx⟩ => (h U hU g x hg hx).mono fun _ hy => ⟨U, hU, hy⟩

/-- Near a point the covering is the graph of a conjugate. -/
theorem IsConjugateAt.nhds_eq (h : IsConjugateAt u g x) :
    𝓝 (⟨x, g x⟩ : Conjugates u) = map (fun y => ⟨y, g y⟩) (𝓝 x) := by
  refine le_antisymm (fun V hV => ?_) fun V hV => ?_
  · obtain ⟨W, hW, hWo, hxW⟩ := _root_.eventually_nhds_iff.1 (h.eventually.and hV)
    have hG : IsOpen ((fun y => (⟨y, g y⟩ : Conjugates u)) '' W) := by
      rintro g' x' h' ⟨y, hy, e⟩
      obtain ⟨rfl, e⟩ := (Conjugates.mk.injEq ..).mp e
      filter_upwards [hWo.mem_nhds hy, h'.eventually_sub_eq (hW y hy).1] with z hz hz'
      exact ⟨z, hz, Conjugates.ext rfl (by simp only; linarith)⟩
    exact mem_of_superset (hG.mem_nhds (mem_image_of_mem _ hxW))
      (image_subset_iff.2 fun y hy => (hW y hy).2)
  · obtain ⟨U, hUV, hU, hx⟩ := _root_.mem_nhds_iff.1 hV
    exact mem_of_superset (hU g x h hx) fun y hy => hUV hy

/-- The graph of a conjugate over a set on which it is one. -/
theorem continuousOn_graph {V : Set S} (hV : ∀ y ∈ V, IsConjugateAt u g y) :
    ContinuousOn (fun y => (⟨y, g y⟩ : Conjugates u)) V := fun y hy =>
  ContinuousAt.continuousWithinAt (by rw [ContinuousAt, (hV y hy).nhds_eq]; exact tendsto_map)

theorem locallyConnectedSpace_conjugates (hu : HarmonicInCharts u univ) :
    LocallyConnectedSpace (Conjugates u) := by
  have := ChartedSpace.locallyConnectedSpace ℂ S
  refine locallyConnectedSpace_iff_connected_subsets.2 fun p U hU => ?_
  obtain ⟨g, hg, hp⟩ := exists_isConjugateAt_eq hu p
  rw [hp, hg.nhds_eq] at hU ⊢
  obtain ⟨V, hV, hVc, hVU⟩ := locallyConnectedSpace_iff_connected_subsets.1 this p.point _
    (hg.eventually.and hU)
  exact ⟨_, image_mem_map hV, hVc.image _ (continuousOn_graph fun y hy => (hVU hy).1),
    image_subset_iff.2 fun y hy => (hVU hy).2⟩

/-- The holomorphic function with real part `u`. -/
def Conjugates.toComplex (p : Conjugates u) : ℂ := ⟨u p.point, p.value⟩

theorem continuous_toComplex (hu : HarmonicInCharts u univ) :
    Continuous (Conjugates.toComplex (u := u)) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨g, hg, hp⟩ := exists_isConjugateAt_eq hu p
  rw [hp, ContinuousAt, hg.nhds_eq, tendsto_map'_iff]
  exact hg.continuousAt

/-- **The theorem of Poincaré and Volterra**, the local part: a point of the covering has a
neighbourhood which is a component of the preimage of a set in the basis `B`. -/
theorem exists_connectedComponentIn_subset (hu : HarmonicInCharts u univ)
    (p : Conjugates u) (hp : ¬∀ᶠ y in 𝓝 p.point, u y = u p.point) {B : Set (Set ℂ)}
    (hB : IsTopologicalBasis B) : ∃ N ∈ B, p.toComplex ∈ N ∧
      IsSeparable (connectedComponentIn (Conjugates.toComplex ⁻¹' N) p) ∧
      connectedComponentIn (Conjugates.toComplex ⁻¹' N) p ⊆
        Conjugates.point ⁻¹' (chartAt ℂ p.point).source := by
  obtain ⟨g, hg, e⟩ := exists_isConjugateAt_eq hu p
  set φ := chartAt ℂ p.point
  set z₀ := φ p.point with hz₀
  have hφz : φ.symm z₀ = p.point := φ.left_inv (mem_chart_source ℂ p.point)
  let F : ℂ → ℂ := fun z => ⟨u (φ.symm z), g (φ.symm z)⟩
  have hF : ∀ᶠ z in 𝓝[≠] z₀, F z ≠ F z₀ := by
    refine (AnalyticAt.eventually_eq_or_eventually_ne hg
      analyticAt_const).resolve_left fun h => hp ?_
    filter_upwards [(φ.continuousAt (mem_chart_source ℂ p.point)).eventually h,
      φ.open_source.mem_nhds (mem_chart_source ℂ p.point)] with y hy hyx
    have h1 : u (φ.symm (φ y)) = u (φ.symm z₀) := congrArg re hy
    rwa [φ.left_inv hyx, hφz] at h1
  have h1 : ∀ᶠ z in 𝓝 z₀, z ∈ φ.target ∧ IsConjugateAt u g (φ.symm z) ∧
      (z ≠ z₀ → F z ≠ F z₀) := by
    filter_upwards [chart_target_mem_nhds ℂ p.point,
      φ.tendsto_symm (mem_chart_source ℂ p.point) hg.eventually,
      eventually_nhdsWithin_iff.1 hF] with z h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 h1
  have hrt : closedBall z₀ r ⊆ φ.target := fun z hz => (hsub hz).1
  obtain ⟨hDo, -, hEc, -⟩ := chartDisk hr hrt
  have hcont : ContinuousOn (fun z => (⟨φ.symm z, g (φ.symm z)⟩ : Conjugates u))
      (closedBall z₀ r) := (continuousOn_graph (V := φ.symm '' closedBall z₀ r)
      (forall_mem_image.2 fun z hz => (hsub hz).2.1)).comp (φ.continuousOn_symm.mono hrt)
        (mapsTo_image _ _)
  let G : Set ℂ → Set (Conjugates u) := fun V => (fun z => ⟨φ.symm z, g (φ.symm z)⟩) '' V
  -- the graph over the open disk is open, the graph over the closed disk is closed
  have hGo : IsOpen (G (ball z₀ r)) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [(hsub (ball_subset_closedBall hz)).2.1.nhds_eq]
    exact mem_of_superset (image_mem_map (hDo.mem_nhds (mem_image_of_mem _ hz)))
      (image_image _ φ.symm _).subset
  have hGc : IsOpen (G (closedBall z₀ r))ᶜ := by
    intro g' y hg' hy
    by_cases hyE : y ∈ φ.symm '' closedBall z₀ r
    · obtain ⟨z, hz, rfl⟩ := hyE
      filter_upwards [hg'.eventually_sub_eq (hsub hz).2.1] with y' hy'
      rintro ⟨w, hw, e⟩
      obtain ⟨rfl, e⟩ := (Conjugates.mk.injEq ..).mp e
      exact hy ⟨z, hz, Conjugates.ext rfl (by simp only; linarith)⟩
    · filter_upwards [hEc.isClosed.isOpen_compl.mem_nhds hyE] with y' hy'
      rintro ⟨w, hw, e⟩
      exact hy' ⟨w, hw, congrArg Conjugates.point e⟩
  -- a set of the basis that avoids the values on the circle
  have hK : IsCompact (F '' sphere z₀ r) := (isCompact_sphere z₀ r).image_of_continuousOn
    (((continuous_toComplex hu).comp_continuousOn hcont).mono sphere_subset_closedBall)
  have hpF : p.toComplex = F z₀ := by
    rw [e]
    simp [Conjugates.toComplex, F, hφz]
  obtain ⟨N, hN, hpN, hNK⟩ := hB.mem_nhds_iff.1 (hK.isClosed.isOpen_compl.mem_nhds
    (show F z₀ ∉ F '' sphere z₀ r by
      rintro ⟨z, hz, h⟩
      exact (hsub (sphere_subset_closedBall hz)).2.2 (ne_of_mem_sphere hz hr.ne') h))
  have hp' : p ∈ Conjugates.toComplex ⁻¹' N := (congrArg (· ∈ N) hpF).mpr hpN
  refine ⟨N, hN, hp', ?_⟩
  have hCG : connectedComponentIn (Conjugates.toComplex ⁻¹' N) p ⊆ G (ball z₀ r) := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hGo hGc
      (disjoint_compl_right_iff_subset.2 (image_mono ball_subset_closedBall)) (fun q hq => ?_)
      ⟨p, mem_connectedComponentIn hp', z₀, mem_ball_self hr, ?_⟩
    · by_cases hq' : q ∈ G (closedBall z₀ r)
      · obtain ⟨z, hz, rfl⟩ := hq'
        refine Or.inl ⟨z, (mem_closedBall.1 hz).lt_of_ne fun h => ?_, rfl⟩
        exact hNK (connectedComponentIn_subset (Conjugates.toComplex ⁻¹' N) p hq) ⟨z, h, rfl⟩
      · exact Or.inr hq'
    · simp only [hφz]
      exact e.symm
  constructor
  · refine IsSeparable.mono ?_ hCG
    have := isSeparable_range (continuousOn_iff_continuous_domRestrict.1
      (hcont.mono ball_subset_closedBall))
    rwa [range_domRestrict] at this
  · refine hCG.trans ?_
    rintro _ ⟨z, hz, rfl⟩
    exact φ.map_target (hrt (ball_subset_closedBall hz))

/-- **Poincaré and Volterra**: countably many charts cover the points over which a part of the
covering lies that is open and closed. -/
theorem exists_countable_isClopen (hu : HarmonicInCharts u univ)
    (hn : ∀ x, ¬∀ᶠ y in 𝓝 x, u y = u x) (p₀ : Conjugates u) :
    ∃ (U : Set (Conjugates u)) (s : Set S), IsClopen U ∧ p₀ ∈ U ∧ s.Countable ∧
      Conjugates.point '' U ⊆ ⋃ x ∈ s, (chartAt ℂ x).source := by
  have := locallyConnectedSpace_conjugates hu
  let C : Set ℂ → Conjugates u → Set (Conjugates u) := fun N =>
    connectedComponentIn (Conjugates.toComplex ⁻¹' N)
  let small : Set ℂ → Conjugates u → Prop := fun N q => N ∈ countableBasis ℂ ∧
    q.toComplex ∈ N ∧ IsSeparable (C N q) ∧
      ∃ x : S, C N q ⊆ Conjugates.point ⁻¹' (chartAt ℂ x).source
  have hCo : ∀ {N q}, small N q → IsOpen (C N q) ∧ q ∈ C N q := fun h =>
    ⟨((isOpen_of_mem_countableBasis h.1).preimage (continuous_toComplex hu)).connectedComponentIn,
      mem_connectedComponentIn h.2.1⟩
  have hex : ∀ p, ∃ N, small N p := fun p => by
    obtain ⟨N, hN, hp, hs, hc⟩ := exists_connectedComponentIn_subset hu p (hn _)
      (isBasis_countableBasis ℂ)
    exact ⟨N, hN, hp, hs, _, hc⟩
  -- a countable dense set in each small component
  have hd : ∀ N q, ∃ c : Set (Conjugates u), c.Countable ∧ (small N q → C N q ⊆ closure c) :=
    fun N q => by
      by_cases h : small N q
      · obtain ⟨c, hc, hc'⟩ := h.2.2.1
        exact ⟨c, hc, fun _ => hc'⟩
      · exact ⟨∅, countable_empty, fun h' => absurd h' h⟩
  choose c hc hcC using hd
  have hx : ∀ N q, ∃ x : S, small N q → C N q ⊆ Conjugates.point ⁻¹' (chartAt ℂ x).source :=
    fun N q => by
      by_cases h : small N q
      · obtain ⟨x, hx⟩ := h.2.2.2
        exact ⟨x, fun _ => hx⟩
      · exact ⟨p₀.point, fun h' => absurd h' h⟩
  choose X hX using hx
  -- the points that are reached in finitely many steps
  let A : ℕ → Set (Conjugates u) := fun n =>
    Nat.rec {p₀} (fun _ A => ⋃ q ∈ A, ⋃ N ∈ countableBasis ℂ, c N q) n
  have hA : ∀ n, (A n).Countable := fun n => by
    induction n with
    | zero => exact countable_singleton p₀
    | succ n ih =>
      exact ih.biUnion fun q _ => (countable_countableBasis ℂ).biUnion fun N _ => hc N q
  refine ⟨{p | ∃ n, ∃ q ∈ A n, ∃ N, small N q ∧ p ∈ C N q},
    ⋃ n, ⋃ q ∈ A n, (fun N => X N q) '' countableBasis ℂ, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · refine isClosed_of_closure_subset fun p hp => ?_
    obtain ⟨N', hN'⟩ := hex p
    obtain ⟨r, hr, n, q, hq, N, hN, hrC⟩ := _root_.mem_closure_iff.1 hp _ (hCo hN').1 (hCo hN').2
    obtain ⟨q', hq', hqc⟩ := _root_.mem_closure_iff.1 (hcC N q hN hrC) _ (hCo hN').1 hr
    have h1 : C N' p = C N' q' := connectedComponentIn_eq hq'
    refine ⟨n + 1, q', mem_biUnion hq (mem_biUnion hN.1 hqc), N',
      ⟨hN'.1, connectedComponentIn_subset (Conjugates.toComplex ⁻¹' N') p hq', h1 ▸ hN'.2.2⟩,
      h1 ▸ (hCo hN').2⟩
  · refine isOpen_iff_mem_nhds.2 ?_
    rintro p ⟨n, q, hq, N, hN, hp⟩
    exact mem_of_superset ((hCo hN).1.mem_nhds hp) fun p' hp' => ⟨n, q, hq, N, hN, hp'⟩
  · obtain ⟨N, hN⟩ := hex p₀
    exact ⟨0, p₀, rfl, N, hN, (hCo hN).2⟩
  · exact countable_iUnion fun n => (hA n).biUnion fun q _ => (countable_countableBasis ℂ).image _
  · rintro _ ⟨p, ⟨n, q, hq, N, hN, hp⟩, rfl⟩
    exact mem_biUnion (mem_iUnion.2 ⟨n, mem_biUnion hq ⟨N, hN.1, rfl⟩⟩) (hX N q hN hp)

/-- **Countable bases.**  A connected Riemann surface with a non-constant harmonic function has a
countable basis. -/
theorem secondCountableTopology_of_harmonicInCharts [PreconnectedSpace S]
    (hu : HarmonicInCharts u univ) {x₁ x₂ : S} (h : u x₁ ≠ u x₂) : SecondCountableTopology S := by
  have hn : ∀ x, ¬∀ᶠ y in 𝓝 x, u y = u x := fun x hx =>
    h ((eq_of_eventually_eq hu hx x₁).trans (eq_of_eventually_eq hu hx x₂).symm)
  obtain ⟨U, s, hU, hp, hs, hsU⟩ := exists_countable_isClopen hu hn ⟨x₁, 0⟩
  refine ChartedSpace.secondCountable_of_countable_cover ℂ (s := s) ?_ hs
  refine univ_subset_iff.1 (hsU.trans' (univ_subset_iff.2
    (IsClopen.eq_univ ⟨?_, ?_⟩ ⟨_, _, hp, rfl⟩)))
  · have := ChartedSpace.locallyConnectedSpace ℂ S
    refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨g, hg, -⟩ := exists_isConjugateAt (hu.mono (subset_univ {x})) 0
    obtain ⟨V, hV, hVc, hVg⟩ := locallyConnectedSpace_iff_connected_subsets.1 this x _ hg.eventually
    obtain ⟨_, hyV, p, hpU, rfl⟩ := mem_closure_iff_nhds.1 hx V hV
    let g' : S → ℝ := fun y => g y + (p.value - g p.point)
    have h1 := (hVc.image _ (continuousOn_graph (g := g') fun y hy =>
      (hVg hy).add_const _)).subset_isClopen hU ⟨p, ⟨_, hyV, by ext <;> simp [g']⟩, hpU⟩
    exact ⟨_, h1 (mem_image_of_mem _ (mem_of_mem_nhds hV)), rfl⟩
  · refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨g, hg, e⟩ := exists_isConjugateAt_eq hu p
    have h1 := hU.2.mem_nhds hp
    rw [e, hg.nhds_eq] at h1
    exact mem_of_superset h1 fun y hy => ⟨_, hy, rfl⟩

end RiemannSurface

/-
The pieces near the frontier of the complement of an adapted surface.
-/
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.ModelBarrier

/-!
# Pieces near the surface and the annuli

A boundary point at a height that is not extreme is reached from the level zero, and so are the
points near it.  Near an interior point of the surface the side of the surface decides the copy,
and the crossings of a compact part of either copy form a compact set that stays away from the
wrong extreme level.

## Main results

* `Sutured.BalancedDiagram.exists_reaches_level_of_boundary`
* `Sutured.BalancedDiagram.eventually_reaches_level`
* `Sutured.BalancedDiagram.IsAdaptedTo.exists_point_on_piece`
* `Sutured.BalancedDiagram.IsAdaptedTo.eventually_side`
* `Sutured.BalancedDiagram.IsAdaptedTo.isCompact_crossings`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold

noncomputable section

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}
  {S : DecomposingSurface γ}

/-- The zeros are in the interior. -/
theorem mem_interior_of_field_eq_zero (D : BalancedDiagram γ) {p : M} (hp : D.field p = 0) :
    p ∈ (𝓡∂ 3).interior M := by
  obtain ⟨-, -, -, hzero, hlz, huz, -, -, -⟩ := id D.isGradientLike
  rcases (hzero p).1 hp with ⟨i, rfl⟩ | ⟨j, rfl⟩
  exacts [(hlz i).1.1, (huz j).1.1]

/-- An orbit of a height flow that keeps the field between two small heights is a trajectory. -/
theorem curveReaches_flow {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {Θ : ℝ → M → M} {s t : ℝ} {q : M}
    (hΘ : IsHeightFlow v D.height Θ) (hvw : ∀ p, |D.height p| ≤ s → v p = D.field p)
    (hq : |D.height q| ≤ s) (ht : |D.height (Θ t q)| ≤ s) :
    CurveReaches D.field q t (Θ t q) := by
  refine ⟨fun u => Θ u q, fun u hu => ?_, hΘ.map_zero q, rfl⟩
  have hm := hΘ.monotone_height q
  have h0 : D.height (Θ 0 q) = D.height q := by rw [hΘ.map_zero]
  have hb : |D.height (Θ u q)| ≤ s := by
    rcases mem_uIcc.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact abs_le.2 ⟨by linarith [hm h1, (abs_le.1 hq).1], by linarith [hm h2, (abs_le.1 ht).2]⟩
    · exact abs_le.2 ⟨by linarith [hm h1, (abs_le.1 ht).1], by linarith [hm h2, (abs_le.1 hq).2]⟩
  rw [← hvw _ hb]
  exact (hΘ.isMIntegralCurve q u).hasMFDerivWithinAt

/-- A trajectory between small heights is an orbit. -/
theorem flow_eq_of_reaches {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {Θ : ℝ → M → M} {s t : ℝ}
    {q x : M} (hΘ : IsHeightFlow v D.height Θ) (hvw : ∀ p, |D.height p| ≤ s → v p = D.field p)
    (hq : |D.height q| ≤ s) (hx : |D.height x| ≤ s) (h : CurveReaches D.field q t x) :
    Θ t q = x := by
  obtain ⟨c, hc, rfl, rfl⟩ := h
  refine CurveReaches.eq hΘ.contMDiff_field (q := c 0) (t := t)
    ⟨fun u => Θ u (c 0), (hΘ.isMIntegralCurve _).isMIntegralCurveOn _, hΘ.map_zero _, rfl⟩
    ⟨c, fun u hu => ?_, rfl, rfl⟩
  rw [hvw _ ((abs_height_le_max hc hu).trans (max_le hq hx))]
  exact hc u hu

/-- A boundary point at a height that is not extreme is reached from the level zero. -/
theorem exists_reaches_level_of_boundary (D : BalancedDiagram γ) {x : M}
    (hx : x ∈ (𝓡∂ 3).boundary M) (hx1 : |D.height x| < 1) :
    ∃ q t, D.height q = 0 ∧ CurveReaches D.field q t x := by
  have hgl := D.isGradientLike
  obtain ⟨s, hs0, hs1⟩ := exists_between hx1
  obtain ⟨v, Θ, hΘ, hvw, hv0⟩ := hgl.exists_heightFlow D.tori_eq_empty
    ((abs_nonneg _).trans hs0.le) hs1 fun q => hgl.abs_lt_one_of_zero
  have hxi : x ∉ (𝓡∂ 3).interior M := fun h =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).1 h hx
  have hvx : v x ≠ 0 := fun h => hxi <| D.mem_interior_of_field_eq_zero <| by
    rw [← hvw x hs0.le]; exact h
  have hzero : ∀ p, v p = 0 → |D.height p| ≤ s → D.field p = 0 := fun p hp hps =>
    (((hv0 p).1 hp).resolve_left fun h => absurd (hps.trans_lt hs1) h.not_gt)
  have horbit : ∀ {p : M} {l : Filter ℝ} [l.NeBot], Tendsto (fun t => Θ t x) l (𝓝 p) →
      p ∉ (𝓡∂ 3).interior M := fun {p l} _ h hp => by
    obtain ⟨t, ht⟩ := (h.eventually
      (((𝓡∂ 3).isOpen_interior (M := M) (n := ∞) (by simp)).mem_nhds hp)).exists
    exact hxi ((hΘ.mem_interior_iff t x).1 ht)
  suffices ∃ t, D.height (Θ t x) = 0 by
    obtain ⟨t, ht⟩ := this
    refine ⟨Θ t x, -t, ht, ?_⟩
    have := curveReaches_flow (q := Θ t x) (t := -t) hΘ hvw
      (by rw [ht, abs_zero]; exact (abs_nonneg _).trans hs0.le)
      (by rw [hΘ.flow_neg_flow]; exact hs0.le)
    rwa [hΘ.flow_neg_flow] at this
  rcases le_total 0 (D.height x) with h0 | h0
  · rcases hΘ.exists_time_or_tendsto_atBot hvx h0 (hgl.finite_zeros.subset fun p hp =>
      hzero p hp.1 (abs_le.2 ⟨by linarith [hp.2.1, (abs_nonneg _).trans hs0.le],
        hp.2.2.trans ((le_abs_self _).trans hs0.le)⟩)) with h | ⟨p, hp, hpI, hlim⟩
    · exact h
    · exact absurd (D.mem_interior_of_field_eq_zero (hzero p hp
        (abs_le.2 ⟨by linarith [hpI.1, (abs_nonneg _).trans hs0.le],
          hpI.2.trans ((le_abs_self _).trans hs0.le)⟩))) (horbit hlim)
  · rcases hΘ.neg.exists_time_or_tendsto_atBot (c := 0) (neg_ne_zero.2 hvx)
      (neg_nonneg.2 h0) (hgl.finite_zeros.subset fun p hp => hzero p (neg_eq_zero.1 hp.1)
        (abs_le.2 ⟨by linarith [hp.2.2, neg_abs_le (D.height x)],
          by linarith [hp.2.1, (abs_nonneg _).trans hs0.le]⟩)) with ⟨t, ht⟩ | ⟨p, hp, hpI, hlim⟩
    · exact ⟨-t, neg_eq_zero.1 ht⟩
    · exact absurd (D.mem_interior_of_field_eq_zero (hzero p (neg_eq_zero.1 hp)
        (abs_le.2 ⟨by linarith [hpI.2, neg_abs_le (D.height x)],
          by linarith [hpI.1, (abs_nonneg _).trans hs0.le]⟩)))
        (horbit (l := atTop) (by
          simpa [Function.comp_def] using hlim.comp tendsto_neg_atTop_atBot))

/-- **The points near one reached from the level are reached from nearby points of it.** -/
theorem eventually_reaches_level {x q₀ : M} {T : ℝ} (hx : |D.height x| < 1)
    (hq₀ : D.height q₀ = 0) (h : CurveReaches D.field q₀ T x) :
    ∃ (q : M → M) (τ : M → ℝ), Tendsto q (𝓝 x) (𝓝 q₀) ∧ Tendsto τ (𝓝 x) (𝓝 T) ∧
      ∀ᶠ y in 𝓝 x, D.height (q y) = 0 ∧ CurveReaches D.field (q y) (τ y) y := by
  have hgl := D.isGradientLike
  obtain ⟨s, hs0, hs1⟩ := exists_between hx
  obtain ⟨v, Θ, hΘ, hvw, -⟩ := hgl.exists_heightFlow D.tori_eq_empty
    ((abs_nonneg _).trans hs0.le) hs1 fun q => hgl.abs_lt_one_of_zero
  have hq₀s : |D.height q₀| ≤ s := by rw [hq₀, abs_zero]; exact (abs_nonneg _).trans hs0.le
  have hΘx : Θ T q₀ = x := flow_eq_of_reaches hΘ hvw hq₀s hs0.le h
  have hvx : v x ≠ 0 := by
    rw [← hΘx]
    exact hΘ.field_flow_ne_zero
      (by rw [hvw _ hq₀s]; exact field_ne_zero_of_height_eq_zero hq₀) _
  have hex : D.height (Θ (-T) x) = 0 := by rw [← hΘx, hΘ.flow_neg_flow, hq₀]
  have hlev : levelTime D.height Θ 0 x = -T := hΘ.levelTime_eq hvx hex
  refine ⟨fun y => Θ (levelTime D.height Θ 0 y) y, fun y => -levelTime D.height Θ 0 y, ?_, ?_, ?_⟩
  · have h1 := (hΘ.continuousAt_flow_levelTime hvx ⟨_, hex⟩).tendsto
    rwa [show Θ (levelTime D.height Θ 0 x) x = q₀ by rw [hlev, ← hΘx, hΘ.flow_neg_flow]] at h1
  · have h1 := (hΘ.continuousAt_levelTime hvx ⟨_, hex⟩).tendsto.neg
    rwa [hlev, neg_neg] at h1
  · filter_upwards [hΘ.eventually_levelTime_mem hvx ⟨_, hex⟩ one_pos,
      (hgl.2.1.continuous.abs.tendsto x).eventually (eventually_lt_nhds hs0)] with y hy hys
    have h0 : D.height (Θ (levelTime D.height Θ 0 y) y) = 0 := IsHeightFlow.apply_levelTime hy.1
    refine ⟨h0, ?_⟩
    have := curveReaches_flow (q := Θ (levelTime D.height Θ 0 y) y)
      (t := -levelTime D.height Θ 0 y) hΘ hvw
      (by rw [h0, abs_zero]; exact (abs_nonneg _).trans hs0.le)
      (by rw [hΘ.flow_neg_flow]; exact hys.le)
    rwa [hΘ.flow_neg_flow] at this

namespace IsAdaptedTo

variable (ha : D.IsAdaptedTo C S)

include ha

/-- The crossing of a point of the first copy over the region is not on the level minus one, that
of one of the second not on the level one. -/
theorem height_crossing {z : C.Decomposed} (hz : C.proj z ∈ C.region) {T : ℝ} {y : M}
    (hy : y ∈ S.carrier) (h : CurveReaches D.field (D.inclusion (C.proj z)) T y) :
    (z ∈ range C.liftA → -1 < D.height y) ∧ (z ∈ range C.liftB → D.height y < 1) := by
  have hgl := D.isGradientLike
  by_cases hi : C.proj z ∈ interior C.region
  · obtain ⟨⟨T', y'⟩, ⟨hr, hy'S⟩, -⟩ := ha.existsUnique_crossing _ hi
    obtain ⟨-, rfl⟩ := ha.crossing_unique hy'S.1 hy hr h
    have := abs_lt.1 (D.abs_height_lt_one_of_interior hy'S.2)
    exact ⟨fun _ => this.1, fun _ => this.2⟩
  rcases ha.frontier_eq.subset ⟨subset_closure hz, hi⟩ with hA | hB
  · obtain ⟨⟨T', y'⟩, hr, -, hy', hR⟩ := ha.ends_edgeA _ hA
    obtain ⟨-, rfl⟩ := ha.crossing_unique hy' hy hr h
    rw [hgl.2.2.2.2.2.2.1.2.2.1 _ hR]
    refine ⟨fun _ => by norm_num, ?_⟩
    rintro ⟨b, rfl⟩
    rw [C.proj_liftB] at hA
    exact absurd hA b.2
  · obtain ⟨⟨T', y'⟩, hr, -, hy', hR⟩ := ha.begins_edgeB _ hB
    obtain ⟨-, rfl⟩ := ha.crossing_unique hy' hy hr h
    rw [hgl.2.2.2.2.2.2.1.2.1 _ hR]
    refine ⟨?_, fun _ => by norm_num⟩
    rintro ⟨a, rfl⟩
    rw [C.proj_liftA] at hB
    exact absurd hB a.2

/-- **Every point of the decomposed surface has a piece.** -/
theorem exists_point_on_piece (z : C.Decomposed) : ∃ t x, D.IsOnPiece C S z t x := by
  have hgl := D.isGradientLike
  set q := D.inclusion (C.proj z) with hq
  have hqi : q ∈ (𝓡∂ 3).interior M := (D.inclusion_mem_level _).1
  have hq0 : D.height q = 0 := (D.inclusion_mem_level _).2
  have hrefl : CurveReaches D.field q 0 q := by
    obtain ⟨c, hc0, hc⟩ := D.exists_curve_through hqi
    refine ⟨c, fun r hr => ?_, hc0, hc0⟩
    rw [uIcc_self, mem_singleton_iff] at hr
    subst hr
    exact hc.hasMFDerivAt.hasMFDerivWithinAt
  by_cases hreg : C.proj z ∈ C.region
  swap
  · exact ⟨0, q, hrefl, ⟨hqi, fun hS => hreg (ha.mem_region_of_crossing hS hrefl)⟩,
      fun T y hy hT => absurd (ha.mem_region_of_crossing hy hT) hreg⟩
  obtain ⟨T, y, hy, hT⟩ := ha.exists_crossing_of_mem_region hreg
  have huniq : ∀ {t x}, CurveReaches D.field q t x → x ∈ S.carrier → t = T := fun hr hx =>
    (ha.crossing_unique hx hy hr hT).1
  obtain ⟨hA1, hB1⟩ := ha.height_crossing hreg hy hT
  have hq1 : |D.height q| < 1 := D.abs_height_lt_one_of_interior hqi
  -- a time on the side of the copy
  obtain ⟨t, x, hr, hxi, hside⟩ : ∃ t x, CurveReaches D.field q t x ∧ x ∈ (𝓡∂ 3).interior M ∧
      (z ∈ range C.liftA → t < T) ∧ (z ∈ range C.liftB → T < t) := by
    rcases C.exists_lift z with hA | hB
    · have hzA : z ∈ range C.liftA := hA
      have hzB : z ∉ range C.liftB := C.notMem_range_liftB_of_mem_range_liftA hreg hzA
      by_cases hT0 : 0 < T
      · exact ⟨0, q, hrefl, hqi, fun _ => hT0, fun h => absurd h hzB⟩
      have hyi : y ∈ (𝓡∂ 3).interior M := by
        refine (mem_interior_iff_of_reaches hT hq1 (abs_lt.2 ⟨hA1 hzA, ?_⟩)).1 hqi
        rcases (not_lt.1 hT0).eq_or_lt with rfl | hneg
        · rw [← hrefl.eq hgl.1 hT, hq0]; exact one_pos
        · have hne : D.field y ≠ 0 := fun h0 => by
            obtain ⟨c, hc, hc0, hct⟩ := hT
            have := apply_eq_of_field_eq_zero hgl.1 ordConnected_uIcc hc right_mem_uIcc
              left_mem_uIcc (by rw [hct]; exact h0)
            rw [hc0, hct] at this
            exact field_ne_zero_of_height_eq_zero hq0 (by rw [show q = y from this]; exact h0)
          have := height_lt_of_reaches (neg_pos.2 hneg) hne hT.symm
          linarith
      obtain ⟨ε, hε, -, x, hx⟩ := D.exists_step hyi
      obtain ⟨c, hc, hc0, hcε⟩ := hx
      have hev : ∀ᶠ r in 𝓝[uIcc 0 (-ε)] 0, c r ∈ (𝓡∂ 3).interior M :=
        (hc.continuousOn 0 left_mem_uIcc).preimage_mem_nhdsWithin
          (((𝓡∂ 3).isOpen_interior (M := M) (n := ∞) (by simp)).mem_nhds (hc0.symm ▸ hyi))
      obtain ⟨η, hη, hηi⟩ := Metric.mem_nhdsWithin_iff.1 hev
      set r := -min ε (η / 2)
      have hr0 : r < 0 := neg_neg_of_pos (lt_min hε (half_pos hη))
      have hrI : r ∈ uIcc 0 (-ε) := mem_uIcc.2 (Or.inr
        ⟨neg_le_neg (min_le_left _ _), hr0.le⟩)
      have hrc : CurveReaches D.field y r (c r) := by
        have := CurveReaches.of_curve hc ordConnected_uIcc left_mem_uIcc hrI
        rwa [hc0, sub_zero] at this
      refine ⟨T + r, c r, hT.trans hgl.1 hrc, hηi ⟨?_, hrI⟩, fun _ => by linarith,
        fun h => absurd h hzB⟩
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_neg hr0]
      have : min ε (η / 2) ≤ η / 2 := min_le_right _ _
      linarith
    · have hzB : z ∈ range C.liftB := hB
      have hzA : z ∉ range C.liftA := fun h =>
        C.notMem_range_liftB_of_mem_range_liftA hreg h hzB
      by_cases hT0 : T < 0
      · exact ⟨0, q, hrefl, hqi, fun h => absurd h hzA, fun _ => hT0⟩
      have hyi : y ∈ (𝓡∂ 3).interior M := by
        refine (mem_interior_iff_of_reaches hT hq1 (abs_lt.2 ⟨?_, hB1 hzB⟩)).1 hqi
        rcases (not_lt.1 hT0).eq_or_lt with rfl | hpos
        · rw [← hrefl.eq hgl.1 hT, hq0]; norm_num
        · have := height_lt_of_reaches hpos (field_ne_zero_of_height_eq_zero hq0) hT
          linarith
      obtain ⟨ε, hε, ⟨x, hx⟩, -⟩ := D.exists_step hyi
      obtain ⟨c, hc, hc0, hcε⟩ := hx
      have hev : ∀ᶠ r in 𝓝[uIcc 0 ε] 0, c r ∈ (𝓡∂ 3).interior M :=
        (hc.continuousOn 0 left_mem_uIcc).preimage_mem_nhdsWithin
          (((𝓡∂ 3).isOpen_interior (M := M) (n := ∞) (by simp)).mem_nhds (hc0.symm ▸ hyi))
      obtain ⟨η, hη, hηi⟩ := Metric.mem_nhdsWithin_iff.1 hev
      set r := min ε (η / 2)
      have hr0 : 0 < r := lt_min hε (half_pos hη)
      have hrI : r ∈ uIcc 0 ε := mem_uIcc.2 (Or.inl ⟨hr0.le, min_le_left _ _⟩)
      have hrc : CurveReaches D.field y r (c r) := by
        have := CurveReaches.of_curve hc ordConnected_uIcc left_mem_uIcc hrI
        rwa [hc0, sub_zero] at this
      refine ⟨T + r, c r, hT.trans hgl.1 hrc, hηi ⟨?_, hrI⟩, fun h => absurd h hzA,
        fun _ => by linarith⟩
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hr0]
      have : min ε (η / 2) ≤ η / 2 := min_le_right _ _
      linarith
  refine ⟨t, x, hr, ⟨hxi, fun hS => ?_⟩, fun T' y' hy' hT' => ?_⟩
  · have := huniq hr hS
    rcases C.exists_lift z with hA | hB
    · exact (hside.1 hA).ne this
    · exact (hside.2 hB).ne' this
  · rw [huniq hT' hy']
    exact hside

/-- **Near an interior point of the surface the side decides the copy.** -/
theorem eventually_side {O : Set M} {u : M → ℝ} (hO : IsOpen O)
    (hu : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u O)
    (huO : ∀ x ∈ O, (u x = 0 ↔ x ∈ S.carrier) ∧
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) u x (D.field x)))
    {y : M} (hy : y ∈ S.carrier) (hyO : y ∈ O) (hyi : y ∈ (𝓡∂ 3).interior M) {W : Set M}
    (hW : W ∈ 𝓝 y) :
    ∀ᶠ x in 𝓝 y, x ∈ (𝓡∂ 3).interior M \ S.carrier → ∃ z t T, ∃ y' ∈ S.carrier ∩ W,
      D.IsOnPiece C S z t x ∧ C.proj z ∈ C.region ∧
      CurveReaches D.field (D.inclusion (C.proj z)) T y' ∧ x ∈ O ∧ u x ≠ 0 ∧
      (u x < 0 → z ∉ range C.liftB) ∧ (0 < u x → z ∉ range C.liftA) := by
  classical
  have hgl := D.isGradientLike
  obtain ⟨p₀, hp₀, T₀, hT₀⟩ := ha.exists_trajectory y ⟨hy, hyi⟩
  have hq0 : D.height (D.inclusion p₀) = 0 := (D.inclusion_mem_level _).2
  have hT₀' : CurveReaches D.field (D.inclusion p₀) T₀ y := hT₀
  obtain ⟨q, τ, hql, hτl, hreach⟩ :=
    eventually_reaches_level (D.abs_height_lt_one_of_interior hyi) hq0 hT₀'
  obtain ⟨s, hs0, hs1⟩ := exists_between (D.abs_height_lt_one_of_interior hyi)
  obtain ⟨v, Θ, hΘ, hvw, -⟩ := hgl.exists_heightFlow D.tori_eq_empty
    ((abs_nonneg _).trans hs0.le) hs1 fun p => hgl.abs_lt_one_of_zero
  -- the nearby starting points are in the interior of the region
  obtain ⟨A, hA, hAp⟩ :=
    D.isEmbedding.isInducing.isOpen_iff.1 (isOpen_interior : IsOpen (interior C.region))
  have hqA : ∀ᶠ x in 𝓝 y, x ∈ (𝓡∂ 3).interior M → D.height (q x) = 0 →
      CurveReaches D.field (q x) (τ x) x → |D.height x| < 1 →
        ∃ p ∈ interior C.region, D.inclusion p = q x := by
    filter_upwards [hql.eventually (hA.mem_nhds (hAp.symm.subset hp₀))]
      with x hxA hxi hx0 hxr hx1
    obtain ⟨p, hp⟩ := D.range_inclusion.superset
      ⟨(mem_interior_iff_of_reaches hxr (by simp [hx0]) hx1).2 hxi, hx0⟩
    exact ⟨p, hAp.subset (show D.inclusion p ∈ A from hp.symm ▸ hxA), hp⟩
  have hgood : ∀ᶠ x in 𝓝 y, ∃ p ∈ interior C.region, D.inclusion p = q x := by
    filter_upwards [hqA, hreach, ((𝓡∂ 3).isOpen_interior (M := M) (n := ∞) (by simp)).eventually_mem
      hyi] with x h1 h2 h3
    exact h1 h3 h2.1 h2.2 (D.abs_height_lt_one_of_interior h3)
  have hcr : ∀ x, ∃ (T : ℝ) (y' : M), (∃ p ∈ interior C.region, D.inclusion p = q x) →
      y' ∈ S.carrier ∧ CurveReaches D.field (q x) T y' := fun x => by
    by_cases hp : ∃ p ∈ interior C.region, D.inclusion p = q x
    · obtain ⟨p, hp, he⟩ := hp
      obtain ⟨T, y', hy', hr⟩ := ha.exists_crossing_of_mem_region (interior_subset hp)
      exact ⟨T, y', fun _ => ⟨hy', he ▸ hr⟩⟩
    · exact ⟨0, x, fun h => absurd h hp⟩
  choose Ts ys hcr using hcr
  obtain ⟨hTl, hyl⟩ := ha.tendsto_crossing (qs := q) (ts := Ts) (ys := ys)
    (hgood.mono fun x hx => ⟨subset_closure (by
      obtain ⟨p, hp, he⟩ := hx
      exact ⟨p, interior_subset hp, he⟩), hcr x hx⟩) hql hy hT₀'
  -- between the crossing and the point the coordinate increases
  have hq₀s : |D.height (D.inclusion p₀)| ≤ s := by
    rw [hq0, abs_zero]; exact (abs_nonneg _).trans hs0.le
  have hΘy : Θ T₀ (D.inclusion p₀) = y := flow_eq_of_reaches hΘ hvw hq₀s hs0.le hT₀'
  have hbox : ∀ᶠ a in 𝓝 T₀ ×ˢ 𝓝 (D.inclusion p₀), Θ a.1 a.2 ∈ O ∧ |D.height (Θ a.1 a.2)| < s := by
    rw [← nhds_prod_eq]
    have hc : Tendsto (fun a : ℝ × M => Θ a.1 a.2) (𝓝 (T₀, D.inclusion p₀)) (𝓝 y) :=
      hΘy ▸ hΘ.continuous_flow.tendsto (T₀, D.inclusion p₀)
    exact hc.eventually ((hO.eventually_mem hyO).and
      ((hgl.2.1.continuous.abs.tendsto y).eventually (eventually_lt_nhds hs0)))
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 hbox
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 hP
  filter_upwards [hgood, hreach, hO.eventually_mem hyO, hql.eventually hQ,
    hτl.eventually (Metric.ball_mem_nhds T₀ hε), hTl.eventually (Metric.ball_mem_nhds T₀ hε),
    hyl.eventually hW, hyl.eventually (hO.mem_nhds hyO),
    ((hgl.2.1.continuous.abs.tendsto y).comp hyl).eventually (eventually_lt_nhds hs0),
    (hgl.2.1.continuous.abs.tendsto y).eventually (eventually_lt_nhds hs0)]
    with x hpx hrx hxO hxQ hxτ hxT hxW hyxO hyxs hxs hxU
  obtain ⟨p, hp, he⟩ := id hpx
  obtain ⟨hyS, hyT⟩ := hcr x hpx
  obtain ⟨hq0x, hrxx⟩ := hrx
  obtain ⟨z, hz, hpiece⟩ := ha.exists_piece (p := p) (he.symm ▸ hrxx) hxU
  subst hz
  have hu0 : u x ≠ 0 := fun h => hxU.2 ((huO x hxO).1.1 h)
  have hqs : |D.height (q x)| ≤ s := by rw [hq0x, abs_zero]; exact (abs_nonneg _).trans hs0.le
  have hΘx : Θ (τ x) (q x) = x := flow_eq_of_reaches hΘ hvw hqs hxs.le hrxx
  have hΘyx : Θ (Ts x) (q x) = ys x := flow_eq_of_reaches hΘ hvw hqs hyxs.le hyT
  have hseg : ∀ r ∈ uIcc (Ts x) (τ x), Θ r (q x) ∈ O ∧ |D.height (Θ r (q x))| < s := fun r hr =>
    hPQ (hεP (show dist r T₀ < ε from (convex_ball T₀ ε).ordConnected.uIcc_subset hxT hxτ hr)) hxQ
  have hmono : StrictMonoOn (fun r => u (Θ r (q x))) (uIcc (Ts x) (τ x)) := by
    have hd : ∀ r ∈ uIcc (Ts x) (τ x), HasDerivAt (fun r => u (Θ r (q x)))
        (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) u (Θ r (q x)) (D.field (Θ r (q x)))) r := fun r hr => by
      rw [← hvw _ (hseg r hr).2.le]
      exact Manifold.hasDerivAt_comp_of_hasMFDerivAt
        ((hu.contMDiffAt (hO.mem_nhds (hseg r hr).1)).mdifferentiableAt (by simp))
        (hΘ.isMIntegralCurve (q x) r)
    refine strictMonoOn_of_deriv_pos (convex_uIcc _ _)
      (fun r hr => (hd r hr).continuousAt.continuousWithinAt) fun r hr => ?_
    rw [(hd r (interior_subset hr)).deriv]
    exact (huO _ (hseg r (interior_subset hr)).1).2
  have huy : u (ys x) = 0 := (huO _ hyxO).1.2 hyS
  obtain ⟨hsA, hsB⟩ := hpiece.2.2 (Ts x) (ys x) hyS (he.symm ▸ hyT)
  refine ⟨z, τ x, Ts x, ys x, ⟨hyS, hxW⟩, hpiece, interior_subset hp, he.symm ▸ hyT, hxO, hu0,
    fun hneg hB => ?_, fun hpos hA' => ?_⟩
  · have h1 := hmono left_mem_uIcc right_mem_uIcc (hsB hB)
    simp only [hΘyx, hΘx, huy] at h1
    linarith
  · have h1 := hmono right_mem_uIcc left_mem_uIcc (hsA hA')
    simp only [hΘyx, hΘx, huy] at h1
    linarith

/-- **The crossings of a compact set of the decomposed surface are compact.** -/
theorem isCompact_crossings {Z : Set C.Decomposed} (hZ : IsCompact Z) :
    IsCompact {y | y ∈ S.carrier ∧
      ∃ z ∈ Z, ∃ T, CurveReaches D.field (D.inclusion (C.proj z)) T y} := by
  obtain ⟨B, hB⟩ := ha.exists_crossing_of_mem_closure
  refine IsClosed.isCompact ?_
  rw [isClosed_iff_ultrafilter]
  intro y l hl hly
  have hmem : ∀ᶠ x in (l : Filter M), x ∈ S.carrier ∧
      ∃ z ∈ Z, ∃ T, CurveReaches D.field (D.inclusion (C.proj z)) T x := hly
  have : Nonempty C.Decomposed := inferInstance
  choose! zs hzs Ts hTs using fun x (hx : x ∈ S.carrier ∧
    ∃ z ∈ Z, ∃ T, CurveReaches D.field (D.inclusion (C.proj z)) T x) => hx.2
  have hTB : ∀ᶠ x in (l : Filter M), Ts x ∈ Icc (-B) B := hmem.mono fun x hx => by
    obtain ⟨T, hT, y', hy', hr⟩ :=
      hB _ (subset_closure ⟨_, ha.mem_region_of_crossing hx.1 (hTs x hx), rfl⟩)
    rwa [(ha.crossing_unique hx.1 hy' (hTs x hx) hr).1]
  obtain ⟨z, hz, hzl⟩ := hZ.ultrafilter_le_nhds (l.map zs)
    (le_principal_iff.2 (hmem.mono hzs))
  obtain ⟨T, -, hTl⟩ := isCompact_Icc.ultrafilter_le_nhds (l.map Ts) (le_principal_iff.2 hTB)
  obtain ⟨y', hy', hyl⟩ := exists_curveReaches_of_tendsto D.isGradientLike.1
    (qs := fun x => D.inclusion (C.proj (zs x))) (ys := id) (hmem.mono hTs)
    (((D.contMDiff.continuous.comp C.continuous_proj).tendsto z).comp hzl) hTl
  rw [tendsto_nhds_unique hyl (hl : Tendsto id (l : Filter M) (𝓝 y))] at hy'
  exact ⟨S.isClosed_carrier.mem_of_tendsto (hl : Tendsto id (l : Filter M) (𝓝 y))
    (hmem.mono fun x hx => hx.1), z, hz, T, hy'⟩

end IsAdaptedTo

end Sutured.BalancedDiagram

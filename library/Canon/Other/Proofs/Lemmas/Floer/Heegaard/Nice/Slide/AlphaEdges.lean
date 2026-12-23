import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Frame

/-!
# The alpha edges after a band slide

At each crossing with the circle slid over, the alpha edge that leaves it towards the bridge
meets the parallel once, before any other new crossing. So the alpha edges after the slide are
the old ones with the pieces between that circle and its parallel cut off.

## Main definitions

* `Canon.Floer.Heegaard.CurveSystem.SlideSite.IsBelow`: the darts on the side of the bridge of the
  circle slid over;
* `Canon.Floer.Heegaard.CurveSystem.SlideSite.slideStart`: the dart from which the shortened edge
  of a dart starts.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.SlideSite.edgeStep_true_oldDart_of_isBelow`;
* `Canon.Floer.Heegaard.CurveSystem.SlideSite.edgeStep_true_slideStart`.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Canon.Floer.Heegaard.CurveSystem

open Slide Nice
open Examples (E2)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S}

/-- A connected set in a family which avoids two points of a circle and meets the arc between
them lies in that arc, and its closure in the closed arc. -/
theorem CurveFrame.subset_core_arc (F : H.CurveFrame o) {a : Bool} {i : Fin m} {l r : ℝ}
    {C : Set S} (hC : IsPreconnected C)
    (hCu : C ⊆ H.circleUnion a) (hl : F.core a i l ∉ C) (hr : F.core a i r ∉ C)
    (hne : (C ∩ F.core a i '' Ioo l r).Nonempty) :
    C ⊆ F.core a i '' Ioo l r ∧ closure C ⊆ F.core a i '' Icc l r := by
  have hcont : Continuous (F.core a i) :=
    (F.continuous_band a i).comp (Continuous.prodMk_left 0)
  set K₁ := F.core a i '' Icc l r
  set K₂ := F.core a i '' Icc r (l + 1) ∪ ⋃ j : {j // j ≠ i}, H.circle a j
  have hK₁ : IsClosed K₁ := (isCompact_Icc.image hcont).isClosed
  have hK₂ : IsClosed K₂ := ((isCompact_Icc.image hcont).isClosed).union
    (isClosed_iUnion_of_finite fun j : {j // j ≠ i} => (F.isCompact_circle a j).isClosed)
  have hcov : C ⊆ K₁ ∪ K₂ := fun y hy => by
    obtain ⟨j, s, rfl⟩ := F.exists_core_eq (hCu hy)
    by_cases hj : j = i
    · subst hj
      set s' := s + ((-⌊s - l⌋ : ℤ) : ℝ)
      have he : F.core a j s' = F.core a j s := F.band_add_int a j s 0 _
      have h1 : l ≤ s' ∧ s' < l + 1 := by
        simp only [s', Int.cast_neg]
        constructor <;> linarith [Int.floor_le (s - l), Int.lt_floor_add_one (s - l)]
      rcases le_total s' r with h | h
      · exact Or.inl ⟨s', ⟨h1.1, h⟩, he⟩
      · exact Or.inr (Or.inl ⟨s', ⟨h, h1.2.le⟩, he⟩)
    · exact Or.inr (Or.inr (mem_iUnion.2 ⟨⟨j, hj⟩, F.core_mem_circle a j s⟩))
  have hdisj : C ∩ (K₁ ∩ K₂) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro _ ⟨hyC, ⟨s, hs, rfl⟩, h⟩
    rcases h with ⟨s', hs', he⟩ | h
    · obtain ⟨n, hn⟩ := (F.eq_of_core_eq he).2
      have h0 : n = -1 ∨ n = 0 := by
        have h1 : ((-2 : ℤ) : ℝ) < n ∧ (n : ℝ) < ((1 : ℤ) : ℝ) := by
          push_cast; constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
        rw [Int.cast_lt, Int.cast_lt] at h1
        omega
      rcases h0 with rfl | rfl <;> push_cast at hn
      · exact hl (show l = s by linarith [hs.1, hs'.2] ▸ hyC)
      · exact hr (show r = s by linarith [hs.2, hs'.1] ▸ hyC)
    · obtain ⟨⟨j, hj⟩, hjs⟩ := mem_iUnion.1 h
      exact Set.disjoint_left.1 (F.disjoint a hj) hjs (F.core_mem_circle a i s)
  have h₁ : C ⊆ K₁ :=
    (isPreconnected_iff_subset_of_disjoint_closed.1 hC K₁ K₂ hK₁ hK₂ hcov hdisj).resolve_right
      fun h => by
        obtain ⟨y, hyC, s, hs, rfl⟩ := hne
        exact eq_empty_iff_forall_notMem.1 hdisj _
          ⟨hyC, ⟨s, Ioo_subset_Icc_self hs, rfl⟩, h hyC⟩
  refine ⟨fun y hy => ?_, closure_minimal h₁ hK₁⟩
  obtain ⟨s, hs, rfl⟩ := h₁ hy
  exact ⟨s, ⟨lt_of_le_of_ne hs.1 fun e => hl (e ▸ hy),
    lt_of_le_of_ne hs.2 fun e => hr (e ▸ hy)⟩, rfl⟩

/-- A time between two others in a direction is between them. -/
theorem mem_Ioo_min_max_of_sgn {δ : Bool} {a b z : ℝ} (h₁ : 0 < sgn δ * (z - a))
    (h₂ : 0 < sgn δ * (b - z)) : z ∈ Ioo (min a b) (max a b) := by
  cases δ <;> simp only [sgn_true, sgn_false] at h₁ h₂
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    constructor <;> linarith
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    constructor <;> linarith

theorem sgn_mul_pos_of_mem_Ioo {δ : Bool} {a b z : ℝ} (h : 0 < sgn δ * (b - a))
    (hz : z ∈ Ioo (min a b) (max a b)) : 0 < sgn δ * (z - a) ∧ 0 < sgn δ * (b - z) := by
  cases δ <;> simp only [sgn_true, sgn_false] at h ⊢
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hz
    constructor <;> linarith [hz.1, hz.2]
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hz
    constructor <;> linarith [hz.1, hz.2]

namespace SlideSite

variable (site : H.SlideSite o) {F : H.CurveFrame o}

variable (F) in
/-- The dart is on the circle slid over, on the side of the bridge. -/
def IsBelow (d : H.Dart) : Prop := F.sideOf false d = (site.over, false)

omit [T2Space S] in
theorem IsBelow.fst_eq {d : H.Dart} (h : site.IsBelow F d) :
    (F.sideOf false d).1 = site.over := by
  rw [h]

omit [T2Space S] in
theorem sideOf_flipDart_false (d : H.Dart) :
    (F.sideOf false (H.flipDart false d)).1 = (F.sideOf false d).1 := by
  obtain ⟨i, t, σ, v, hd⟩ := F.exists_dartAt false d
  rw [hd.sideOf_eq, hd.flip_side.sideOf_eq]

omit [T2Space S] in
/-- Near a crossing of a site the alpha circle runs along the vertical line, in its direction. -/
theorem eventually_core_vertical {K : CurveSystem S m k} (G : K.CurveFrame o)
    {j : Fin m} {t x h ε : ℝ} {s : Bool}
    (hε : 0 < ε) {c : OpenPartialHomeomorph S E2} (hc : K.IsAxesAt o c (site.map (x, h)))
    (hcm : ∀ z ∈ c.source, site.map ((x, h) + quarterTurn (c z)) = z)
    (hp : G.core true j t = site.map (x, h)) (hs : G.AxisSign true j c t s) :
    ∀ᶠ u in 𝓝[≠] (0 : ℝ), ∃ y, G.core true j (t + u) = site.map (x, y) ∧
      0 < sgn s * u * (y - h) ∧ |y - h| < ε := by
  have ht : Tendsto (fun u : ℝ => G.core true j (t + u)) (𝓝[≠] 0) (𝓝 (site.map (x, h))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' ?_ 0 _ (by simpa using hp))
    exact ((G.continuous_band true j).comp (Continuous.prodMk_left 0)).comp
      (continuous_const.add continuous_id)
  have hsmall : ∀ᶠ z in 𝓝 (site.map (x, h)), |c z 0| < ε :=
    ((((PiLp.continuous_apply 2 _ 0).continuousAt.comp
      (c.continuousAt hc.mem_source)).abs).tendsto).eventually
      (Iio_mem_nhds (by simp [hc.apply_eq_zero, hε]))
  filter_upwards [hs, ht.eventually (c.open_source.mem_nhds hc.mem_source),
    ht.eventually (hc.eventually_iff true), ht.eventually hsmall] with u hu hsrc ha hsm
  set z := G.core true j (t + u)
  have h1 : c z 1 = 0 := by
    simpa [axisMap] using ha.1 (G.core_mem_circleUnion true j _)
  refine ⟨h + c z 0, ?_, ?_, by simpa using hsm⟩
  · conv_lhs => rw [← hcm z hsrc]
    congr 1
    rw [quarterTurn_apply]
    simp [h1]
  · simpa [axisMap] using hu

omit [T2Space S] in
/-- The open segment down from a crossing on the circle slid over. -/
theorem segment_props {x : ℝ} (hx : site.map (x, 3) ∈ H.alphaUnion) :
    IsPreconnected ((fun y => site.map (x, y)) '' Ico (5 / 2) 3) ∧
      ∀ y ∈ Ico (5 / 2 : ℝ) 3, site.map (x, y) ∈ H.alphaUnion ∧
        site.map (x, y) ∉ H.crossings := by
  have hmem : ∀ y ∈ Ico (5 / 2 : ℝ) 3, (x, y) ∈ bridgeDomain site.width := fun y hy =>
    Or.inr (Or.inl (by show 2 < y; linarith [hy.1]))
  refine ⟨isPreconnected_Ico.image _ (site.continuousOn_map.comp (by fun_prop) hmem),
    fun y hy => ⟨(site.alpha_iff _ (hmem y hy)).2 (Or.inr ⟨by show 2 < y; linarith [hy.1], hx⟩),
      fun h => ?_⟩⟩
  rcases (site.beta_iff _ (hmem y hy)).1 h.2 with h0 | h0 <;>
    linarith [hy.1, hy.2, show y = _ from h0]

theorem mem_times_slidFrame_true {i : Fin m} {t : ℝ} :
    t ∈ (site.slidFrame F).times true i ↔ t ∈ F.times true i ∨
      ∃ x : ℝ, site.map (x, 3) ∈ H.alphaUnion ∧ F.core true i t = site.map (x, 5 / 2) :=
  site.crossings_slidSystem _

variable (F) in
omit [T2Space S] in
/-- A dart below the circle slid over has a name along it with time in the unit interval. -/
theorem exists_dartAt_over (hf : site.HasFootBands F) {d : H.Dart} (hd : site.IsBelow F d) :
    ∃ x σ, x ∈ Ioo (0 : ℝ) 1 ∧ F.DartAt false (site.foot true) x σ false d := by
  obtain ⟨i, x, σ, v, hb⟩ := F.exists_dartAt false d
  obtain ⟨rfl, rfl⟩ : i = site.foot true ∧ v = false :=
    Prod.ext_iff.1 ((hb.sideOf_eq).symm.trans hd)
  refine ⟨Int.fract x, σ, site.fract_mem_Ioo hf hb.mem_times, ?_⟩
  have := hb.add_int (-⌊x⌋)
  rwa [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor] at this

/-- The crossing below a crossing on the circle slid over: its time, and what is in between. -/
theorem exists_drop (hf : site.HasFootBands F) {d : H.Dart} (hd : site.IsBelow F d) {j : Fin m}
    {t : ℝ} {α w : Bool} (h : F.DartAt true j t α w d) {x : ℝ} {σ : Bool}
    (hx01 : x ∈ Ioo (0 : ℝ) 1) (hb : F.DartAt false (site.foot true) x σ false d) :
    ∃ τ, 0 < sgn α * (τ - t) ∧ F.FreeBetween true j α t τ ∧ τ ∉ F.times true j ∧
      (site.slidFrame F).FreeBetween true j α t τ ∧ F.core true j τ = site.map (x, 5 / 2) ∧
      (site.slidFrame F).DartAt true j τ α w (site.topDart hf d hd.fst_eq) ∧
      (site.slidFrame F).DartAt true j τ (!α) w (site.topDart hf (H.flipDart false d)
        ((sideOf_flipDart_false d).trans hd.fst_eq)) := by
  set G := site.slidFrame F
  have hα : site.map (x, 3) ∈ H.alphaUnion := (site.mem_times_foot hf true x).1 hb.mem_times
  obtain ⟨c, hc, hcm⟩ := site.isAxesAt_foot (b := true) F.finite_crossings hα
  have hp : F.core true j t = site.map (x, footHeight true) :=
    h.1.symm.trans (hb.1.trans (site.core_foot hf true x))
  obtain ⟨εa, hεa⟩ := CurveFrame.exists_axisSign (F := F) (i := j) (t := t) (a := true)
    (c := c) (by rw [hp]; exact hc)
  have hq := h.quad_eq hb hc hp hεa (site.axisSign_foot hf hc.mem_source hc.apply_eq_zero hcm)
  obtain rfl : α = !εa := by
    revert hq
    cases α <;> cases εa <;> cases w <;> cases σ <;> decide
  obtain ⟨t', ht', hlt, hfree⟩ := F.exists_next ⟨t, h.mem_times⟩ t (!εa)
  have hle : sgn (!εa) * (t' - t) ≤ 1 := by
    by_contra! hgt
    have hm := (F.times_add_int (a := true) (i := j) (t := t)
      (if !εa then 1 else -1)).2 h.mem_times
    refine hfree _ ?_ ?_ hm <;> cases εa <;> simp at hgt ⊢ <;> linarith
  obtain ⟨hCc, hCmem⟩ := site.segment_props (x := x) hα
  set C := (fun y => site.map (x, y)) '' Ico (5 / 2 : ℝ) 3
  set C₀ := (fun y => site.map (x, y)) '' Ioo (5 / 2 : ℝ) 3
  have hC₀c : IsPreconnected C₀ := isPreconnected_Ioo.image _
    (site.continuousOn_map.comp (by fun_prop) fun y hy =>
      Or.inr (Or.inl (by show 2 < y; linarith [hy.1])))
  have hC₀ : C₀ ⊆ C := image_mono Ioo_subset_Ico_self
  have hCu : C ⊆ H.circleUnion true := by rintro _ ⟨y, hy, rfl⟩; exact (hCmem y hy).1
  have hCx : ∀ z ∈ H.crossings, z ∉ C := by
    rintro _ hz ⟨y, hy, rfl⟩
    exact (hCmem y hy).2 hz
  have hlow : ∀ x', site.map (x', 5 / 2) ∉ C₀ := fun x' ⟨y, hy, he⟩ => by
    have := (site.injective_mod (x, y) (Or.inr (Or.inl (by show 2 < y; linarith [hy.1])))
      (x', 5 / 2) (Or.inr (Or.inl (by norm_num))) he).1
    linarith [hy.1, show y = _ from this]
  have hev := site.eventually_core_vertical F (ε := 1 / 4) (by norm_num) hc hcm hp hεa
  -- the segment is in the arc from the old crossing to any point off it
  have harc : ∀ e, 0 < sgn (!εa) * (e - t) → ∀ A, IsPreconnected A → C₀ ⊆ A → A ⊆ C →
      F.core true j e ∉ A → A ⊆ F.core true j '' Ioo (min t e) (max t e) ∧
        closure A ⊆ F.core true j '' Icc (min t e) (max t e) := by
    intro e he A hA h₀ hAC heA
    obtain ⟨u, ⟨y, hy, hys, hysm⟩, hu, hu'⟩ :=
      (((CurveFrame.tendsto_sgn_mul (!εa)).eventually hev).and (Ioo_mem_nhdsGT he)).exists
    have hy3 : y ∈ Ioo (5 / 2 : ℝ) 3 := by
      rw [abs_lt] at hysm
      simp only [footHeight, cond_true] at hys hysm
      constructor <;> cases εa <;> simp at hys <;> nlinarith
    have htA : F.core true j t ∉ A := fun hh => hCx _ h.mem_times (hAC hh)
    refine F.subset_core_arc hA (hAC.trans hCu) ?_ ?_ ⟨_, h₀ ⟨y, hy3, hy.symm⟩, _,
      mem_Ioo_min_max_of_sgn (δ := !εa) ?_ ?_, rfl⟩
    · rcases min_choice t e with hh | hh <;> rw [hh] <;> assumption
    · rcases max_choice t e with hh | hh <;> rw [hh] <;> assumption
    · rw [add_sub_cancel_left, ← mul_assoc, sgn_mul_self, one_mul]
      exact hu
    · rw [mul_sub, mul_add, ← mul_assoc, sgn_mul_self, one_mul]
      linarith
  obtain ⟨τ, hτI, hτ⟩ := (harc t' hlt C hCc hC₀ Subset.rfl (hCx _ ht')).1
    (mem_image_of_mem _ (show (5 / 2 : ℝ) ∈ Ico (5 / 2) 3 by norm_num))
  obtain ⟨hτ0, hτt'⟩ := sgn_mul_pos_of_mem_Ioo hlt hτI
  have hfreeτ : F.FreeBetween true j (!εa) t τ := fun z h1 h2 => hfree z h1 (by linarith)
  have hτ1 : sgn (!εa) * (τ - t) < 1 := by linarith
  -- two times of one point in a period are equal
  have hper : ∀ z z', F.core true j z = F.core true j z' → |z - z'| < 1 → z = z' := by
    intro z z' he hlt
    obtain ⟨n, hn⟩ := (F.eq_of_core_eq he).2
    have h0 : n = 0 := by
      refine int_eq_zero_of_abs_lt ?_
      rwa [show (n : ℝ) = -(z - z') by linarith, abs_neg]
    rw [h0, Int.cast_zero, add_zero] at hn
    exact hn.symm
  -- the parallel is crossed in the same direction
  have hα' := (site.alpha_slideHeight_iff true x).2 hα
  obtain ⟨c', hc', hcm'⟩ :=
    site.isAxesAt_slidSystem (F.disjoint false) F.finite_crossings (b := true) hα
  have hτ' : G.core true j τ = site.map (x, slideHeight true) := hτ
  obtain ⟨ε', hε'⟩ := CurveFrame.exists_axisSign (F := G) (i := j) (t := τ) (a := true)
    (c := c') (by rw [hτ']; exact hc')
  obtain rfl : ε' = εa := by
    by_contra hne
    have hev' := site.eventually_core_vertical G (ε := 1 / 4) (by norm_num) hc' hcm' hτ' hε'
    obtain ⟨u, ⟨y, hy, hys, hysm⟩, hu, hu'⟩ := (((CurveFrame.tendsto_sgn_mul (!εa)).eventually
      hev').and (Ioo_mem_nhdsGT (show 0 < 1 - sgn (!εa) * (τ - t) by linarith))).exists
    rw [abs_lt] at hysm
    simp only [slideHeight, cond_true] at hys hysm
    have hy' : site.map (x, y) ∈ C₀ := by
      refine ⟨y, ⟨?_, by linarith⟩, rfl⟩
      cases εa <;> cases ε' <;> simp at hne hys <;> nlinarith
    obtain ⟨z, hz, he⟩ := (harc τ hτ0 C₀ hC₀c Subset.rfl hC₀ (hτ' ▸ hlow x)).1 hy'
    obtain ⟨hz1, hz2⟩ := sgn_mul_pos_of_mem_Ioo hτ0 hz
    have hzy := hper z (τ + sgn (!εa) * u) (he.trans hy.symm) (by
      rw [abs_lt]
      cases εa <;> simp at hz1 hz2 hτ1 hu' ⊢ <;> constructor <;> linarith)
    cases εa <;> simp at hzy hz2 <;> linarith
  -- no other new crossing is nearer
  have hfreeG : G.FreeBetween true j (!ε') t τ := by
    intro z h1 h2 hz
    rcases site.mem_times_slidFrame_true.1 hz with hz | ⟨x', -, hzx⟩
    · exact hfreeτ z h1 h2 hz
    have hin : site.map (x, 5 / 2) ∈ closure C₀ := by
      have ht₀ : Tendsto (fun y : ℝ => site.map (x, y)) (𝓝[>] (5 / 2))
          (𝓝 (site.map (x, 5 / 2))) :=
        tendsto_nhdsWithin_of_tendsto_nhds ((site.continuousOn_map.continuousAt
          ((isOpen_bridgeDomain _).mem_nhds (Or.inr (Or.inl (by norm_num))))).tendsto.comp
          ((continuous_const.prodMk continuous_id).tendsto' (5 / 2) _ rfl))
      exact mem_closure_of_tendsto ht₀
        (eventually_of_mem (Ioo_mem_nhdsGT (show (5 / 2 : ℝ) < 3 by norm_num))
          fun y hy => mem_image_of_mem _ hy)
    obtain ⟨y, hy, he⟩ := (harc z h1 C₀ hC₀c Subset.rfl hC₀ (hzx ▸ hlow x')).2 hin
    have hy' : 0 ≤ sgn (!ε') * (y - t) ∧ 0 ≤ sgn (!ε') * (z - y) := by
      obtain ⟨hy1, hy2⟩ := hy
      rcases le_total t z with hl | hl
      · rw [min_eq_left hl] at hy1; rw [max_eq_right hl] at hy2
        cases ε' <;> simp at h1 ⊢ <;> constructor <;> linarith
      · rw [min_eq_right hl] at hy1; rw [max_eq_left hl] at hy2
        cases ε' <;> simp at h1 ⊢ <;> constructor <;> linarith
    have hyτ := hper y τ (he.trans hτ.symm) (by
      rw [abs_lt]
      cases ε' <;> simp at hy' h1 h2 hτ1 ⊢ <;> constructor <;> linarith)
    rw [hyτ] at hy'
    linarith
  obtain ⟨-, htc⟩ := site.slidTime_mem_times F (b := true) hx01 hα
  have hεb := site.axisSign_slid F true (site.width_le_of_mem_alpha (b := true) hα) hx01
    hc'.mem_source hc'.apply_eq_zero hcm'
  have key : ∀ (v' α' : Bool) (D : H.Dart) (hD : (F.sideOf false D).1 = site.over),
      F.DartAt false (site.foot true) x σ v' D → F.DartAt true j t α' w D →
      G.DartAt true j τ α' w (site.topDart hf D hD) := fun v' α' D hD hDb hDa => by
    have hh := hDa.quad_eq hDb hc hp hεa
      (site.axisSign_foot hf hc.mem_source hc.apply_eq_zero hcm)
    exact (site.topDart_dartAt hf hD hx01 hDb).dartAt_of_quad_eq hc' htc hτ' hεb hε' hh.symm
  exact ⟨τ, hτ0, hfreeτ, hfree τ hτ0 hτt', hfreeG, hτ, key false _ d _ hb h,
    key true _ _ _ hb.flip_side h.flip_direction⟩

/-- The piece cut off an alpha edge below the circle slid over. -/
theorem edgeStep_true_oldDart_of_isBelow (hf : site.HasFootBands F) {d : H.Dart}
    (hd : site.IsBelow F d) :
    (site.slidFrame F).edgeStep true (site.oldDart F d) = site.topDart hf (H.flipDart false d)
      ((sideOf_flipDart_false d).trans hd.fst_eq) := by
  obtain ⟨j, t, α, w, h⟩ := F.exists_dartAt true d
  obtain ⟨x, σ, hx, hb⟩ := site.exists_dartAt_over F hf hd
  obtain ⟨τ, hτ, -, -, hfree, -, -, htop⟩ := site.exists_drop hf hd h hx hb
  exact CurveFrame.edgeStep_eq ⟨j, t, τ, α, w, hτ, hfree, site.oldDart_dartAt_true h, htop⟩

/-- Each new crossing on an alpha circle is below a crossing of the circle slid over at an end of
its old edge. -/
theorem exists_below_of_new (hf : site.HasFootBands F) {j : Fin m} {s : ℝ}
    (hs : s ∈ (site.slidFrame F).times true j) (hsF : s ∉ F.times true j) (v : Bool) :
    ∃ (D : H.Dart) (hD : site.IsBelow F D) (α : Bool), F.OnEdge true j s v D ∧
      (site.slidFrame F).DartAt true j s α v (site.topDart hf D hD.fst_eq) := by
  obtain ⟨x, hx, hsx⟩ := (site.mem_times_slidFrame_true.1 hs).resolve_left hsF
  have hxt : x ∈ F.times false (site.foot true) := (site.mem_times_foot hf true x).2 hx
  obtain ⟨s₀, hs₀⟩ := F.exists_sign false (site.foot true) hxt
  obtain ⟨D₀, hD₀⟩ : ∃ D, F.DartAt false (site.foot true) x true false D := ⟨_, hs₀ true false⟩
  obtain ⟨i, t₀, α, w, hD₀'⟩ := F.exists_dartAt true D₀
  obtain ⟨D, σ, hb, hDa⟩ : ∃ D σ, F.DartAt false (site.foot true) x σ false D ∧
      F.DartAt true i t₀ α v D := by
    by_cases hwv : w = v
    · exact ⟨D₀, true, hD₀, hwv ▸ hD₀'⟩
    · refine ⟨_, false, hD₀.flip_direction, ?_⟩
      rw [show v = !w by cases v <;> cases w <;> simp_all]
      exact hD₀'.flip_side
  have hD : site.IsBelow F D := hb.sideOf_eq
  replace hb := hb.add_int (-⌊x⌋)
  rw [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor] at hb
  obtain ⟨τ, h0, h1, h2, -, hτ, htop, -⟩ :=
    site.exists_drop hf hD hDa (site.fract_mem_Ioo hf hxt) hb
  rw [← Int.self_sub_floor, sub_eq_add_neg, ← Int.cast_neg, site.map_add_int, ← hsx] at hτ
  obtain ⟨rfl, n, rfl⟩ := F.eq_of_core_eq hτ
  exact ⟨D, hD, α, (show F.OnEdge true i τ v D from ⟨h2, t₀, α, h0, h1, hDa⟩).add_int n,
    htop.add_int n⟩

open scoped Classical in
/-- The dart from which the shortened edge of an old dart starts. -/
def slideStart (hf : site.HasFootBands F) (d : H.Dart) : site.slidSystem.Dart :=
  if h : site.IsBelow F d then site.topDart hf d h.fst_eq else site.oldDart F d

/-- A shortened alpha edge joins the starts at its two ends. -/
theorem edgeStep_true_slideStart (hf : site.HasFootBands F) (d : H.Dart) :
    (site.slidFrame F).edgeStep true (site.slideStart hf d) =
      site.slideStart hf (F.edgeStep true d) := by
  classical
  set G := site.slidFrame F
  obtain ⟨j, t, t', σ, v, hlt, hfree, hd, hd'⟩ := CurveFrame.joined_edgeStep (F := F) true d
  set d' := F.edgeStep true d
  have hle : sgn σ * (t' - t) ≤ 1 := by
    by_contra! hgt
    refine hfree _ ?_ ?_ ((F.times_add_int (if σ then 1 else -1)).2 hd.mem_times) <;>
      cases σ <;> simp at hgt ⊢ <;> linarith
  -- the start at each end is within the old edge
  have hstart : ∀ (D : H.Dart) (t₀ t₁ : ℝ) (δ : Bool), F.DartAt true j t₀ δ v D →
      0 < sgn δ * (t₁ - t₀) → t₁ ∈ F.times true j →
      ∃ r, G.DartAt true j r δ v (site.slideStart hf D) ∧ 0 ≤ sgn δ * (r - t₀) ∧
        0 < sgn δ * (t₁ - r) ∧ G.FreeBetween true j δ t₀ r ∧
        (site.IsBelow F D → r ∉ F.times true j) ∧ (¬ site.IsBelow F D → r = t₀) := by
    intro D t₀ t₁ δ hD h01 ht₁
    by_cases hb : site.IsBelow F D
    · obtain ⟨x, σx, hx, hxb⟩ := site.exists_dartAt_over F hf hb
      obtain ⟨τ, h0, h1, h2, h3, -, h4, -⟩ := site.exists_drop hf hb hD hx hxb
      refine ⟨τ, by rw [slideStart, dif_pos hb]; exact h4, h0.le, ?_, h3, fun _ => h2,
        fun h => absurd hb h⟩
      by_contra! hle
      rcases hle.lt_or_eq with hl | hl
      · exact h1 t₁ h01 (by linarith) ht₁
      · exact h2 ((sub_eq_zero.1 ((mul_eq_zero.1 hl).resolve_left
          (by cases δ <;> simp))) ▸ ht₁)
    · refine ⟨t₀, by rw [slideStart, dif_neg hb]; exact site.oldDart_dartAt_true hD, by simp,
        h01, fun z h1 h2 => ?_, fun h => absurd h hb, fun _ => rfl⟩
      exfalso
      linarith
  obtain ⟨r, hr, hr0, hr1, hrG, hrb, hrb'⟩ := hstart d t t' σ hd hlt hd'.mem_times
  obtain ⟨r', hr', hr0', hr1', hrG', hrb₂, hrb₂'⟩ :=
    hstart d' t' t (!σ) hd' (by rw [CurveFrame.sgn_not]; linarith) hd.mem_times
  rw [CurveFrame.sgn_not] at hr0' hr1'
  have hne : sgn σ * r < sgn σ * r' := by
    rcases lt_trichotomy (sgn σ * r) (sgn σ * r') with h | h | h
    · exact h
    · exfalso
      obtain rfl : r = r' := mul_left_cancel₀ (by cases σ <;> simp) h
      by_cases hb : site.IsBelow F d
      · by_cases hb' : site.IsBelow F d'
        · rw [slideStart, dif_pos hb] at hr
          rw [slideStart, dif_pos hb'] at hr'
          obtain ⟨x, σx, hx, hxb⟩ := site.exists_dartAt_over F hf hb
          obtain ⟨τ, -, -, -, -, -, htop, htop'⟩ := site.exists_drop hf hb hd hx hxb
          obtain ⟨-, -, -, l, rfl⟩ := htop.rep_eq hr
          have he := (htop'.add_int l).eq hr'
          obtain ⟨y, σy, hy, hyb⟩ := site.exists_dartAt_over F hf hb'
          have h1 := site.topDart_dartAt hf
            ((sideOf_flipDart_false d).trans hb.fst_eq) hx hxb.flip_side
          have h2 := site.topDart_dartAt hf hb'.fst_eq hy hyb
          exact Bool.false_ne_true (h1.rep_eq (he ▸ h2)).2.2.1
        · exact hrb hb (hrb₂' hb' ▸ hd'.mem_times)
      · rw [hrb' hb] at hr1'
        linarith
    · exfalso
      exact hrG r' (by linarith) (by linarith) hr'.mem_times
  refine CurveFrame.edgeStep_eq ⟨j, r, r', σ, v, by linarith, fun z h1 h2 hz => ?_, hr, hr'⟩
  have hzF : z ∉ F.times true j := hfree z (by linarith) (by linarith)
  obtain ⟨D, hD, α, hon, htop⟩ := site.exists_below_of_new hf hz hzF v
  have hon' : F.OnEdge true j z v d :=
    ⟨hzF, t, σ, by linarith, fun y y1 y2 => hfree y y1 (by linarith), hd⟩
  rcases hon'.eq_or_eq_edgeStep hon with rfl | rfl
  · rw [slideStart, dif_pos hD] at hr
    obtain ⟨-, -, -, l, hl⟩ := hr.rep_eq htop
    have h0 : l = 0 := by
      refine int_eq_zero_of_abs_lt (abs_lt.2 ⟨?_, ?_⟩) <;>
        cases σ <;> simp at hl h1 h2 hle hr0 hr1' hr0' <;> linarith
    rw [h0, Int.cast_zero, add_zero] at hl
    simp [hl] at h1
  · rw [slideStart, dif_pos hD] at hr'
    obtain ⟨-, -, -, l, hl⟩ := hr'.rep_eq htop
    have h0 : l = 0 := by
      refine int_eq_zero_of_abs_lt (abs_lt.2 ⟨?_, ?_⟩) <;>
        cases σ <;> simp at hl h1 h2 hle hr0 hr1' hr0' <;> linarith
    rw [h0, Int.cast_zero, add_zero] at hl
    simp [hl] at h2

end SlideSite

end Canon.Floer.Heegaard.CurveSystem

end

import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.EulerCount
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Germs
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Pants

/-!
# The regions at a band slide

The strips of a slide are the image of the part of the strip between the circles outside the
loops. A region after the slide either goes through the gap of the circle slid, and then lies in
the strips, on that circle and in the region beyond it from the bridge, or else lies in one region
before the slide and is within the strips or off them. Each point between the circles outside the
insides of the loops is in the region of a dart below the circle slid over.

## Main definitions

* `Canon.Floer.Heegaard.CurveSystem.SlideSite.stripSet`: the strips and the band;
* `Canon.Floer.Heegaard.CurveSystem.SlideSite.belowBridge`: a point across the gap.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.SlideSite.regionSet_subset_of_belowBridge_mem`;
* `Canon.Floer.Heegaard.CurveSystem.SlideSite.regionSet_subset_of_belowBridge_notMem`;
* `Canon.Floer.Heegaard.CurveSystem.SlideSite.exists_below_of_mem`.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Canon.Floer.Heegaard.CurveSystem.SlideSite

open Slide Nice

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} (site : H.SlideSite o) {F : H.CurveFrame o}

/-- The strips beside the circle slid over and the band. -/
def stripSet : Set S := site.map '' pantsInterior site.width 0

/-- A point across the gap from the band. -/
def belowBridge : S := site.map (0, -(1 / 4))

theorem mem_complement_slidSystem {z : S} :
    z ∈ site.slidSystem.complement ↔
      z ∉ H.alphaUnion ∧ z ∉ site.slidCircle ∧ ∀ l, l ≠ site.src → z ∉ H.beta l := by
  simp only [complement, mem_compl_iff, mem_union, not_or, betaUnion, mem_iUnion, not_exists]
  refine and_congr Iff.rfl ⟨fun h => ⟨?_, fun l hl => ?_⟩, fun h l => ?_⟩
  · simpa [slidSystem] using h site.src
  · simpa [slidSystem, update_of_ne hl] using h l
  · by_cases hl : l = site.src
    · simpa [slidSystem, hl] using h.1
    · simpa [slidSystem, update_of_ne hl] using h.2 l hl

theorem mem_complement_of_notMem_src {z : S} (h : z ∈ site.slidSystem.complement)
    (hs : z ∉ H.beta site.src) : z ∈ H.complement := by
  obtain ⟨h1, -, h3⟩ := site.mem_complement_slidSystem.1 h
  simp only [complement, mem_compl_iff, mem_union, not_or, betaUnion, mem_iUnion, not_exists]
  refine ⟨h1, fun l => ?_⟩
  by_cases hl : l = site.src
  exacts [hl ▸ hs, h3 l hl]

theorem alpha_notMem_column {q : ℝ × ℝ} (hq : q ∈ bridgeDomain site.width) {n : ℤ}
    (hn : |q.1 - n| < site.width) : site.map q ∉ H.alphaUnion := by
  intro hα
  rcases (site.alpha_iff q hq).1 hα with ⟨-, h⟩ | ⟨-, h⟩
  · linarith [site.width_le_of_mem_alpha (b := false) h n]
  · linarith [site.width_le_of_mem_alpha (b := true) h n]

theorem notMem_slidCircle_of_neg {q : ℝ × ℝ} (hy : q.2 < 0) :
    site.map q ∉ site.slidCircle := by
  intro h
  obtain ⟨n, s, hs⟩ := (site.mem_slidCircle_iff (Or.inl (by linarith))).1 h
  have := (loopY_mem_Icc site.width s).1
  rw [show loopY site.width s = q.2 from congrArg Prod.snd hs] at this
  linarith

/-- The half of a bridge below the circle slid. -/
theorem column_subset_complement :
    site.map '' (Ioo (-site.width) site.width ×ˢ Iio 0) ⊆
      H.complement ∩ site.slidSystem.complement := by
  rintro _ ⟨q, ⟨hX, hY⟩, rfl⟩
  have hY' : q.2 < 0 := hY
  have hq : q ∈ bridgeDomain site.width := Or.inl (by linarith)
  have hα := site.alpha_notMem_column hq (n := 0) (by simpa [abs_lt] using hX)
  have hβ : site.map q ∉ H.betaUnion := fun h => by
    rcases (site.beta_iff q hq).1 h with h | h <;> linarith
  exact ⟨fun h => h.elim hα hβ, site.mem_complement_slidSystem.2
    ⟨hα, site.notMem_slidCircle_of_neg hY', fun l _ hl => hβ (mem_iUnion.2 ⟨l, hl⟩)⟩⟩

theorem isPreconnected_column :
    IsPreconnected (site.map '' (Ioo (-site.width) site.width ×ˢ Iio 0)) :=
  (isPreconnected_Ioo.prod isPreconnected_Iio).image _
    (site.continuousOn_map.mono fun q hq => Or.inl (by linarith [show q.2 < 0 from hq.2]))

theorem belowBridge_mem_column :
    site.belowBridge ∈ site.map '' (Ioo (-site.width) site.width ×ˢ Iio 0) :=
  ⟨_, ⟨⟨neg_lt_zero.2 site.width_pos, site.width_pos⟩, by norm_num⟩, rfl⟩

/-- A point of the circle slid off the new curves is in the gap. -/
theorem exists_gap_of_mem_src {z : S} (hz : z ∈ site.slidSystem.complement)
    (hs : z ∈ H.beta site.src) :
    ∃ X, |X| < site.width / 2 ∧ ((X, 0) : ℝ × ℝ) ∉ closedHole site.width ∧
      site.map (X, 0) = z := by
  rw [← site.range_src] at hs
  obtain ⟨X, rfl⟩ := hs
  have hr := site.width_pos
  obtain ⟨hL, -⟩ := (site.mem_complement_slidSystem.1 hz).2
  obtain ⟨n, hn⟩ : ∃ n : ℤ, |X - n| < site.width / 2 := by
    by_contra! h
    exact hL ((site.mem_slidCircle_iff_of_forall (Or.inl (by norm_num)) h).2 (Or.inl rfl))
  refine ⟨X - n, hn, fun hcl => ?_, by rw [← site.map_add_int (X - n) 0 n, sub_add_cancel]⟩
  rcases (mem_closedHole_iff hr site.width_le).1 hcl with h | ⟨l, s, hs⟩
  · linarith [(loopLow_mem_Icc hr (X - n)).1, show loopLow site.width (X - n) < 0 from h.1]
  · exact hL ((site.mem_slidCircle_iff (Or.inl (by norm_num))).2
      ⟨l + n, s, hs.trans (Prod.ext (by push_cast; ring) rfl)⟩)

/-- A point of the circle slid off the new curves is in the region across the gap. -/
theorem exists_regionSet_of_mem_src {z : S} (hz : z ∈ site.slidSystem.complement)
    (hs : z ∈ H.beta site.src) {R : site.slidSystem.Region}
    (hR : z ∈ site.slidSystem.regionSet R) : site.belowBridge ∈ site.slidSystem.regionSet R := by
  obtain ⟨X, hn, -, rfl⟩ := site.exists_gap_of_mem_src hz hs
  have hr := site.width_pos
  have hX' := abs_lt.1 hn
  set C := site.map '' (Ioo (-site.width) site.width ×ˢ Iio 0)
  have hz' : site.map (X, 0) ∈ closure C := by
    have ht : Tendsto (fun y : ℝ => site.map (X, y)) (𝓝[<] 0) (𝓝 (site.map (X, 0))) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((site.continuousOn_map.continuousAt
        ((isOpen_bridgeDomain _).mem_nhds (Or.inl (by norm_num)))).tendsto.comp
          ((continuous_const.prodMk continuous_id).tendsto' (0 : ℝ) _ rfl))
    exact mem_closure_of_tendsto ht (eventually_of_mem self_mem_nhdsWithin fun y hy =>
      mem_image_of_mem _ ⟨⟨by linarith, by linarith⟩, hy⟩)
  have hsub : insert (site.map (X, 0)) C ⊆ site.slidSystem.complement :=
    insert_subset hz fun w hw => (site.column_subset_complement hw).2
  exact subset_regionSet_of_isPreconnected (site.isPreconnected_column.subset_closure
    (subset_insert _ _) (insert_subset hz' subset_closure)) hsub (mem_insert _ _)
    hR (mem_insert_of_mem _ site.belowBridge_mem_column)

variable [T2Space S]

/-- In the frame the region across the gap is that of the point there. -/
theorem belowBridge_mem_regionSet (hf : site.HasFootBands F) {d : H.Dart}
    (hd : F.OnEdge false site.src 0 false d) :
    site.belowBridge ∈ H.regionSet (dartRegion F.isTransverse d) := by
  have h := hd.dartRegion
  obtain ⟨w, hw, (hw0 : 0 < w)⟩ := (h.and self_mem_nhdsWithin).exists
  rw [show F.band false site.src = site.levelBand 0 from hf false] at hw
  refine subset_regionSet_of_isPreconnected site.isPreconnected_column
    (fun z hz => (site.column_subset_complement hz).1) ?_ hw site.belowBridge_mem_column
  refine ⟨(0, 0 + squeezeLine (1 / 2) (sgn false * w)),
    ⟨⟨neg_lt_zero.2 site.width_pos, site.width_pos⟩, ?_⟩, rfl⟩
  have := strictMono_squeezeLine (w := 1 / 2) (by norm_num)
    (show sgn false * w < 0 by simpa using hw0)
  simpa [squeezeLine_zero] using this

theorem isClosed_pantsImage : IsClosed (site.pantsImage (0 : ℝ)) :=
  site.isCompact_pantsImage.isClosed

omit [T2Space S] in
theorem isOpen_stripSet : IsOpen site.stripSet :=
  site.isOpen_image (isOpen_pantsInterior site.width_pos site.width_le 0)
    (pantsInterior_subset site.width_pos site.width_le 0)

omit [T2Space S] in
theorem stripSet_subset_pantsImage : site.stripSet ⊆ site.pantsImage 0 := by
  refine image_mono fun q ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨by linarith, h2.le⟩, fun h => h3 ?_⟩
  exact (mem_closedHole_iff site.width_pos site.width_le).2 (Or.inl h)

omit [T2Space S] in
/-- The points of the pants off the new curves are in the strips or in the gap. -/
theorem mem_stripSet_or_src {z : S} (hz : z ∈ site.slidSystem.complement)
    (hp : z ∈ site.pantsImage 0) : z ∈ site.stripSet ∨ z ∈ H.beta site.src := by
  obtain ⟨⟨X, Y⟩, hq, rfl⟩ := hp
  obtain ⟨hα, hL, hβ⟩ := site.mem_complement_slidSystem.1 hz
  obtain ⟨⟨h1, h2⟩, h3⟩ := id hq
  simp only [neg_zero] at h1
  rcases (show (0 : ℝ) ≤ Y from h1).eq_or_lt with rfl | h0
  · exact Or.inr site.map_mem_beta_src
  rcases (show Y ≤ (3 : ℝ) from h2).eq_or_lt with rfl | h4
  · exact absurd site.map_mem_beta_over (hβ _ site.src_ne_over.symm)
  refine Or.inl ⟨(X, Y), ⟨⟨h0, h4⟩, fun h => ?_⟩, rfl⟩
  rcases (mem_closedHole_iff site.width_pos site.width_le).1 h with h | ⟨n, s, hs⟩
  · exact h3 h
  · exact hL ((site.mem_slidCircle_iff (site.pants_subset_bridgeDomain hq)).2 ⟨n, s, hs⟩)

omit [T2Space S] in
theorem notMem_stripSet_of_openHole {q : ℝ × ℝ} (hq : q ∈ bridgeDomain site.width)
    (h : q ∈ openHole site.width) : site.map q ∉ site.stripSet := by
  rintro ⟨p, hp, he⟩
  obtain ⟨hy, n, hn⟩ :=
    site.injective_mod p (pantsInterior_subset site.width_pos site.width_le 0 hp) q hq he
  rw [show q = (p.1 + n, p.2) from Prod.ext hn hy.symm, add_int_mem_openHole] at h
  exact hp.2 ((mem_closedHole_iff site.width_pos site.width_le).2 (Or.inl h))

omit [T2Space S] in
theorem mem_openHole_of_forall {X Y : ℝ} (hX : ∀ n : ℤ, site.width / 2 ≤ |X - n|) (h0 : 0 < Y)
    (h1 : Y < 5 / 2) : (X, Y) ∈ openHole site.width := by
  obtain ⟨hh, hl⟩ := loopHigh_eq_of_forall site.width_pos site.width_le hX
  exact ⟨hl.trans_lt h0, h1.trans_eq hh.symm⟩

variable (F) in
include F in
/-- A region through the gap lies in the strips, in the gap and in the region across it. -/
theorem regionSet_subset_of_belowBridge_mem {R' : site.slidSystem.Region}
    (hR' : site.belowBridge ∈ site.slidSystem.regionSet R') {R : H.Region}
    (hR : site.belowBridge ∈ H.regionSet R) :
    site.slidSystem.regionSet R' ⊆ H.regionSet R ∪ site.stripSet ∪ H.beta site.src := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have hr := site.width_pos
  set N := site.map '' ((Ioo (-(site.width / 2)) (site.width / 2) ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2)) \
    closedHole site.width)
  have hNd : (Ioo (-(site.width / 2)) (site.width / 2) ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2)) \
      closedHole site.width ⊆ bridgeDomain site.width :=
    fun q hq => Or.inl (by linarith [hq.1.2.2])
  have hN : IsOpen N := site.isOpen_image
    ((isOpen_Ioo.prod isOpen_Ioo).sdiff (isClosed_closedHole hr site.width_le)) hNd
  set U₁ := H.regionSet R ∪ site.stripSet ∪ N with hU₁
  set U₂ := (⋃ (R₂ : H.Region) (_ : R₂ ≠ R), H.regionSet R₂) \ site.pantsImage 0
  have hU₁o : IsOpen U₁ :=
    ((isOpen_regionSet F.isOpen_complement R).union site.isOpen_stripSet).union hN
  have hU₂o : IsOpen U₂ := (isOpen_iUnion fun R₂ => isOpen_iUnion fun _ =>
    isOpen_regionSet F.isOpen_complement R₂).sdiff site.isClosed_pantsImage
  -- the points of the complement in the first set
  have hN' : ∀ z ∈ N, z ∈ site.slidSystem.complement →
      z ∈ H.regionSet R ∪ site.stripSet ∪ H.beta site.src := by
    rintro _ ⟨⟨X, Y⟩, ⟨⟨hX, hY⟩, hcl⟩, rfl⟩ hz
    rcases lt_trichotomy Y 0 with h | rfl | h
    · exact Or.inl (Or.inl (subset_regionSet_of_isPreconnected site.isPreconnected_column
        (fun w hw => (site.column_subset_complement hw).1) site.belowBridge_mem_column hR
        (mem_image_of_mem _ ⟨⟨by linarith [hX.1], by linarith [hX.2]⟩, h⟩)))
    · exact Or.inr site.map_mem_beta_src
    · exact Or.inl (Or.inr ⟨_, ⟨⟨h, by linarith [hY.2]⟩, hcl⟩, rfl⟩)
  intro z hz
  have hsub : site.slidSystem.regionSet R' ⊆ U₁ := by
    have hpre : IsPreconnected (site.slidSystem.regionSet R') := by
      rw [regionSet_eq_connectedComponentIn hR']
      exact isPreconnected_connectedComponentIn
    intro w hw
    by_contra hwn
    have hcov : site.slidSystem.regionSet R' ⊆ U₁ ∪ U₂ := fun y hy => by
      have hyc := regionSet_subset_complement _ hy
      by_cases hsrc : y ∈ H.beta site.src
      · left; right
        obtain ⟨X, hX, hcl, he⟩ := site.exists_gap_of_mem_src hyc hsrc
        exact ⟨(X, 0), ⟨⟨abs_lt.1 hX, by norm_num⟩, hcl⟩, he⟩
      have hyH := site.mem_complement_of_notMem_src hyc hsrc
      obtain ⟨R₂, hR₂⟩ : ∃ R₂, y ∈ H.regionSet R₂ := ⟨_, mem_regionSet.2 ⟨hyH, rfl⟩⟩
      by_cases hp : y ∈ site.pantsImage 0
      · exact Or.inl (Or.inl (Or.inr ((site.mem_stripSet_or_src hyc hp).resolve_right hsrc)))
      by_cases hRR : R₂ = R
      · exact Or.inl (Or.inl (Or.inl (hRR ▸ hR₂)))
      · exact Or.inr ⟨mem_iUnion₂.2 ⟨R₂, hRR, hR₂⟩, hp⟩
    have hw₂ : w ∈ U₂ := by
      have hwc := regionSet_subset_complement _ hw
      have hsrc : w ∉ H.beta site.src := fun hsrc => by
        obtain ⟨X, hX, hcl, he⟩ := site.exists_gap_of_mem_src hwc hsrc
        exact hwn (Or.inr ⟨(X, 0), ⟨⟨abs_lt.1 hX, by norm_num⟩, hcl⟩, he⟩)
      have hwH := site.mem_complement_of_notMem_src hwc hsrc
      refine ⟨mem_iUnion₂.2 ⟨_, fun h => hwn (Or.inl (Or.inl (h ▸ mem_regionSet.2 ⟨hwH, rfl⟩))),
        mem_regionSet.2 ⟨hwH, rfl⟩⟩, fun hp => hwn (Or.inl (Or.inr ?_))⟩
      exact (site.mem_stripSet_or_src hwc hp).resolve_right hsrc
    obtain ⟨y, hy, hy1, hy2⟩ := hpre U₁ U₂ hU₁o hU₂o hcov
      ⟨_, hR', Or.inl (Or.inl hR)⟩ ⟨w, hw, hw₂⟩
    rcases hy1 with (hy1 | hy1) | hy1
    · obtain ⟨R₂, hne, hy₂⟩ := by simpa using hy2.1
      exact hne (eq_of_mem_regionSet hy₂ hy1)
    · exact hy2.2 (site.stripSet_subset_pantsImage hy1)
    · rcases hN' y hy1 (regionSet_subset_complement _ hy) with (h | h) | h
      · obtain ⟨R₂, hne, hy₂⟩ := by simpa using hy2.1
        exact hne (eq_of_mem_regionSet hy₂ h)
      · exact hy2.2 (site.stripSet_subset_pantsImage h)
      · obtain ⟨R₂, -, hy₂⟩ := by simpa using hy2.1
        exact (regionSet_subset_complement R₂ hy₂) (Or.inr (mem_iUnion.2 ⟨_, h⟩))
  rcases hsub hz with h | h
  · exact Or.inl h
  · exact hN' z h (regionSet_subset_complement _ hz)

/-- A region which misses the gap lies in one region, and in the strips or off them. -/
theorem regionSet_subset_of_belowBridge_notMem {R' : site.slidSystem.Region}
    (hR' : site.belowBridge ∉ site.slidSystem.regionSet R') {z : S}
    (hz : z ∈ site.slidSystem.regionSet R') {R : H.Region} (hzR : z ∈ H.regionSet R) :
    site.slidSystem.regionSet R' ⊆ H.regionSet R ∧
      (site.slidSystem.regionSet R' ⊆ site.stripSet ∨
        Disjoint (site.slidSystem.regionSet R') site.stripSet) := by
  have hsrc : ∀ y ∈ site.slidSystem.regionSet R', y ∉ H.beta site.src := fun y hy hs =>
    hR' (site.exists_regionSet_of_mem_src (regionSet_subset_complement _ hy) hs hy)
  have hH : site.slidSystem.regionSet R' ⊆ H.complement := fun y hy =>
    site.mem_complement_of_notMem_src (regionSet_subset_complement _ hy) (hsrc y hy)
  have hpre : IsPreconnected (site.slidSystem.regionSet R') := by
    rw [regionSet_eq_connectedComponentIn hz]
    exact isPreconnected_connectedComponentIn
  refine ⟨subset_regionSet_of_isPreconnected hpre hH hz hzR, ?_⟩
  by_cases hne : (site.slidSystem.regionSet R' ∩ site.stripSet).Nonempty
  · refine Or.inl (hpre.subset_left_of_subset_union site.isOpen_stripSet
      site.isClosed_pantsImage.isOpen_compl ?_ (fun y hy => ?_) hne)
    · exact Set.disjoint_left.2 fun y hy hy' => hy' (site.stripSet_subset_pantsImage hy)
    · by_cases hp : y ∈ site.pantsImage 0
      · exact Or.inl ((site.mem_stripSet_or_src (regionSet_subset_complement _ hy)
          hp).resolve_right (hsrc y hy))
      · exact Or.inr hp
  · exact Or.inr (Set.disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hne))

omit [T2Space S] in
theorem column_or_high_of_mem_pantsInterior {q : ℝ × ℝ} (hq : q ∈ pantsInterior site.width 0) :
    (∃ n : ℤ, |q.1 - n| < site.width) ∨ 2 < q.2 := by
  by_contra! h
  have hr := site.width_pos
  rcases pantsInterior_subset hr site.width_le 0 hq with h1 | h1 | ⟨n, hn⟩
  · have h' : ∀ n : ℤ, site.width / 2 ≤ |q.1 - n| := fun n => by linarith [h.1 n]
    obtain ⟨hh, hl⟩ := loopHigh_eq_of_forall hr site.width_le h'
    refine hq.2 ((mem_closedHole_iff hr site.width_le).2 (Or.inl ?_))
    exact site.mem_openHole_of_forall h' hq.1.1 (by linarith)
  · linarith [h.2]
  · linarith [h.1 n]

omit [T2Space S] in
theorem column_or_high_of_mem_slidCircle {q : ℝ × ℝ} (hq : q ∈ bridgeDomain site.width)
    (h : site.map q ∈ site.slidCircle) :
    (∃ n : ℤ, |q.1 - n| < site.width) ∨ q.2 = 0 ∨ 2 < q.2 := by
  by_contra! h'
  rcases (site.mem_slidCircle_iff_of_forall hq fun n => by linarith [h'.1 n, site.width_pos]).1 h
    with h0 | h0
  · exact h'.2.1 h0
  · linarith [h'.2.2]

variable (F) in
/-- A point between the circles, on a bridge or above the middle, is in the region of a dart
below the circle slid over. -/
theorem exists_below_of_mem (hf : site.HasFootBands F)
    (hne : (F.times false site.over).Nonempty) {q : ℝ × ℝ} (h0 : 0 < q.2) (h3 : q.2 < 3)
    (hq : (∃ n : ℤ, |q.1 - n| < site.width) ∨ 2 < q.2) (hc : site.map q ∈ H.complement) :
    ∃ d, site.IsBelow F d ∧ site.map q ∈ H.regionSet (dartRegion F.isTransverse d) := by
  obtain ⟨X, Y⟩ := q
  simp only at h0 h3 hq
  have hdom : ∀ y, Y ≤ y → (X, y) ∈ bridgeDomain site.width := fun y hy =>
    hq.elim (fun hn => Or.inr (Or.inr hn)) fun h2 => Or.inr (Or.inl (by show 2 < y; linarith))
  have h3α : site.map (X, 3) ∉ H.alphaUnion := by
    rcases hq with ⟨n, hn⟩ | h2
    · exact site.alpha_notMem_column (hdom 3 h3.le) hn
    · exact fun h => hc (Or.inl ((site.alpha_iff _ (hdom Y le_rfl)).2 (Or.inr ⟨h2, h⟩)))
  have hseg : (fun y => site.map (X, y)) '' Ico Y 3 ⊆ H.complement := by
    rintro _ ⟨y, hy, rfl⟩
    refine fun h => h.elim (fun hα => ?_) fun hβ => ?_
    · rcases hq with ⟨n, hn⟩ | h2
      · exact site.alpha_notMem_column (hdom y hy.1) hn hα
      · rcases (site.alpha_iff _ (hdom y hy.1)).1 hα with ⟨h, -⟩ | ⟨-, h⟩
        · linarith [hy.1, show y < 1 from h]
        · exact h3α h
    · rcases (site.beta_iff _ (hdom y hy.1)).1 hβ with h | h <;>
        linarith [hy.1, hy.2, show y = _ from h]
  have hu : X ∉ F.times false (site.foot true) := fun h =>
    h3α ((site.mem_times_foot hf true X).1 h)
  obtain ⟨d, hd⟩ := F.exists_onEdge hu hne false
  refine ⟨d, hd.sideOf_eq, ?_⟩
  have hlim : Tendsto (fun w : ℝ => 3 + squeezeLine (1 / 2) (sgn false * w)) (𝓝[>] 0) (𝓝 3) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto'
      (continuous_const.add ((contDiff_squeezeLine _).continuous.comp (by fun_prop))) 0 _
      (by simp [squeezeLine_zero]))
  obtain ⟨w, ⟨hw, hw'⟩, (hw0 : 0 < w)⟩ :=
    ((hd.dartRegion.and (hlim.eventually (Ioi_mem_nhds h3))).and self_mem_nhdsWithin).exists
  have hneg := strictMono_squeezeLine (w := 1 / 2) (by norm_num)
    (show sgn false * w < 0 by simpa using hw0)
  rw [squeezeLine_zero] at hneg
  rw [show F.band false (site.foot true) = site.levelBand (footHeight true) from hf true] at hw
  exact subset_regionSet_of_isPreconnected (isPreconnected_Ico.image _
    (site.continuousOn_map.comp (by fun_prop) fun y hy => hdom y hy.1)) hseg
    ⟨3 + squeezeLine (1 / 2) (sgn false * w), ⟨le_of_lt hw', by linarith⟩, rfl⟩ hw
    ⟨Y, ⟨le_rfl, h3⟩, rfl⟩

end Canon.Floer.Heegaard.CurveSystem.SlideSite

end

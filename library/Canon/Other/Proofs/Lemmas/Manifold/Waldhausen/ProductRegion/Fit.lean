import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ProductRegion.Collars

/-!
# The pinch of a region between two parts

A homeomorphism of the parts of a region that is the change of coordinates in the tube near the rim
pairs them as a pinch. Its width can be taken so small that the vertical lines of the pinched
product over the first part, and short ones at the second part, lie in the closed region.

## Main results

* `Canon.Crossing.PieceRegion.mem_nhds_leftPart`: off the rim the first part is a neighbourhood
  of each of its points in the first set.
* `Canon.Crossing.PieceRegion.exists_pinch`
-/

noncomputable section

open Set Function Topology Filter

namespace Canon

namespace Crossing.PieceRegion

variable {X : Type*} [TopologicalSpace X] [T2Space X] {S T O : Set X} {C : Crossing S T O}
  (R : C.PieceRegion)

omit [T2Space X] in
/-- The closed quadrant of the tube at the rim is in the closed region. -/
theorem tube_mem_closure {p} (hp : p ∈ R.rim) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a < R.width) (hb' : b < R.width) :
    C.tube (p, halfClamp a, halfClamp b) ∈ closure R.inner := by
  have hw := R.width_le
  have hcont : Continuous fun s : ℝ => C.tube (p, halfClamp (a + s), halfClamp (b + s)) :=
    C.isOpenEmbedding_tube.continuous.comp (continuous_const.prodMk
      ((continuous_halfClamp.comp (continuous_const.add continuous_id)).prodMk
        (continuous_halfClamp.comp (continuous_const.add continuous_id))))
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [add_zero] at hlim
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < R.width - max a b by
    rcases max_cases a b with h | h <;> linarith)] with s hs
  have h1 := le_max_left a b
  have h2 := le_max_right a b
  have h3 := hs.1
  have h4 := hs.2
  have ea : (halfClamp (a + s) : ℝ) = a + s :=
    halfClamp_of_abs_le (by rw [abs_of_pos (by linarith)]; linarith)
  have eb : (halfClamp (b + s) : ℝ) = b + s :=
    halfClamp_of_abs_le (by rw [abs_of_pos (by linarith)]; linarith)
  refine (R.tube_mem_iff p hp _ _ ?_ ?_).2 ?_
  · rw [ea, abs_of_pos (by linarith)]; linarith
  · rw [eb, abs_of_pos (by linarith)]; linarith
  · rw [ea, eb]; constructor <;> linarith

/-- Off the rim the first part is a neighbourhood of each of its points in the first set. -/
theorem mem_nhds_leftPart {y : (S ∩ O : Set X)} (hy : y ∈ R.leftPart)
    (hr : (y : X) ∉ Subtype.val '' R.rim) : R.leftPart ∈ 𝓝 y := by
  refine mem_interior_iff_mem_nhds.1 ((R.rimCollar_left.mem_or y hy).resolve_right ?_)
  rintro ⟨⟨p, hp⟩, e⟩
  refine hr ⟨p, hp, ?_⟩
  rw [← e, leftCollar, R.squash_zero, C.crossLeft_zero]

omit [T2Space X] in
/-- A point of the first part on the rim is the middle of the band there. -/
theorem exists_eq_crossLeft {y : (S ∩ O : Set X)} (hr : (y : X) ∈ Subtype.val '' R.rim) :
    ∃ p ∈ R.rim, y = C.crossLeft (p, ⟨0, by simp⟩) := by
  obtain ⟨p, hp, e⟩ := hr
  exact ⟨p, hp, Subtype.ext (e.symm.trans (C.crossLeft_zero p).symm)⟩

omit [T2Space X] in
/-- Short lines over the first part outside the band go inside, the bound on their lengths being
common. -/
theorem exists_left_mem_inner :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ R.leftPart, y ∉ R.band → ∀ t, 0 < t → t < ε →
      C.left (y, halfClamp t) ∈ R.inner := by
  have hK : IsCompact (R.leftPart \ R.band) := R.isCompact_leftPart.diff R.isOpen_band
  have key : ∀ y ∈ R.leftPart \ R.band, ∀ᶠ z in 𝓝 ((0 : ℝ), y),
      0 < z.1 → |z.1| ≤ 1 / 2 → C.left (z.2, halfClamp z.1) ∈ R.inner := fun y hy => by
    have hr : (y : X) ∉ Subtype.val '' R.rim := fun h => by
      obtain ⟨p, hp, rfl⟩ := R.exists_eq_crossLeft h
      exact hy.2 (mem_image_of_mem _ (show (p, _) ∈ R.rim ×ˢ _ from ⟨hp, by simp [R.width_pos]⟩))
    have hc : Tendsto (fun z : ℝ × (S ∩ O : Set X) => (z.2, halfClamp z.1)) (𝓝 (0, y))
        (𝓝 (y, ⟨0, by simp⟩)) :=
      (continuous_snd.prodMk (continuous_halfClamp.comp continuous_fst)).tendsto'
        (0, y) (y, ⟨0, by simp⟩) (Prod.ext rfl halfClamp_zero)
    filter_upwards [hc.eventually (R.left_mem_iff y hy.1 hr)] with z hz h0 h1
    exact hz.2 (by rwa [halfClamp_of_abs_le h1])
  obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff.1
    (hK.eventually_forall_of_forall_eventually (P := fun (t : ℝ) y =>
      0 < t → |t| ≤ 1 / 2 → C.left (y, halfClamp t) ∈ R.inner) key)
  refine ⟨min ε (1 / 2), by positivity, fun y hy hyb t ht htε => ?_⟩
  rw [lt_min_iff] at htε
  exact hsub (by rw [Real.dist_0_eq_abs, abs_of_pos ht]; exact htε.1) y ⟨hy, hyb⟩ ht
    (by rw [abs_of_pos ht]; exact htε.2.le)

/-- A homeomorphism of the parts of a region that near the rim is the change of coordinates in the
tube pairs them as a pinch whose short vertical lines lie in the closed region. -/
theorem exists_pinch (g : R.leftPart ≃ₜ R.rightPart) {δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ p ∈ R.rim, ∀ b : Ioo (-1 : ℝ) 1, ∀ hb : C.crossLeft (p, b) ∈ R.leftPart,
      |(b : ℝ)| < δ → (g ⟨_, hb⟩ : (T ∩ O : Set X)) = C.crossRight (p, b)) :
    ∃ P : C.Pinch, P.rim = R.rim ∧ P.part = R.leftPart ∧
      (∀ y : R.leftPart, P.pair y = g y) ∧
      MapsTo C.leftLine P.region (closure R.inner) ∧
      (∀ y ∈ P.part, 0 < P.depth y →
        ∀ᶠ t : ℝ in 𝓝[>] 0, C.left (y, halfClamp t) ∈ closure R.inner) ∧
      ∀ y ∈ P.part, 0 < P.depth y →
        ∀ᶠ t : ℝ in 𝓝[>] 0, C.right (P.pair y, halfClamp t) ∈ closure R.inner := by
  classical
  obtain ⟨p₀, hp₀⟩ := R.rim_nonempty
  obtain ⟨ε, hε, hline⟩ := R.exists_left_mem_inner
  set w := min (min R.width δ) ε
  have hw : 0 < w := lt_min (lt_min R.width_pos hδ) hε
  have hwR : w ≤ R.width := (min_le_left _ _).trans (min_le_left _ _)
  have hwδ : w ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  set pair : (S ∩ O : Set X) → (T ∩ O : Set X) := fun y =>
    if h : y ∈ R.leftPart then g ⟨y, h⟩
    else extend C.crossLeft C.crossRight (fun _ => C.crossRight (p₀, ⟨0, by simp⟩)) y
  have hpart : ∀ y : R.leftPart, pair y = g y := fun y => dif_pos y.2
  have hband : ∀ p ∈ R.rim, ∀ b : Ioo (-1 : ℝ) 1, |(b : ℝ)| < w →
      pair (C.crossLeft (p, b)) = C.crossRight (p, b) := fun p hp b hb => by
    simp only [pair]
    split_ifs with h
    · exact hg p hp b h (hb.trans_le hwδ)
    · exact C.injective_crossLeft.extend_apply _ _ _
  have hB : ∀ p ∈ R.rim, C.crossLeft (p, ⟨0, by simp⟩) ∈ C.crossLeft ''
      (R.rim ×ˢ {b : Ioo (-1 : ℝ) 1 | |(b : ℝ)| < w}) := fun p hp =>
    mem_image_of_mem _ (show (p, _) ∈ R.rim ×ˢ _ from ⟨hp, by simp [hw]⟩)
  have hrim : ∀ y : R.leftPart, ((g y : (T ∩ O : Set X)) : X) ∈ Subtype.val '' R.rim →
      ∃ p ∈ R.rim, (y : (S ∩ O : Set X)) = C.crossLeft (p, ⟨0, by simp⟩) := by
    rintro y ⟨p, hp, e⟩
    have hm : C.crossLeft (p, ⟨0, by simp⟩) ∈ R.leftPart :=
      (R.crossLeft_mem_iff p hp _ (by simp [R.width_pos])).2 le_rfl
    refine ⟨p, hp, congrArg Subtype.val (g.injective (a₂ := ⟨_, hm⟩) (Subtype.ext ?_))⟩
    rw [hg p hp _ hm (by simp [hδ])]
    exact Subtype.ext (e.symm.trans (C.tube_zero p).symm)
  obtain ⟨P, hPr, hPp, hPpair, hPw⟩ : ∃ P : C.Pinch, P.rim = R.rim ∧ P.part = R.leftPart ∧
      P.pair = pair ∧ P.width = w := by
    refine ⟨{
      rim := R.rim
      isClopen_rim := R.isClopen_rim
      width := w
      width_pos := hw
      width_le := hwR.trans R.width_le
      part := R.leftPart
      isCompact_part := R.isCompact_leftPart
      pair := pair
      continuousOn_pair := fun y hy => ?_
      injOn_pair := ?_
      pair_crossLeft := hband
      mem_part_iff := fun p hp b hb => R.crossLeft_mem_iff p hp b (hb.trans_le hwR)
      frontier_part := ?_
      pair_mem := ?_ }, rfl, rfl, rfl, rfl⟩
    · -- The band is open, and off it the part is a neighbourhood.
      refine ContinuousAt.continuousWithinAt ?_
      by_cases hyB : y ∈ C.crossLeft '' (R.rim ×ˢ {b : Ioo (-1 : ℝ) 1 | |(b : ℝ)| < w})
      · obtain ⟨⟨p, b⟩, hpb, rfl⟩ := hyB
        rw [← C.isOpenEmbedding_crossLeft.continuousAt_iff]
        refine C.continuous_crossRight.continuousAt.congr ?_
        filter_upwards [(R.isClopen_rim.isOpen.prod
          (isOpen_lt (by fun_prop) continuous_const)).mem_nhds hpb] with q hq
        exact (hband q.1 hq.1 q.2 hq.2).symm
      · have hy' : y ∈ R.leftPart := hy.resolve_right hyB
        have hr : (y : X) ∉ Subtype.val '' R.rim := fun h => by
          obtain ⟨p, hp, rfl⟩ := R.exists_eq_crossLeft h
          exact hyB (hB p hp)
        refine ContinuousOn.continuousAt ?_ (R.mem_nhds_leftPart hy' hr)
        rw [continuousOn_iff_continuous_domRestrict]
        refine (continuous_subtype_val.comp g.continuous).congr fun z => (hpart z).symm
    · have key : ∀ y ∈ R.leftPart, ∀ p ∈ R.rim, ∀ b : Ioo (-1 : ℝ) 1, |(b : ℝ)| < w →
          pair y = pair (C.crossLeft (p, b)) → y = C.crossLeft (p, b) := by
        intro y hy p hp b hb e
        rw [hband p hp b hb, hpart ⟨y, hy⟩] at e
        have hb0 : 0 ≤ (b : ℝ) :=
          (R.crossRight_mem_iff p hp b (hb.trans_le hwR)).1 (e ▸ (g ⟨y, hy⟩).2)
        have hm := (R.crossLeft_mem_iff p hp b (hb.trans_le hwR)).2 hb0
        exact congrArg Subtype.val (g.injective (a₂ := ⟨_, hm⟩)
          (Subtype.ext (e.trans (hg p hp b hm (hb.trans_le hwδ)).symm)))
      rintro y (hy | ⟨⟨p, b⟩, ⟨hp, hb⟩, rfl⟩) y' (hy' | ⟨⟨p', b'⟩, ⟨hp', hb'⟩, rfl⟩) e
      · rw [hpart ⟨y, hy⟩, hpart ⟨y', hy'⟩] at e
        exact congrArg Subtype.val (g.injective (Subtype.ext e))
      · exact key y hy p' hp' b' hb' e
      · exact (key y' hy' p hp b hb e.symm).symm
      · rw [hband p hp b hb, hband p' hp' b' hb'] at e
        rw [C.injective_crossRight e]
    · intro y hy
      have hy' : y ∈ R.leftPart := R.isCompact_leftPart.isClosed.frontier_subset hy
      by_cases hr : (y : X) ∈ Subtype.val '' R.rim
      · obtain ⟨p, hp, rfl⟩ := R.exists_eq_crossLeft hr
        exact mem_image_of_mem _ ⟨hp, rfl⟩
      · exact absurd (mem_interior_iff_mem_nhds.2 (R.mem_nhds_leftPart hy' hr)) hy.2
    · intro y hy y' hy' e
      rw [hpart ⟨y, hy⟩] at e
      obtain ⟨p, hp, rfl⟩ := hrim ⟨y, hy⟩
        (R.inter_parts.subset ⟨⟨y', hy', e.symm⟩, mem_image_of_mem _ (g ⟨y, hy⟩).2⟩)
      exact mem_image_of_mem _ ⟨hp, rfl⟩
  have hmaps : MapsTo C.leftLine P.region (closure R.inner) := by
    rintro ⟨y, t⟩ ⟨ht0, htd⟩
    have hy : y ∈ R.leftPart := hPp ▸ P.mem_part_of_mem_region ⟨ht0, htd⟩
    have ht : t ≤ w / 2 := hPw ▸ htd.trans (P.depth_mem_Icc y).2
    have hwε : w ≤ ε := min_le_right _ _
    show C.left (y, halfClamp t) ∈ closure R.inner
    simp only at ht0
    by_cases hb : y ∈ R.band
    · obtain ⟨⟨p, b⟩, ⟨hp, hb⟩, rfl⟩ := hb
      replace hb : |(b : ℝ)| < R.width := hb
      have hb0 := (R.crossLeft_mem_iff p hp b hb).1 hy
      rw [C.left_crossLeft, show b = halfClamp (b : ℝ) from
        Subtype.ext (halfClamp_of_abs_le (hb.le.trans R.width_le)).symm]
      exact R.tube_mem_closure hp ht0 hb0 (by linarith) ((le_abs_self _).trans_lt hb)
    · rcases ht0.lt_or_eq with ht0 | rfl
      · exact subset_closure (hline y hy hb t ht0 (by linarith))
      · rw [halfClamp_zero, C.left_zero]
        exact R.leftPart_subset (mem_image_of_mem _ hy)
  refine ⟨P, hPr, hPp, fun y => hPpair ▸ hpart y, hmaps, fun y _ hd => ?_, fun y hy hd => ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hd] with t ht
    exact hmaps (show (y, t) ∈ P.region from ⟨ht.1.le, ht.2.le⟩)
  · rw [hPp] at hy
    have hr : ((g ⟨y, hy⟩ : (T ∩ O : Set X)) : X) ∉ Subtype.val '' R.rim := fun h => by
      obtain ⟨p, hp, e⟩ := hrim ⟨y, hy⟩ h
      rw [show y = _ from e, P.depth_crossLeft (hPr ▸ hp)
        (show |(0 : ℝ)| < P.width by simp [P.width_pos])] at hd
      simp at hd
      linarith [P.width_pos]
    rw [show P.pair y = g ⟨y, hy⟩ from hPpair ▸ hpart ⟨y, hy⟩]
    have hlim : Tendsto (fun t : ℝ => ((g ⟨y, hy⟩ : (T ∩ O : Set X)), halfClamp t)) (𝓝[>] 0)
        (𝓝 ((g ⟨y, hy⟩ : (T ∩ O : Set X)), ⟨0, by simp⟩)) := by
      rw [← halfClamp_zero]
      exact ((continuous_const.prodMk continuous_halfClamp).tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [hlim.eventually (R.right_mem_iff _ (g ⟨y, hy⟩).2 hr),
      Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht htI
    exact subset_closure (ht.2 (by
      rw [halfClamp_of_abs_le (by rw [abs_of_pos htI.1]; exact htI.2.le)]; exact htI.1))

end Crossing.PieceRegion

end Canon

end

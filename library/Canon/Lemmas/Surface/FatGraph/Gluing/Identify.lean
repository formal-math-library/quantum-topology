/-
The glued surface off its punctures is the thickening of the blown up fat graph.
-/
import Canon.Lemmas.Surface.FatGraph.Gluing.FoldSpace
import Canon.Lemmas.Surface.FatGraph.Gluing.GluedPunctures
import Canon.Lemmas.Surface.FatGraph.Gluing.Tubes
import Canon.Lemmas.Surface.FatGraph.Gluing.Unfold
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The identification

The folded map of the glued surface is at infinity exactly at the punctures, it takes every other
value once, as the unfolding shows, and it takes them all.  So it is a homeomorphism from the
surface off the punctures to the thickening.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.FatGraph.FatMap.Folding.exists_identification`.
-/

noncomputable section

open Set Filter OnePoint
open scoped Topology Classical

namespace Surface

namespace Contour

variable {D : Type} [Finite D] {π : Equiv.Perm D} {ℓ : D → ℝ} {c : Contour π ℓ}

/-- A chief point over a zero is a zero of the profile. -/
theorem Tips.profile_eq_zero (T : c.Tips) {d : D} {U : ℝ}
    (hU : Tips.IsChief c d U) (h0 : c.height d (c.profilePos d U) = 0) : T.profile d U = 0 := by
  by_cases ht : T.InTip d U
  · exfalso
    set e := (π ^ blockIndex U) d
    set v := U - 2 * blockIndex U
    rw [Tips.IsChief] at hU
    change c.collapse e ≤ |v| at hU
    rw [Tips.InTip, Tips.lift] at ht
    split_ifs at ht with hp
    · rw [lt_max_iff, or_iff_right (lt_irrefl 0), sub_pos, div_lt_one T.radius_pos] at ht
      have h1 : c.height e (c.cornerShift e v) = 0 := by rw [c.height_zpow]; exact h0
      rw [T.tent e hp _ ht.le] at h1
      have h2 := c.height_nonneg e T.radius
      rw [T.tent e hp _ (abs_of_pos T.radius_pos).le, abs_of_pos T.radius_pos] at h2
      linarith [ht]
    · rw [lt_max_iff, or_iff_right (lt_irrefl 0)] at ht
      rw [collapse, if_neg hp] at hU
      linarith
  · exact (T.profile_of_not_inTip ht).trans h0

end Contour

namespace FatGraph

namespace FatMap

namespace Folding

open Rectangles

variable {G : FatGraph} {g : FatMap G G} {R : g.Folding}

namespace Frame

variable {F : R.Frame} {tube : G.Dart → ℝ × ℝ → OnePoint G.blowUp.Thickening}
  (hT : F.IsStemTubes tube)

include hT

theorem slide_infty : ArcCollapse.slide tube 1 (∞ : OnePoint G.blowUp.Thickening) = ∞ :=
  ArcCollapse.slide_of_notMem (fun i ⟨p, hp, h⟩ =>
    hp.2.1.ne' (hT.eq_infty i p (ArcCollapse.inner_subset_box hp) h)) 1

/-- What goes to infinity is at infinity or on a stem whose base is there. -/
theorem eq_infty_or {z : OnePoint G.blowUp.Thickening}
    (h : ArcCollapse.slide tube 1 z = ∞) : z = ∞ ∨ ∃ i, z ∈ F.stemSet i ∧ F.stemBase i = ∞ := by
  rcases (hT.isTubes.slide_one_eq_iff).1 (h.trans (slide_infty hT).symm) with
    e | ⟨i, j, a, ha, b, hb, e1, e2, e3⟩
  · exact .inl e
  · refine .inr ⟨i, hT.arc_eq i ▸ e1 ▸ mem_image_of_mem _ ⟨rfl, ha⟩, ?_⟩
    obtain rfl : b = 0 := hT.eq_infty j (0, b) ⟨⟨by norm_num, by norm_num⟩, hb.1,
      hb.2.trans one_le_two⟩ e2.symm
    rw [← hT.base_eq, e3, e2]

omit hT in
/-- A base is at infinity only at a zero of the boundary cycle. -/
theorem height_of_stemBase_eq_infty {i : G.Dart} (h : F.stemBase i = ∞) :
    R.along.height i 0 = 0 := by
  unfold stemBase at h
  split_ifs at h with hv
  · exfalso
    obtain ⟨h1, h2⟩ := (vertexBand_eq_infty_iff
      (div_nonneg (F.crossTips.foot_nonneg i) (F.level_pos i).le)).1 h
    have h3 := (div_eq_zero_iff.1 h1).resolve_right (F.level_pos i).ne'
    rw [Contour.Tips.foot, if_neg (not_isPeak_of_vertexBase hv)] at h3
    exact R.corner_ne_zero i h2 h3
  · have h1 := (cycleBand_eq_infty_iff
      (div_nonneg (F.alongTips.foot_nonneg i) (F.level_pos i).le)).1 h
    have h3 := (div_eq_zero_iff.1 h1).resolve_right (F.level_pos i).ne'
    rwa [Contour.Tips.foot, if_neg (show ¬ R.along.IsPeak i from hv)] at h3

omit hT in
/-- The unfolding takes a stem to its corner. -/
theorem unfold_stem {φ : G.blowUp.Thickening → R.panels.Space}
    (hc : ∀ d U s, F.alongTips.profile d U ≤ s → s ≤ F.level → ∀ z : G.blowUp.Thickening,
      F.cycleVal d U s = ↑z →
        φ z = R.cycleLinePt d U (Collar.share (F.alongTips.profile d) F.level U s))
    (hv : ∀ d U s, F.crossTips.profile d U ≤ s → s ≤ F.level → ∀ z : G.blowUp.Thickening,
      F.vertexVal d U s = ↑z →
        φ z = R.vertexLinePt d U (Collar.share (F.crossTips.profile d) F.level U s))
    {i : G.Dart} {w : G.blowUp.Thickening} (hw : ↑w ∈ F.stemSet i) :
    φ w = R.spot (i, 0, 0) := by
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hm : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) (1 / 2) → u ∈ Icc (-1 : ℝ) 1 := fun {u} hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rcases hw with ⟨s, hs, e⟩ | ⟨s, hs, e⟩
  · rcases le_or_gt F.alongTips.top s with h | h
    · have hl := Collar.share_mem (F.along_profile_lt i 0)
        (by rw [F.alongTips.profile_zero]; exact h) hs.2
      rw [hc i 0 s (by rw [F.alongTips.profile_zero]; exact h) hs.2 w e]
      have := R.cycleLinePt_eq (d := i) (k := 0) (hm ⟨le_rfl, by norm_num⟩) hl.2
      simp only [Int.cast_zero, mul_zero, zero_add, zpow_zero, Equiv.Perm.one_apply] at this
      rw [this, spot_cyclePlace_corner R (hm ⟨le_rfl, by norm_num⟩) hl (.inl rfl)]
    · obtain ⟨v, hv1, hp, -, hx, -, -⟩ :=
        Contour.Tips.exists_room R.len_pos F.along_lt (e := i) ⟨hs.1, h.le⟩
      have hv2 : v ∈ Icc (0 : ℝ) (1 / 2) := ⟨hv1.1, hv1.2.trans (R.along.collapse_mem i).2⟩
      rw [hc i v s hp.le hs.2 w ((F.cycleVal_congr
        (hx.trans (Contour.Tips.coneX_stem R.len_pos i hs).symm)).trans e),
        show Collar.share (F.alongTips.profile i) F.level v s = 0 by rw [← hp, Collar.share_self]]
      have := R.cycleLinePt_eq (d := i) (k := 0) (hm hv2) hz.2
      simp only [Int.cast_zero, mul_zero, zero_add, zpow_zero, Equiv.Perm.one_apply] at this
      rw [this, spot_cyclePlace_corner R (hm hv2) hz
        (.inr ⟨rfl, (abs_of_nonneg hv1.1).trans_le hv1.2⟩)]
  · rcases le_or_gt F.crossTips.top s with h | h
    · have hl := Collar.share_mem (F.cross_profile_lt i 0)
        (by rw [F.crossTips.profile_zero]; exact h) hs.2
      rw [hv i 0 s (by rw [F.crossTips.profile_zero]; exact h) hs.2 w e]
      have := R.vertexLinePt_eq (d := i) (k := 0) (hm ⟨le_rfl, by norm_num⟩) hl
      simp only [Int.cast_zero, mul_zero, zero_add, zpow_zero, Equiv.Perm.one_apply] at this
      rw [this, spot_vertexPlace_corner R (hm ⟨le_rfl, by norm_num⟩) hl (.inl rfl)]
    · obtain ⟨v, hv1, hp, -, hx, -, -⟩ :=
        Contour.Tips.exists_room R.wid_pos F.cross_lt (e := i) ⟨hs.1, h.le⟩
      have hv2 : v ∈ Icc (0 : ℝ) (1 / 2) := ⟨hv1.1, hv1.2.trans (R.cross.collapse_mem i).2⟩
      rw [hv i v s hp.le hs.2 w ((F.vertexVal_congr
        (hx.trans (Contour.Tips.coneX_stem R.wid_pos i hs).symm)).trans e),
        show Collar.share (F.crossTips.profile i) F.level v s = 0 by rw [← hp, Collar.share_self]]
      have := R.vertexLinePt_eq (d := i) (k := 0) (hm hv2) hz
      simp only [Int.cast_zero, mul_zero, zero_add, zpow_zero, Equiv.Perm.one_apply] at this
      rw [this, spot_vertexPlace_corner R (hm hv2) hz
        (.inr ⟨rfl, (abs_of_nonneg hv1.1).trans_le hv1.2⟩)]

/-- Off the bottoms at infinity a point has a lift which unfolds to it. -/
theorem exists_lift_eq {φ : G.blowUp.Thickening → R.panels.Space}
    (hc : ∀ d U s, F.alongTips.profile d U ≤ s → s ≤ F.level → ∀ z : G.blowUp.Thickening,
      F.cycleVal d U s = ↑z →
        φ z = R.cycleLinePt d U (Collar.share (F.alongTips.profile d) F.level U s))
    (hv : ∀ d U s, F.crossTips.profile d U ≤ s → s ≤ F.level → ∀ z : G.blowUp.Thickening,
      F.vertexVal d U s = ↑z →
        φ z = R.vertexLinePt d U (Collar.share (F.crossTips.profile d) F.level U s))
    (x : R.panels.Space) :
    x ∈ R.punctures ∨ ∃ w : G.blowUp.Thickening,
      ArcCollapse.slide tube 1 (↑w) = F.foldMap tube x ∧ φ w = x := by
  obtain ⟨e, v, -, l, hl, rfl | rfl⟩ := R.exists_linePt x
  · set δ := F.alongTips.profile e
    have hlt := F.along_profile_lt e v
    have hs := lerp_mem hlt.le hl
    by_cases hinf : F.cycleLift e v l = ∞
    · left
      have hδ0 := (F.isHeight_along e).nonneg v
      have h1 := (cycleBand_eq_infty_iff
        (div_nonneg (hδ0.trans hs.1) (F.level_pos e).le)).1 hinf
      have h2 := (div_eq_zero_iff.1 h1).resolve_right (F.level_pos e).ne'
      have h3 : δ v = 0 := le_antisymm (hs.1.trans_eq h2) hδ0
      obtain rfl : l = 0 := by
        have : l * (F.level - δ v) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right (sub_pos.2 hlt).ne'
      obtain ⟨a, ha⟩ := Contour.exists_arc_liesAt (π := G.nextPerm) R.len_pos e
        (R.along.profilePos e v)
      have a2 := ha.choose_spec.choose_spec.2.1
      rw [R.cycleLinePt_zero e v ha, R.spot_of_inRect (R.inRect_longPt a2)]
      refine mem_punctures_of (R.inRect_longPt a2) (.inl ⟨a, a2, ?_, rfl⟩)
        (by rw [R.unzee_point]; exact .refl _)
      rw [ha.height_eq R.along]
      exact le_antisymm ((F.alongTips.height_le_profile e v).trans_eq h3)
          (R.along.height_nonneg _ _)
    · right
      obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hinf
      refine ⟨w, by rw [foldMap_cycleLinePt hT e v hl, hw], ?_⟩
      rw [hc e v _ hs.1 hs.2 w hw.symm, Collar.share_lerp hlt]
  · set δ := F.crossTips.profile e
    have hlt := F.cross_profile_lt e v
    have hs := lerp_mem hlt.le hl
    by_cases hinf : F.vertexLift e v l = ∞
    · left
      have hδ0 := (F.isHeight_cross e).nonneg v
      obtain ⟨h1, hm⟩ := (vertexBand_eq_infty_iff
        (div_nonneg (hδ0.trans hs.1) (F.level_pos e).le)).1 hinf
      have h2 := (div_eq_zero_iff.1 h1).resolve_right (F.level_pos e).ne'
      have h3 : δ v = 0 := le_antisymm (hs.1.trans_eq h2) hδ0
      obtain rfl : l = 0 := by
        have : l * (F.level - δ v) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right (sub_pos.2 hlt).ne'
      obtain ⟨a, ha⟩ := Contour.exists_arc_liesAt (π := G.σ) R.wid_pos e
        (R.cross.profilePos e v)
      have a2 := ha.choose_spec.choose_spec.2.1
      obtain ⟨n, -, hn, -, -⟩ := id ha
      have hma : a.1 ∈ G.marked :=
        (SameVertex.mem_marked (a := e) ⟨n, by rw [zpow_natCast, hn]⟩).1 hm
      rw [R.vertexLinePt_zero e v ha, R.spot_of_inRect (R.inRect_shortPt a2)]
      refine mem_punctures_of (R.inRect_shortPt a2) (.inr ⟨a, hma, a2, ?_, rfl⟩)
        (by rw [R.unzee_point]; exact .refl _)
      rw [ha.height_eq R.cross]
      exact le_antisymm ((F.crossTips.height_le_profile e v).trans_eq h3)
          (R.cross.height_nonneg _ _)
    · right
      obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hinf
      refine ⟨w, by rw [foldMap_vertexLinePt hT e v hl, hw], ?_⟩
      rw [hv e v _ hs.1 hs.2 w hw.symm, Collar.share_lerp hlt]

/-- **Infinity is at the punctures.** -/
theorem foldMap_eq_infty_iff (x : R.panels.Space) :
    F.foldMap tube x = ∞ ↔ x ∈ R.punctures := by
  constructor
  · intro hx
    obtain ⟨φ, hc, hv⟩ := F.exists_unfold
    rcases exists_lift_eq hT hc hv x with h | ⟨w, hw, rfl⟩
    · exact h
    rcases eq_infty_or hT (hw.trans hx) with h | ⟨i, hi, hb⟩
    · exact absurd h (coe_ne_infty w)
    have h0 : (0 : ℝ) ∈ Icc 0 (R.len i) := ⟨le_rfl, (R.len_pos i).le⟩
    rw [unfold_stem hc hv hi, show R.spot (i, 0, 0) = R.spot (longPt (i, 0)) from rfl,
      R.spot_of_inRect (R.inRect_longPt (p := (i, 0)) h0)]
    exact mem_punctures_of (R.inRect_longPt (p := (i, 0)) h0)
      (.inl ⟨(i, 0), h0, height_of_stemBase_eq_infty hb, rfl⟩)
      (by rw [R.unzee_point]; exact .refl _)
  · rintro ⟨p, rfl, hp⟩
    rw [foldMap_pt hT]
    rcases hp with ⟨⟨d, t⟩, ht, h0, hq⟩ | ⟨⟨d, t⟩, hm, ht, h0, hq⟩ <;> rw [hq]
    · obtain ⟨U, hU, hUt, hUv⟩ := exists_chief_long hT d ht
      rw [hUv, cycleLift, zero_mul, add_zero,
        F.alongTips.profile_eq_zero hU (by rw [hUt]; exact h0)]
      rw [show F.cycleVal d U 0 = ∞ from (cycleBand_eq_infty_iff (zero_div F.level).ge).2
        (zero_div _), slide_infty hT]
    · obtain ⟨U, hU, hUt, hUv⟩ := exists_chief_short hT d ht
      rw [hUv, vertexLift, zero_mul, add_zero,
        F.crossTips.profile_eq_zero hU (by rw [hUt]; exact h0)]
      rw [show F.vertexVal d U 0 = ∞ from (vertexBand_eq_infty_iff (zero_div F.level).ge).2
        ⟨zero_div _, hm⟩, slide_infty hT]

/-- Off infinity the folded map is one to one. -/
theorem foldMap_inj {x y : R.panels.Space} (h : F.foldMap tube x = F.foldMap tube y)
    (hx : F.foldMap tube x ≠ ∞) : x = y := by
  obtain ⟨φ, hc, hv⟩ := F.exists_unfold
  have hxp := mt (foldMap_eq_infty_iff hT x).2 hx
  have hyp := mt (foldMap_eq_infty_iff hT y).2 (h ▸ hx)
  obtain ⟨w, hw, rfl⟩ := (exists_lift_eq hT hc hv x).resolve_left hxp
  obtain ⟨w', hw', rfl⟩ := (exists_lift_eq hT hc hv y).resolve_left hyp
  rcases hT.isTubes.slide_one_eq_iff.1 ((hw.trans h).trans hw'.symm) with
    e | ⟨i, j, a, ha, b, hb, e1, e2, e3⟩
  · rw [OnePoint.coe_injective e]
  · have hi : ↑w ∈ F.stemSet i := hT.arc_eq i ▸ e1 ▸ mem_image_of_mem _ ⟨rfl, ha⟩
    have hj : ↑w' ∈ F.stemSet j := hT.arc_eq j ▸ e2 ▸ mem_image_of_mem _ ⟨rfl, hb⟩
    have hne : tube i (0, 0) ≠ ∞ := by
      rwa [← hT.isTubes.slide_arc i ha, ← e1, hw]
    obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.1 hne
    have hui : ↑u ∈ F.stemSet i :=
      hT.arc_eq i ▸ hu ▸ mem_image_of_mem _ ⟨rfl, le_rfl, zero_le_one⟩
    have huj : ↑u ∈ F.stemSet j :=
      hT.arc_eq j ▸ (hu.trans e3) ▸ mem_image_of_mem _ ⟨rfl, le_rfl, zero_le_one⟩
    rw [unfold_stem hc hv hi, unfold_stem hc hv hj, ← unfold_stem hc hv hui,
      unfold_stem hc hv huj]

/-- Every point of the thickening is a value. -/
theorem exists_foldMap_eq (z : G.blowUp.Thickening) :
    ∃ x, F.foldMap tube x = ↑z := by
  obtain ⟨y, hy⟩ := hT.isTubes.surjective_slide (t := 1) (z : OnePoint G.blowUp.Thickening)
  have hne : y ≠ ∞ := fun h => coe_ne_infty z (by rw [← hy, h, slide_infty hT])
  obtain ⟨e, v, -, σ, hσ, h⟩ := (exists_band y).resolve_left hne
  have hpos := F.level_pos e
  rcases h with h | h
  · obtain ⟨u, hu, hθ⟩ := (F.isHeight_along e).exists_back (F.along_profile_lt e) hσ.1 v
    have hs : σ * F.level ≤ F.level := mul_le_of_le_one_left hpos.le hσ.2
    have hl := Collar.share_mem (F.along_profile_lt e u) hu hs
    refine ⟨R.cycleLinePt e u
      (Collar.share (F.alongTips.profile e) F.level u (σ * F.level)), ?_⟩
    rw [foldMap_cycleLinePt hT e u hl, ← hy, ← h, cycleLift, Collar.share,
      div_mul_cancel₀ _ (sub_pos.2 (F.along_profile_lt e u)).ne', add_sub_cancel, cycleVal,
      Collar.coneRead, mul_div_cancel_right₀ _ hpos.ne']
    rcases hθ with rfl | hθ
    · rw [(cycleBand_eq_infty_iff le_rfl).2 rfl, (cycleBand_eq_infty_iff le_rfl).2 rfl]
    · rw [hθ]
  · obtain ⟨u, hu, hθ⟩ := (F.isHeight_cross e).exists_back (F.cross_profile_lt e) hσ.1 v
    have hs : σ * F.level ≤ F.level := mul_le_of_le_one_left hpos.le hσ.2
    have hl := Collar.share_mem (F.cross_profile_lt e u) hu hs
    refine ⟨R.vertexLinePt e u
      (Collar.share (F.crossTips.profile e) F.level u (σ * F.level)), ?_⟩
    rw [foldMap_vertexLinePt hT e u hl, ← hy, ← h, vertexLift, Collar.share,
      div_mul_cancel₀ _ (sub_pos.2 (F.cross_profile_lt e u)).ne', add_sub_cancel, vertexVal,
      Collar.coneRead, mul_div_cancel_right₀ _ hpos.ne']
    rcases hθ with rfl | hθ
    · by_cases hm : e ∈ G.marked
      · rw [(vertexBand_eq_infty_iff le_rfl).2 ⟨rfl, hm⟩,
            (vertexBand_eq_infty_iff le_rfl).2 ⟨rfl, hm⟩]
      · rw [vertexBand_zero_eq hm, vertexBand_zero_eq hm]
    · rw [hθ]

/-- The folded map is a homeomorphism off the punctures. -/
theorem exists_homeomorph [T2Space G.blowUp.Thickening]
    [LocallyCompactSpace G.blowUp.Thickening] :
    ∃ Ψ : ↥(R.puncturesᶜ) ≃ₜ G.blowUp.Thickening,
      ∀ x : ↥(R.puncturesᶜ), (Ψ x : OnePoint G.blowUp.Thickening) = F.foldMap tube x := by
  set χ := F.foldMap tube
  have hχ : Continuous χ := continuous_foldMap hT
  set T : Set (OnePoint G.blowUp.Thickening) := {∞}ᶜ
  have hpre : χ ⁻¹' T = R.puncturesᶜ := by
    ext x
    simp [T, χ, foldMap_eq_infty_iff hT x]
  have hhom : IsHomeomorph (T.restrictPreimage χ) := by
    rw [isHomeomorph_iff_continuous_isClosedMap_bijective]
    refine ⟨hχ.restrictPreimage, hχ.isClosedMap.restrictPreimage T,
      fun x y h => Subtype.ext (foldMap_inj hT (congrArg Subtype.val h) x.2), fun y => ?_⟩
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 y.2
    obtain ⟨x, hx⟩ := exists_foldMap_eq hT z
    exact ⟨⟨x, show χ x ∈ T by rw [show χ x = ↑z from hx]; exact coe_ne_infty z⟩,
        Subtype.ext (hx.trans hz)⟩
  let e := OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph (f := ((↑) :
    G.blowUp.Thickening → OnePoint G.blowUp.Thickening))
  refine ⟨(Homeomorph.setCongr hpre.symm).trans (hhom.homeomorph.trans
    ((Homeomorph.setCongr compl_infty).trans e.symm)), fun x => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply _)

end Frame

/-- **The identification** of the glued surface off its punctures with the thickening, by the
folded map of some frame and tubes. -/
theorem exists_identification (R : g.Folding) [T2Space G.blowUp.Thickening]
    [LocallyCompactSpace G.blowUp.Thickening]
    (hchart : ∀ z : G.blowUp.Thickening,
      ∃ c : OpenPartialHomeomorph G.blowUp.Thickening ℂ, z ∈ c.source) :
    ∃ (F : R.Frame) (tube : G.Dart → ℝ × ℝ → OnePoint G.blowUp.Thickening),
      F.IsStemTubes tube ∧ ∃ Ψ : ↥(R.puncturesᶜ) ≃ₜ G.blowUp.Thickening,
        ∀ x : ↥(R.puncturesᶜ), (Ψ x : OnePoint G.blowUp.Thickening) = F.foldMap tube x := by
  obtain ⟨F⟩ := R.exists_frame
  obtain ⟨tube, h1, h2, h3⟩ := F.exists_tubes hchart
  have hT : F.IsStemTubes tube := ⟨h1, fun e => (h2 e).1, fun e => (h2 e).2, h3⟩
  exact ⟨F, tube, hT, Frame.exists_homeomorph hT⟩

end Folding

end FatMap

end FatGraph

end Surface

end

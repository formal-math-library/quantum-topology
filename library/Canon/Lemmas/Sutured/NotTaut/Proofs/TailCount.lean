/-
The tail of a finger as the domain of a counted bigon.
-/
import Canon.Lemmas.FloerAnalysis.BP.FingerMeasures
import Canon.Lemmas.FloerAnalysis.BP.GeneratorSplit
import Canon.Lemmas.FloerAnalysis.BP.Proofs.BigonClass
import Canon.Lemmas.FloerAnalysis.HS.DomainCorners
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.FloerAnalysis.NICE.PolygonBelow
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.LocalCount
import Canon.Lemmas.Sutured.NotTaut.TailPolygon

/-!
# The tail of a finger as a domain

In a diagram with the picture of a finger let two generators differ at the two ends of the segment
at a level, the first having the upper end.  The part of the finger beyond the level is an
embedded bigon from the first to the second, of index one, and no non-zero non-negative domain
below it has index at most zero: such a domain has a corner at the first level where it is not
zero.

## Main results

* `Sutured.IsFingerPicture.hasNoFlatDomainsBelow_tail`: no flat domain below the tail.
* `Sutured.IsFingerPicture.exists_tail_class`: the class, a polygon domain of index one.
* `Sutured.IsFingerPicture.holdsForGenericPath_odd_tail`: its odd count.
-/

open Set Function Metric Topology Filter
open FloerAnalysis Manifold3 HeegaardFloer SymmetricProductSpace
open FloerAnalysis.NICE HeegaardFloer.ModelDisk
open scoped Manifold ContDiff Real

noncomputable section

namespace Sutured

/-- The tail beyond a level with the segment and the arc of the graph. -/
def closedFingerTail (c : ℝ) : Set ℂ :=
  {z | c ≤ z.re ∧ z.re ≤ fingerProfile z.im}

/-- The tail lies in the closed tail. -/
theorem fingerTail_subset_closed (c : ℝ) : fingerTail c ⊆ closedFingerTail c := fun _ hz =>
  ⟨hz.1.le, hz.2.le⟩

/-- The tail is open. -/
theorem isOpen_fingerTail (c : ℝ) : IsOpen (fingerTail c) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re (contDiff_fingerProfile.continuous.comp Complex.continuous_im))

/-- The tail is the part of the finger between the level and the tip. -/
theorem fingerSlab_two (c : ℝ) : fingerSlab c 2 = fingerTail c := by
  ext z
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
    ⟨⟨h.1, h.2.trans_le ((fingerProfile_le _).trans (by norm_num))⟩, h.2⟩⟩

namespace IsFingerPicture

variable {D : PointedDiagram} {φ : ℂ → D.Surface} {U : Set ℂ} {L : Finset ℝ} {j : Fin D.d}
  (P : IsFingerPicture D φ U L j) {c : ℝ}

include P

/-- The tail as a disc: the left half of the circle goes to the segment, the right to the graph. -/
theorem exists_tail_disc (hc : c ∈ L) :
    ∃ E : ℂ → ℂ, ContinuousOn E (closedBall 0 1) ∧ InjOn E (closedBall 0 1) ∧
      E '' ball 0 1 = fingerTail c ∧ E '' closedBall 0 1 = closedFingerTail c ∧
      closedFingerTail c ⊆ U ∧
      ∀ ζ ∈ sphere (0 : ℂ) 1, (E ζ).im = fingerHeight c * ζ.im ∧
        (0 ≤ ζ.re → (E ζ).re = fingerProfile (E ζ).im) ∧ (ζ.re ≤ 0 → (E ζ).re = c) := by
  obtain ⟨E, hEc, hEi, hop, hcl, hs⟩ := exists_fingerSlab_disc (P.level_mem hc)
    ((P.levels_subset hc).2.trans one_lt_two)
  refine ⟨E, hEc, hEi, hop.trans (fingerSlab_two c), hcl.trans ?_,
    fun z hz => P.mem_dom_of_le (P.levels_subset hc).1 hz.1 hz.2, fun ζ hζ => ?_⟩
  · ext z
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
      ⟨⟨h.1, h.2.trans ((fingerProfile_le _).trans (by norm_num))⟩, h.2⟩⟩
  · obtain ⟨h1, h2, h3⟩ := hs ζ hζ
    refine ⟨h1, fun h => ?_, h3⟩
    rw [h2 h, h1, min_eq_left ((fingerProfile_le _).trans (by norm_num))]

/-- The tail lies in the rectangle. -/
theorem tail_subset_box (hc : c ∈ L) : fingerTail c ⊆ U := fun _ hz =>
  P.mem_dom_of_le (P.levels_subset hc).1 hz.1.le hz.2.le

/-- A point of the rectangle is in the tail of the disc exactly when its coordinate is. -/
theorem mem_image_tail_iff (hc : c ∈ L) {z : ℂ} (hz : z ∈ U) :
    φ z ∈ φ '' fingerTail c ↔ z ∈ fingerTail c :=
  P.isDisc.injOn.mem_image_iff (P.tail_subset_box hc) hz

/-- The indicator of the tail is constant near every point off the circles. -/
theorem eventually_indicator_tail (hc : c ∈ L) :
    ∀ x ∉ circleSet D.lower ∪ circleSet D.upper, ∀ᶠ y in 𝓝 x,
      ((φ '' fingerTail c).indicator 1 y : ℤ) = (φ '' fingerTail c).indicator 1 x := by
  obtain ⟨E, hEc, -, hop, hcl, hbox, -⟩ := P.exists_tail_disc hc
  intro x hx
  by_cases hxt : x ∈ φ '' fingerTail c
  · filter_upwards [(P.isDisc.isOpen_image (isOpen_fingerTail c)
      (P.tail_subset_box hc)).mem_nhds hxt] with y hy
    rw [indicator_of_mem hy, indicator_of_mem hxt, Pi.one_apply, Pi.one_apply]
  · have hxK : x ∉ φ '' closedFingerTail c := by
      rintro ⟨z, hz, rfl⟩
      refine hx ?_
      rw [mem_union, P.mem_lower z (hbox hz), P.mem_upper_iff (hbox hz)]
      rcases hz.1.lt_or_eq with h1 | h1
      · rcases hz.2.lt_or_eq with h2 | h2
        · exact absurd (mem_image_of_mem φ (show z ∈ fingerTail c from ⟨h1, h2⟩)) hxt
        · exact Or.inr h2
      · exact Or.inl (h1 ▸ hc)
    have hK : IsCompact (φ '' closedFingerTail c) :=
      (hcl ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hEc).image_of_continuousOn
        (P.isDisc.contMDiffOn.continuousOn.mono hbox)
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
    rw [indicator_of_notMem fun h => hy (image_mono (fingerTail_subset_closed c) h),
      indicator_of_notMem hxt]

/-- The indicator of the tail is constant on the regions. -/
theorem indicator_tail_eq_on_regions (hc : c ∈ L) :
    ∀ x ∉ circleSet D.lower ∪ circleSet D.upper,
      ∀ y ∈ connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ x,
        ((φ '' fingerTail c).indicator 1 y : ℤ) = (φ '' fingerTail c).indicator 1 x :=
  BP.eq_on_regions (P.eventually_indicator_tail hc)

/-- A point of the tail off the circles lies in the part between two levels. -/
theorem exists_gap_of_mem_tail (hc : c ∈ L) {z : ℂ} (hz : z ∈ fingerTail c)
    (hoff : φ z ∉ circleSet D.lower) : ∃ a b, IsLevelGap L a b ∧ c ≤ a ∧ z ∈ fingerSlab a b := by
  obtain ⟨a, b, g, hca, hab⟩ := exists_levelGap hc hz.1
    (hz.2.trans_le ((fingerProfile_le _).trans (by norm_num)))
    fun h => hoff ((P.mem_lower z (P.tail_subset_box hc hz)).2 h)
  exact ⟨a, b, g, hca, hab, hz.2⟩

/-- **No flat domain below the tail.**  A non-zero function below its indicator has a corner at
the upper end of the first segment beyond which it is not zero. -/
theorem hasNoFlatDomainsBelow_tail (hc : c ∈ L) :
    Cells.HasNoFlatDomainsBelow D ((φ '' fingerTail c).indicator 1) := by
  classical
  refine Cells.hasNoFlatDomainsBelow_of_polygons (fun q hq h => ?_) fun g hrc hle hne => ?_
  · obtain ⟨z, hz, rfl⟩ := mem_of_indicator_ne_zero h
    obtain ⟨a, b, gp, -, hzs⟩ := P.exists_gap_of_mem_tail hc hz fun h => hq (Or.inl h)
    obtain ⟨hcomp, hpol⟩ := P.isPolygonRegion_slab gp
    refine ⟨if b = 2 then 2 else 4, by split_ifs <;> omega, ?_⟩
    rw [show offCurves (range ∘ D.lower) (range ∘ D.upper) =
      univ \ (circleSet D.lower ∪ circleSet D.upper) from compl_eq_univ_sdiff _, hcomp z hzs]
    exact hpol
  · set f : D.Surface → ℤ := (φ '' fingerTail c).indicator 1
    have hzero : ∀ q ∉ circleSet D.lower ∪ circleSet D.upper, q ∉ φ '' fingerTail c → g q = 0 :=
      fun q hq hqt => by
        have := hle q hq
        rw [show f q = 0 from indicator_of_notMem hqt _] at this
        omega
    set A : Finset ℝ := L.filter fun a => c ≤ a ∧ ∃ b, ∃ z ∈ fingerSlab a b,
      IsLevelGap L a b ∧ φ z ∉ circleSet D.lower ∪ circleSet D.upper ∧ g (φ z) ≠ 0
    have hA : A.Nonempty := by
      obtain ⟨q, hq, hgq⟩ := hne
      obtain ⟨z, hz, rfl⟩ := not_not.1 fun h => hgq (hzero q hq h)
      obtain ⟨a, b, gp, hca, hzs⟩ := P.exists_gap_of_mem_tail hc hz fun h => hq (Or.inl h)
      exact ⟨a, Finset.mem_filter.2 ⟨gp.left, hca, b, z, hzs, gp, hq, hgq⟩⟩
    obtain ⟨haL, hca, b, z₀, hz₀, gp, hz₀off, hgz₀⟩ := Finset.mem_filter.1 (A.min'_mem hA)
    set a := A.min' hA
    obtain ⟨Ψ, hΨ, hax, hq⟩ := P.exists_corner haL false
      (N := Complex.re ⁻¹' Iio b) ((isOpen_Iio.preimage Complex.continuous_re).mem_nhds gp.lt)
    refine ⟨_, _, CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax,
      ?_⟩
    choose z hzb hbox hzq hzoff h03 h01 using hq
    simp only [Bool.false_eq_true, if_false] at h01
    have hout : ∀ i, ¬(i = 0 ∨ i = 3) → g (quadrantPoint (CornerChart.onUniv Ψ) i) = 0 :=
      fun i hi => by
        rw [← hzq]
        exact hzero _ (hzoff i) fun h =>
          hi ((h03 i).1 ((P.mem_image_tail_iff hc (hbox i)).1 h).2)
    have h3 : g (quadrantPoint (CornerChart.onUniv Ψ) 3) = 0 := by
      rw [← hzq]
      by_contra h
      have ht := (P.mem_image_tail_iff hc (hbox 3)).1 (not_not.1 fun ht => h (hzero _ (hzoff 3) ht))
      obtain ⟨a', b', gp', hca', hzs'⟩ :=
        P.exists_gap_of_mem_tail hc ht fun h => hzoff 3 (Or.inl h)
      have hle' : a ≤ a' := A.min'_le a'
        (Finset.mem_filter.2 ⟨gp'.left, hca', b', z 3, hzs', gp', hzoff 3, h⟩)
      exact absurd ((h01 3).1 (hle'.trans_lt hzs'.1.1)) (by decide)
    have h0 : g (quadrantPoint (CornerChart.onUniv Ψ) 0) ≠ 0 := by
      rw [← hzq, hrc (φ z₀) hz₀off (φ (z 0)) ?_]
      · exact hgz₀
      · show φ (z 0) ∈ connectedComponentIn _ (φ z₀)
        rw [show (Cells.cellPair D).off = univ \ (circleSet D.lower ∪ circleSet D.upper) from
          compl_eq_univ_sdiff _, (P.isPolygonRegion_slab gp).1 z₀ hz₀]
        exact mem_image_of_mem φ
          ⟨⟨(h01 0).2 (Or.inl rfl), hzb 0⟩, (h03 0).2 (Or.inl rfl)⟩
    simp only [CornerChart.alternatingSum, h3, hout 1 (by decide), hout 2 (by decide)]
    simpa using h0

/-- **The Euler measure of the tail** is one half: squares and one bigon. -/
theorem eulerMeasure_tail (hc : c ∈ L) :
    eulerMeasure (range ∘ D.lower) (range ∘ D.upper) ((φ '' fingerTail c).indicator 1) = 1 / 2 := by
  classical
  set A := L.filter (c ≤ ·)
  have hA : A.Nonempty := ⟨c, Finset.mem_filter.2 ⟨hc, le_rfl⟩⟩
  obtain ⟨hmL, hmc⟩ := Finset.mem_filter.1 (A.max'_mem hA)
  have g₀ : IsLevelGap L (A.max' hA) 2 := ⟨hmL, Or.inl rfl,
    (P.levels_subset hmL).2.trans one_lt_two, fun s hs hI =>
      (A.le_max' s (Finset.mem_filter.2 ⟨hs, hmc.trans hI.1.le⟩)).not_gt hI.1⟩
  have hsub : ∀ a b, c ≤ a → φ '' fingerSlab a b ⊆ φ '' fingerTail c := fun a b h =>
    image_mono fun z hz => ⟨h.trans_lt hz.1.1, hz.2⟩
  refine BP.eulerMeasure_indicator_squares_bigon (B := φ '' fingerSlab (A.max' hA) 2)
    (T := ((A ×ˢ L).filter fun p => IsLevelGap L p.1 p.2).image fun p => φ '' fingerSlab p.1 p.2)
    (by simpa using (P.isPolygonRegion_slab g₀).2) (fun T hT => ?_) fun q hq => ⟨?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hT
    obtain ⟨hp, g⟩ := Finset.mem_filter.1 hp
    have hp2 : p.2 ≠ 2 := by linarith [(P.levels_subset (Finset.mem_product.1 hp).2).2]
    simpa [hp2] using (P.isPolygonRegion_slab g).2
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨a, b, g, hca, hzs⟩ := P.exists_gap_of_mem_tail hc hz fun h => hq (Or.inl h)
    rcases g.right with rfl | hb
    · have : a = A.max' hA := le_antisymm (A.le_max' a (Finset.mem_filter.2 ⟨g.left, hca⟩))
        (not_lt.1 fun h => g.notMem _ hmL ⟨h, (P.levels_subset hmL).2.trans one_lt_two⟩)
      exact Or.inl (this ▸ mem_image_of_mem φ hzs)
    · exact Or.inr ⟨_, Finset.mem_image.2 ⟨(a, b), Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨g.left, hca⟩, hb⟩, g⟩, rfl⟩,
        mem_image_of_mem φ hzs⟩
  · rintro (hq' | ⟨T, hT, hq'⟩)
    · exact hsub _ _ hmc hq'
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hT
      exact hsub _ _ (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).1).2 hq'

/-- A crossing in the closed tail is an end of a segment. -/
theorem exists_end_of_mem_closedTail (hc : c ∈ L) {p : D.Surface}
    (hp : p ∈ φ '' closedFingerTail c) (hA : p ∈ circleSet D.lower) (hB : p ∈ circleSet D.upper) :
    ∃ s ∈ L, c ≤ s ∧ ∃ b, φ (fingerEnd s b) = p := by
  obtain ⟨-, -, -, -, -, hbox, -⟩ := P.exists_tail_disc hc
  obtain ⟨z, hz, rfl⟩ := hp
  have hs := (P.mem_lower z (hbox hz)).1 hA
  have hg := (P.mem_upper_iff (hbox hz)).1 hB
  rcases (fingerProfile_eq_iff (P.level_mem hs)).1 hg.symm with h | h
  · exact ⟨z.re, hs, hz.1, false, congrArg φ (Complex.ext rfl (by simp [fingerEnd, h]))⟩
  · exact ⟨z.re, hs, hz.1, true, congrArg φ (Complex.ext rfl (by simp [fingerEnd, h]))⟩

/-- An end of a segment at or beyond a level lies on the circles and in the closed tail. -/
theorem end_mem {s : ℝ} (hs : s ∈ L) (hcs : c ≤ s) (b : Bool) :
    φ (fingerEnd s b) ∈ circleSet D.lower ∧ φ (fingerEnd s b) ∈ range (D.upper j) ∧
      φ (fingerEnd s b) ∈ φ '' closedFingerTail c := by
  obtain ⟨hbox, hv⟩ := P.fingerEnd_spec hs b
  exact ⟨(P.mem_lower _ hbox).2 hs, (P.mem_upper _ hbox j).2 ⟨rfl, hv.symm⟩,
    mem_image_of_mem φ ⟨hcs, hv.ge⟩⟩

/-- **The quarters of the tail at an end of a segment**: the alternating sum at the ends of its
own segment and the point measures at all ends. -/
theorem measures_end (hc : c ∈ L) {s : ℝ} (hs : s ∈ L) (hcs : c ≤ s) (b : Bool) :
    pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) ((φ '' fingerTail c).indicator 1)
        (φ (fingerEnd s b)) = (if s = c then 1 / 4 else 1 / 2) ∧
      ∃ Ψ : OpenPartialHomeomorph D.Surface ℂ, IsStraightening 1 (φ (fingerEnd s b)) Ψ ∧
        (∀ x ∈ Ψ.source, (x ∈ circleSet D.lower ↔ (Ψ x).im = 0) ∧
          (x ∈ circleSet D.upper ↔ (Ψ x).re = 0)) ∧
        (s = c → CornerChart.alternatingSum ((φ '' fingerTail c).indicator 1)
          (CornerChart.onUniv Ψ) = if b then -1 else 1) := by
  classical
  set f : D.Surface → ℤ := (φ '' fingerTail c).indicator 1
  obtain ⟨Ψ, hΨ, hax, hq⟩ := P.exists_corner hs b
    (N := if s = c then univ else Complex.re ⁻¹' Ioi c) (by
      split_ifs with h
      · exact univ_mem
      · exact (isOpen_Ioi.preimage Complex.continuous_re).mem_nhds
          (lt_of_le_of_ne hcs (Ne.symm h)))
  choose z hzN hbox hzq hzoff h03 h01 using hq
  have hval : ∀ i, f (quadrantPoint (CornerChart.onUniv Ψ) i) =
      if (i = 0 ∨ i = 3) ∧ (s = c → if b then i = 2 ∨ i = 3 else i = 0 ∨ i = 1) then 1 else 0 := by
    intro i
    rw [← hzq]
    simp only [f, indicator_apply, P.mem_image_tail_iff hc (hbox i), Pi.one_apply]
    refine if_congr ?_ rfl rfl
    rw [← h03 i, ← h01 i]
    by_cases hsc : s = c
    · subst hsc
      exact ⟨fun h => ⟨h.2, fun _ => h.1⟩, fun h => ⟨h.2 rfl, h.1⟩⟩
    · refine ⟨fun h => ⟨h.2, fun e => absurd e hsc⟩, fun h => ⟨?_, h.1⟩⟩
      simpa [if_neg hsc] using hzN i
  refine ⟨?_, Ψ, hΨ, hax, fun hsc => ?_⟩
  · rw [BP.pointMeasureAt_eq_of_chart (a := range ∘ D.lower) (b := range ∘ D.upper)
      (P.indicator_tail_eq_on_regions hc)
      (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax)]
    have h4 : ∀ g : ZMod 4 → ℚ, ∑ i, g i = g 0 + g 1 + g 2 + g 3 := fun g => Fin.sum_univ_four g
    rw [h4]
    change ((f _ : ℚ) + (f _ : ℚ) + (f _ : ℚ) + (f _ : ℚ)) / 4 = _
    rw [hval 0, hval 1, hval 2, hval 3]
    by_cases hsc : s = c <;> cases b <;> simp (decide := true) [hsc] <;> norm_num
  · simp only [CornerChart.alternatingSum, hval, hsc]
    cases b <;> simp (decide := true)

/-- Off the closed tail the point measure of its indicator is zero. -/
theorem pointMeasureAt_tail_eq_zero (hc : c ∈ L) {p : D.Surface}
    (hp : p ∈ circleSet D.lower ∩ circleSet D.upper) (hpt : p ∉ φ '' closedFingerTail c) :
    pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) ((φ '' fingerTail c).indicator 1) p = 0 := by
  obtain ⟨E, hEc, -, -, hcl, hbox, -⟩ := P.exists_tail_disc hc
  refine BP.pointMeasureAt_eq_zero D (P.eventually_indicator_tail hc) hp ?_
  have hK : IsCompact (φ '' closedFingerTail c) :=
    (hcl ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hEc).image_of_continuousOn
      (P.isDisc.contMDiffOn.continuousOn.mono hbox)
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hpt] with y hy
  exact indicator_of_notMem (fun h => hy (image_mono (fingerTail_subset_closed c) h)) _

/-- The closure of the tail off the circles is the closed tail. -/
theorem closure_tail_value_one (hc : c ∈ L) :
    closure {q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) |
      ((φ '' fingerTail c).indicator 1 q : ℤ) = 1} = φ '' closedFingerTail c := by
  obtain ⟨E, hEc, -, hop, hcl, hbox, -⟩ := P.exists_tail_disc hc
  have hφ := P.isDisc.contMDiffOn.continuousOn.mono hbox
  have hK : IsCompact (closedFingerTail c) :=
    hcl ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hEc
  have hsub := fingerTail_subset_closed c
  have hmem : ∀ q, ((φ '' fingerTail c).indicator 1 q : ℤ) = 1 → q ∈ φ '' fingerTail c :=
    fun q hq => mem_of_indicator_ne_zero (by rw [hq]; exact one_ne_zero)
  refine subset_antisymm (closure_minimal (fun q hq => image_mono hsub (hmem q hq.2))
    (hK.image_of_continuousOn hφ).isClosed) ?_
  set T := fingerTail c ∩ Complex.re ⁻¹' (L : Set ℝ)ᶜ
  have hTK : closure T ⊆ closedFingerTail c :=
    closure_minimal (inter_subset_left.trans hsub) hK.isClosed
  have hdense : Dense (Complex.re ⁻¹' (L : Set ℝ)ᶜ) :=
    (L.finite_toSet.countable.dense_compl ℝ).preimage Complex.isOpenMap_re
  have htail : fingerTail c ⊆ closure T := hdense.open_subset_closure_inter (isOpen_fingerTail c)
  have hKT : closedFingerTail c ⊆ closure T := by
    rw [← hcl, ← closure_ball (0 : ℂ) one_ne_zero]
    refine (hEc.mono (closure_ball (0 : ℂ) one_ne_zero).le).image_closure.trans ?_
    rw [hop]
    exact closure_minimal htail isClosed_closure
  refine (image_mono hKT).trans ((hφ.mono hTK).image_closure.trans (closure_mono ?_))
  rintro _ ⟨z, ⟨hz, hzL⟩, rfl⟩
  refine ⟨fun h => ?_, by rw [indicator_of_mem (mem_image_of_mem φ hz), Pi.one_apply]⟩
  have hzb := P.tail_subset_box hc hz
  change φ z ∈ circleSet D.lower ∪ circleSet D.upper at h
  rw [mem_union, P.mem_lower z hzb, P.mem_upper_iff hzb] at h
  exact h.elim (fun h => hzL h) fun h => hz.2.ne h

/-- **The bigon of a level.**  Two generators that differ at the two ends of the segment at `c`,
the first having the upper end, are joined by a class of index one whose domain is the tail, an
embedded bigon. -/
theorem exists_tail_class (hc : c ∈ L) {x y : D.Generator} {R : Multiset D.Surface}
    (hx : points x.1 = φ (fingerEnd c false) ::ₘ R)
    (hy : points y.1 = φ (fingerEnd c true) ::ₘ R) :
    (∃ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ ((φ '' fingerTail c).indicator 1) ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1) ∧
      IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1
        ((φ '' fingerTail c).indicator 1) := by
  classical
  set f : D.Surface → ℤ := (φ '' fingerTail c).indicator 1
  set p := φ (fingerEnd c false) with hpdef
  set q := φ (fingerEnd c true) with hqdef
  obtain ⟨E, hEc, hEi, hop, hcl, hbox, hsph⟩ := P.exists_tail_disc hc
  have hinj := P.isDisc.injOn
  have hpq : p ≠ q := fun h => by
    have h' := congrArg Complex.im
      (hinj (P.fingerEnd_spec hc false).1 (P.fingerEnd_spec hc true).1 h)
    simp [fingerEnd] at h'
    linarith [(fingerHeight_spec (P.level_mem hc)).1.1]
  -- the other points of the generators miss the closed tail
  have hR : ∀ r ∈ R, r ∉ φ '' closedFingerTail c := by
    intro r hr hrt
    obtain ⟨k, hk⟩ := BP.mem_iUnion_of_mem_points x.2.1 (by rw [hx]; exact Multiset.mem_cons_of_mem hr)
    obtain ⟨k', hk'⟩ := BP.mem_iUnion_of_mem_points x.2.2 (by rw [hx]; exact Multiset.mem_cons_of_mem hr)
    obtain ⟨s, hs, hcs, b, rfl⟩ := P.exists_end_of_mem_closedTail hc hrt (mem_iUnion.2 ⟨k, hk⟩)
      (mem_iUnion.2 ⟨k', hk'⟩)
    obtain ⟨t, ht, htx⟩ := x.2.2
    -- the generator has one entry on the upper circle
    have key : ∀ {k}, t k ∈ range (D.upper j) → k = j := fun {k} hk => by_contra fun hne =>
      disjoint_left.1 (D.upper_disjoint hne) (ht k) hk
    have hent : ∀ v ∈ points x.1, v ∈ range (D.upper j) → v = t j := fun v hv hvj => by
      obtain ⟨k, rfl⟩ := mem_points_mk.1 (htx ▸ hv)
      rw [key hvj]
    have hp1 : p = t j := hent p (by rw [hx]; exact Multiset.mem_cons_self _ _)
      (P.end_mem hc le_rfl false).2.1
    have hr1 : φ (fingerEnd s b) = t j :=
      hent _ (by rw [hx]; exact Multiset.mem_cons_of_mem hr) (P.end_mem hs hcs b).2.1
    have hone : (points x.1).count (t j) ≤ 1 := by
      rw [← htx, DomainBoundary.count_points_mk]
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      exact (key (k := a) (by rw [(Finset.mem_filter.1 ha).2]; exact ht j)).trans
        (key (k := b) (by rw [(Finset.mem_filter.1 hb).2]; exact ht j)).symm
    rw [hx, ← hp1, Multiset.count_cons_self] at hone
    have := Multiset.count_pos.2 hr
    rw [hr1, ← hp1] at this
    omega
  -- the lower circle of the segment
  have hseg : IsPreconnected (φ '' {z ∈ closedFingerTail c | z.re = c}) := by
    refine IsPreconnected.image ?_ φ (P.isDisc.contMDiffOn.continuousOn.mono
      fun z hz => hbox hz.1)
    refine Convex.isPreconnected ?_
    have : {z ∈ closedFingerTail c | z.re = c} =
        {z : ℂ | z.re = c} ∩ Complex.im ⁻¹' Icc (-fingerHeight c) (fingerHeight c) := by
      ext z
      simp only [closedFingerTail, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Icc, ← abs_le,
        ← (lt_fingerProfile_iff (P.level_mem hc)).2]
      exact ⟨fun h => ⟨h.2, h.2 ▸ h.1.2⟩, fun h => ⟨⟨h.1.ge, h.1 ▸ h.2⟩, h.1⟩⟩
    rw [this]
    exact (convex_hyperplane Complex.reLm.isLinear c).inter
      ((convex_Icc _ _).linear_preimage Complex.imLm)
  obtain ⟨i, hi⟩ := mem_iUnion.1 (P.end_mem hc le_rfl false).1
  have hside : ∀ z ∈ closedFingerTail c, z.re = c → φ z ∈ range (D.lower i) := by
    intro z hz hzc
    have hsub : φ '' {z ∈ closedFingerTail c | z.re = c} ⊆
        range (D.lower i) ∪ ⋃ k ∈ ({k | k ≠ i} : Set (Fin D.d)), range (D.lower k) := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 ((P.mem_lower w (hbox hw.1)).2 (hw.2 ▸ hc))
      by_cases h : k = i
      · exact Or.inl (h ▸ hk)
      · exact Or.inr (mem_biUnion (show k ∈ {k | k ≠ i} from h) hk)
    have hV : IsClosed (⋃ k ∈ ({k | k ≠ i} : Set (Fin D.d)), range (D.lower k)) :=
      (toFinite {k | k ≠ i}).isClosed_biUnion fun k _ =>
        (isCompact_range (D.isCurveFamily_lower.continuous k)).isClosed
    have hdisj : φ '' {z ∈ closedFingerTail c | z.re = c} ∩ (range (D.lower i) ∩
        ⋃ k ∈ ({k | k ≠ i} : Set (Fin D.d)), range (D.lower k)) = ∅ := by
      refine subset_empty_iff.1 fun w hw => ?_
      obtain ⟨k, hk, hwk⟩ := mem_iUnion₂.1 hw.2.2
      exact disjoint_left.1 (D.lower_disjoint (Ne.symm hk)) hw.2.1 hwk
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hseg _ _
      (isCompact_range (D.isCurveFamily_lower.continuous i)).isClosed hV hsub hdisj with h | h
    · exact h ⟨z, ⟨hz, hzc⟩, rfl⟩
    · have hp0 : p ∈ φ '' {z ∈ closedFingerTail c | z.re = c} :=
        ⟨fingerEnd c false, ⟨⟨le_rfl, (P.fingerEnd_spec hc false).2.ge⟩, rfl⟩, rfl⟩
      exact absurd (hdisj.le ⟨hp0, hi, h hp0⟩) (notMem_empty p)
  -- the two arcs of the circle
  have hcp : ∀ t : ℝ, (circlePoint t).re = Real.cos t ∧ (circlePoint t).im = Real.sin t := fun t =>
    ⟨Complex.exp_ofReal_mul_I_re t, Complex.exp_ofReal_mul_I_im t⟩
  have hmemS : ∀ t, circlePoint t ∈ sphere (0 : ℂ) 1 := fun t =>
    mem_sphere_zero_iff_norm.2 (norm_circlePoint t)
  have hleft : ∀ {ζ : ℂ}, ζ ∈ sphere (0 : ℂ) 1 → ζ.re ≤ 0 →
      ζ ∈ arc (π / 2) (3 * π / 2) := fun {ζ} hζ hre => by
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := exists_circlePoint_eq 0 (mem_sphere_zero_iff_norm.1 hζ)
    rw [(hcp t).1] at hre
    refine ⟨t, ⟨not_lt.1 fun h => hre.not_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith, h⟩),
      not_lt.1 fun h => hre.not_gt ?_⟩, rfl⟩
    rw [← Real.cos_sub_two_pi]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hright : ∀ {ζ : ℂ}, ζ ∈ sphere (0 : ℂ) 1 → 0 ≤ ζ.re →
      ζ ∈ arc (3 * π / 2) (π / 2 + 2 * π) := fun {ζ} hζ hre => by
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ :=
      exists_circlePoint_eq (3 * π / 2) (mem_sphere_zero_iff_norm.1 hζ)
    rw [(hcp t).1] at hre
    refine ⟨t, ⟨ht0, not_lt.1 fun h => hre.not_gt ?_⟩, rfl⟩
    rw [← Real.cos_sub_two_pi]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  have harcL : ∀ ζ ∈ arc (π / 2) (3 * π / 2), ζ ∈ sphere (0 : ℂ) 1 ∧ ζ.re ≤ 0 := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hmemS t, (hcp t).1 ▸
      Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])⟩
  have harcR : ∀ ζ ∈ arc (3 * π / 2) (π / 2 + 2 * π), ζ ∈ sphere (0 : ℂ) 1 ∧ 0 ≤ ζ.re := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hmemS t, (hcp t).1 ▸ ?_⟩
    rw [← Real.cos_sub_two_pi]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hE : ∀ ξ ∈ closedBall (0 : ℂ) 1, E ξ ∈ closedFingerTail c := fun ξ hξ =>
    hcl ▸ mem_image_of_mem E hξ
  have hnotop : ∀ ξ ∈ closedBall (0 : ℂ) 1, E ξ ∉ fingerTail c → ξ ∈ sphere (0 : ℂ) 1 :=
    fun ξ hξ h => (mem_closedBall.1 hξ).lt_or_eq.elim
      (fun hlt => absurd (hop ▸ mem_image_of_mem E hlt) h) id
  have he0 : E (circlePoint (π / 2)) = fingerEnd c false := by
    obtain ⟨h1, -, h3⟩ := hsph _ (hmemS (π / 2))
    exact Complex.ext (h3 (by rw [(hcp _).1, Real.cos_pi_div_two]))
      (by rw [h1, (hcp _).2, Real.sin_pi_div_two]; simp [fingerEnd])
  have he1 : E (circlePoint (3 * π / 2)) = fingerEnd c true := by
    obtain ⟨h1, -, h3⟩ := hsph _ (hmemS (3 * π / 2))
    have hcs : Real.cos (3 * π / 2) = 0 ∧ Real.sin (3 * π / 2) = -1 := by
      rw [show 3 * π / 2 = π / 2 + π by ring, Real.cos_add_pi, Real.sin_add_pi]
      simp
    exact Complex.ext (h3 (by rw [(hcp _).1, hcs.1]))
      (by rw [h1, (hcp _).2, hcs.2]; simp [fingerEnd])
  have hclosed : (φ ∘ E) '' closedBall 0 1 = φ '' closedFingerTail c := by rw [image_comp, hcl]
  have hclass := BP.exists_class_of_embedded_bigon D (e := φ ∘ E) (x := x) (y := y)
    (t₀ := π / 2) (t₁ := 3 * π / 2) (R := R)
    ((P.isDisc.contMDiffOn.continuousOn.mono hbox).comp hEc hE)
    ((hinj.mono hbox).comp hEi hE) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (fun r hr => hclosed ▸ hR r hr) (by rw [hx, comp_apply, he0]) (by rw [hy, comp_apply, he1])
    (i := i) (j := j)
    (fun ζ hζ => hside _ (hE ζ (sphere_subset_closedBall (harcL ζ hζ).1))
      ((hsph ζ (harcL ζ hζ).1).2.2 (harcL ζ hζ).2))
    (fun ζ hζ => (P.mem_upper _ (hbox (hE ζ (sphere_subset_closedBall (harcR ζ hζ).1))) j).2
      ⟨rfl, (hsph ζ (harcR ζ hζ).1).2.1 (harcR ζ hζ).2⟩)
    (fun ζ hζ => by
      -- near the segment the other levels are away
      have hU : ∀ᶠ ξ in 𝓝[closedBall 0 1] ζ, (E ξ).re ∉ L.erase c := by
        have hζS := (harcL ζ hζ).1
        refine ((hEc ζ (sphere_subset_closedBall hζS)).tendsto.eventually
          (Complex.continuous_re.continuousAt.preimage_mem_nhds
            ((L.erase c).finite_toSet.isClosed.isOpen_compl.mem_nhds ?_)))
        simp [(hsph ζ hζS).2.2 (harcL ζ hζ).2]
      filter_upwards [hU, self_mem_nhdsWithin] with ξ hξL hξ hlow
      have hre : (E ξ).re = c := by_contra fun hne => hξL (Finset.mem_erase.2
        ⟨hne, (P.mem_lower _ (hbox (hE ξ hξ))).1 (mem_iUnion.2 ⟨i, hlow⟩)⟩)
      have hS := hnotop ξ hξ fun h => h.1.ne' hre
      refine hleft hS (not_lt.1 fun hpos => ?_)
      -- on the right half only the ends are at the level
      obtain ⟨h1, h2, -⟩ := hsph ξ hS
      have hval : fingerProfile (E ξ).im = c := (h2 hpos.le).symm.trans hre
      have habs : |fingerHeight c * ξ.im| = fingerHeight c := by
        rw [← h1]
        rcases (fingerProfile_eq_iff (P.level_mem hc)).1 hval with e | e <;> rw [e] <;>
          simp [abs_of_pos (fingerHeight_spec (P.level_mem hc)).1.1]
      have hh := (fingerHeight_spec (P.level_mem hc)).1.1
      rw [abs_mul, abs_of_pos hh, mul_right_eq_self₀] at habs
      rcases habs with habs | habs
      · have := Complex.sq_norm ξ
        rw [mem_sphere_zero_iff_norm.1 hS, Complex.normSq_apply, ← abs_mul_abs_self ξ.im,
          habs] at this
        nlinarith
      · linarith)
    (fun ζ _ => eventually_nhdsWithin_of_forall fun ξ hξ hup => by
      have hg := ((P.mem_upper _ (hbox (hE ξ hξ)) j).1 hup).2
      have hS := hnotop ξ hξ fun h => h.2.ne hg
      refine hright hS (not_lt.1 fun hneg => ?_)
      -- on the left half only the ends are on the graph
      obtain ⟨h1, -, h3⟩ := hsph ξ hS
      have hval : fingerProfile (E ξ).im = c := hg.symm.trans (h3 hneg.le)
      have habs : |fingerHeight c * ξ.im| = fingerHeight c := by
        rw [← h1]
        rcases (fingerProfile_eq_iff (P.level_mem hc)).1 hval with e | e <;> rw [e] <;>
          simp [abs_of_pos (fingerHeight_spec (P.level_mem hc)).1.1]
      have hh := (fingerHeight_spec (P.level_mem hc)).1.1
      rw [abs_mul, abs_of_pos hh, mul_right_eq_self₀] at habs
      rcases habs with habs | habs
      · have := Complex.sq_norm ξ
        rw [mem_sphere_zero_iff_norm.1 hS, Complex.normSq_apply, ← abs_mul_abs_self ξ.im,
          habs] at this
        nlinarith
      · linarith)
    (f := f) (fun r _ hr => indicator_of_mem (by rwa [image_comp, hop] at hr) _)
    (fun r _ hr => indicator_of_notMem (fun h => hr (hclosed ▸
      image_mono (fingerTail_subset_closed c) h)) _)
  -- the direction is read at the upper end
  have hclassxy : ∃ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f := by
    refine hclass.resolve_right ?_
    rintro ⟨ψ, hψ⟩
    have hmem : p ∈ circleSet D.lower ∩ circleSet D.upper :=
      ⟨(P.end_mem hc le_rfl false).1, mem_iUnion.2 ⟨j, (P.end_mem hc le_rfl false).2.1⟩⟩
    obtain ⟨Ψ', hΨ', hax', halt'⟩ :=
      hψ.hasCorners D.isCurveFamily_lower D.isCurveFamily_upper D.crosses p hmem
    obtain ⟨-, Ψ, hΨ, hax, halt⟩ := P.measures_end hc hc le_rfl false
    rw [CornerChart.alternatingSum_eq_of_isStraightening (P.indicator_tail_eq_on_regions hc)
      one_ne_zero one_ne_zero hΨ' hΨ hax' hax, halt rfl, hx, hy,
      Multiset.count_cons_self, Multiset.count_cons_of_ne hpq,
      Multiset.count_eq_zero_of_notMem fun h => hR p h (P.end_mem hc le_rfl false).2.2] at halt'
    simp at halt'
  obtain ⟨ψ, hψ⟩ := hclassxy
  have hmR : ∀ r ∈ R, pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) f r = 0 := fun r hr => by
    obtain ⟨k, hk⟩ := BP.mem_iUnion_of_mem_points x.2.1 (by rw [hx]; exact Multiset.mem_cons_of_mem hr)
    obtain ⟨k', hk'⟩ := BP.mem_iUnion_of_mem_points x.2.2 (by rw [hx]; exact Multiset.mem_cons_of_mem hr)
    exact P.pointMeasureAt_tail_eq_zero hc ⟨mem_iUnion.2 ⟨k, hk⟩, mem_iUnion.2 ⟨k', hk'⟩⟩ (hR r hr)
  have hsum : (R.map (pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) f)).sum = 0 := by
    rw [Multiset.map_congr rfl hmR]
    simp
  refine ⟨⟨ψ, hψ, ?_⟩, ⟨ψ, hψ⟩, fun r _ => ?_, ?_, ?_, fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses ψ
    have h := D.maslovIndex_eq_measures x y (μ := μ) hμ hψ
    rw [P.eulerMeasure_tail hc, pointMeasure, pointMeasure, hx, hy, Multiset.map_cons,
      Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, hsum,
      (P.measures_end hc hc le_rfl false).1, (P.measures_end hc hc le_rfl true).1,
      if_pos rfl] at h
    obtain rfl : μ = 1 := by
      have : (μ : ℚ) = 1 := h.trans (by norm_num)
      exact_mod_cast this
    exact hμ
  · by_cases h : r ∈ φ '' fingerTail c
    · exact Or.inr (indicator_of_mem h _)
    · exact Or.inl (indicator_of_notMem h _)
  · rw [P.closure_tail_value_one hc, ← hclosed]
    exact BP.nonempty_homeomorph_image (isCompact_closedBall (0 : ℂ) 1)
      ((P.isDisc.contMDiffOn.continuousOn.mono hbox).comp hEc hE) ((hinj.mono hbox).comp hEi hE)
      subset_rfl
  · have hset : {r | IsCrossing (range ∘ D.lower) (range ∘ D.upper) r ∧
        pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) f r = 1 / 4} = {p, q} := by
      ext r
      rw [mem_ofPred_eq, BP.isCrossing_iff, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨hr, hm⟩
        by_cases hrt : r ∈ φ '' closedFingerTail c
        · obtain ⟨s, hs, hcs, b, rfl⟩ := P.exists_end_of_mem_closedTail hc hrt hr.1 hr.2
          rw [(P.measures_end hc hs hcs b).1] at hm
          split_ifs at hm with e
          · subst e
            cases b
            exacts [Or.inl rfl, Or.inr rfl]
          · norm_num at hm
        · rw [P.pointMeasureAt_tail_eq_zero hc hr hrt] at hm
          norm_num at hm
      · rintro (rfl | rfl) <;>
          exact ⟨⟨(P.end_mem hc le_rfl _).1, mem_iUnion.2 ⟨j, (P.end_mem hc le_rfl _).2.1⟩⟩,
            by rw [(P.measures_end hc hc le_rfl _).1, if_pos rfl]⟩
    rw [hset, encard_pair hpq]
    rfl
  · rw [BP.isCrossing_iff] at hr
    by_cases hrt : r ∈ φ '' closedFingerTail c
    · obtain ⟨s, hs, hcs, b, rfl⟩ := P.exists_end_of_mem_closedTail hc hrt hr.1 hr.2
      rw [(P.measures_end hc hs hcs b).1]
      split_ifs <;> norm_num
    · rw [P.pointMeasureAt_tail_eq_zero hc hr hrt]
      norm_num
  · rw [P.closure_tail_value_one hc]
    intro hi
    -- only the two ends of the segment are points in the closed tail, and they lie on the edge
    have hrpq : r = p ∨ r = q := by
      rcases hr with h | h <;> [rw [hx] at h; rw [hy] at h] <;>
        rcases Multiset.mem_cons.1 h with h | h
      exacts [Or.inl h, absurd (interior_subset hi) (hR r h), Or.inr h,
        absurd (interior_subset hi) (hR r h)]
    obtain ⟨b, rfl⟩ : ∃ b, r = φ (fingerEnd c b) := by
      rcases hrpq with h | h
      exacts [⟨false, h⟩, ⟨true, h⟩]
    obtain ⟨hb, hv⟩ := P.fingerEnd_spec hc b
    have hcont : ContinuousAt φ (fingerEnd c b) :=
      P.isDisc.contMDiffOn.continuousOn.continuousAt (P.isDisc.isOpen.mem_nhds hb)
    obtain ⟨_, -, -, hall⟩ := P.exists_corner hc b
      (hcont.preimage_mem_nhds (mem_interior_iff_mem_nhds.1 hi))
    obtain ⟨z, hzK, hzb, -, hoff, h03, -⟩ := hall 1
    obtain ⟨w, hw, hwz⟩ := hzK
    obtain rfl := hinj (hbox hw) hzb hwz
    rcases hw.2.lt_or_eq with h | h
    · exact absurd (h03.1 h) (by decide)
    · exact hoff (Or.inr ((P.mem_upper_iff hzb).2 h))

/-- **The bigon is counted oddly.**  For a generic path the classes of the tail at a level whose
tip holds no basepoint have an odd number of orbits of discs. -/
theorem holdsForGenericPath_odd_tail (A : AnalyticData D) :
    A.HoldsForGenericPath fun J => ∀ c ∈ L, (∀ m, D.w m ∉ φ '' fingerTail c) →
      ∀ (x y : D.Generator) (R : Multiset D.Surface),
      points x.1 = φ (fingerEnd c false) ::ₘ R → points y.1 = φ (fingerEnd c true) ::ₘ R →
      Odd (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
          (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ
            ((φ '' fingerTail c).indicator 1)),
        unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 ψ).ncard := by
  obtain ⟨G, hopen, hdense, hG⟩ := NICE.holdsForGenericPath_odd_of_below A
  refine ⟨G, hopen, hdense, fun J hJ c hc hw x y R hx hy => ?_⟩
  obtain ⟨⟨ψ, hψ, hμ⟩, hpoly⟩ := P.exists_tail_class hc hx hy
  exact hG J hJ x y ψ _ hψ (fun m => indicator_of_notMem (hw m) _) hμ
    (P.hasNoFlatDomainsBelow_tail hc) (Or.inl hpoly)

end IsFingerPicture

end Sutured

end

import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.GridWalls

/-!
# The map onto the strict outer side of a system of walls

For a small number `c₁` the space outside the inner cylinders is mapped continuously to the points
of positive level, the points whose two terms are at most `c₁` being fixed: the retractions of
the shells bring the wall terms down to one, the bands move the points of larger term out to the
round cylinder of term `c₁`, and the first coordinate is clamped.

## Main results

* `Canon.Smoothing.exists_outwardMap`
-/

noncomputable section

open Set Function Filter Topology

namespace Canon.Smoothing

attribute [-simp] Cone.planeProj_apply Cone.join_apply

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Strictly between its extreme values the step determines its argument. -/
theorem le_of_ramp_le {s t : ℝ} (h0 : 0 < s) (h2 : s < 2) (h : ramp t ≤ ramp s) : t ≤ s := by
  by_contra hts
  have hm : min t 2 ≤ t := min_le_left _ _
  have hlt : ramp s < ramp (min t 2) := mul_lt_mul_of_pos_left (smoothTransition_strictMonoOn
    ⟨by linarith, by linarith⟩
    ⟨by linarith [lt_min (not_le.1 hts) h2], by linarith [min_le_right t 2]⟩
    (by linarith [lt_min (not_le.1 hts) h2])) two_pos
  linarith [monotone_ramp hm]

theorem eq_of_ramp_eq {s t : ℝ} (h0 : 0 < s) (h2 : s < 2) (h : ramp t = ramp s) : t = s := by
  refine le_antisymm (le_of_ramp_le h0 h2 h.le) ?_
  have h' : ramp s ∈ Ioo (0 : ℝ) 2 := by
    have hs := smoothTransition_strictMonoOn (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
      (show s / 2 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩) (by linarith)
    have hs' := smoothTransition_strictMonoOn (show s / 2 ∈ Icc (0 : ℝ) 1 from
      ⟨by linarith, by linarith⟩) (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) (by linarith)
    rw [Real.smoothTransition.zero] at hs
    rw [Real.smoothTransition.one] at hs'
    exact ⟨mul_pos two_pos hs, by rw [ramp]; linarith⟩
  refine le_of_ramp_le ?_ ?_ h.ge
  · exact not_le.1 fun ht => h'.1.ne' (by rw [← h, ramp_of_nonpos ht])
  · exact not_le.1 fun ht => h'.2.ne (by rw [← h, ramp_of_two_le ht])

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N]

namespace CellWall

variable {e : E3 → N} (W : CellWall e)

/-- The band point with a given image. -/
def bandPoint : E3 → E3 :=
  invFunOn W.chart (wallBand W.width)

theorem bandPoint_chart {y : E3} (hy : y ∈ wallBand W.width) : W.bandPoint (W.chart y) = y := by
  have hinj : InjOn W.chart (wallBand W.width) := fun a ha b hb h =>
    congrArg Subtype.val (W.isOpenEmbedding_chart.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)
  exact hinj.leftInvOn_invFunOn hy

theorem continuousAt_bandPoint {y : E3} (hy : y ∈ wallBand W.width) :
    ContinuousAt W.bandPoint (W.chart y) := by
  have hmap := W.isOpenEmbedding_chart.map_nhds_eq ⟨y, hy⟩
  rw [ContinuousAt, W.bandPoint_chart hy, show W.chart y =
    (wallBand W.width).domRestrict W.chart ⟨y, hy⟩ from rfl, ← hmap, tendsto_map'_iff]
  exact (continuous_subtype_val.tendsto (⟨y, hy⟩ : wallBand W.width)).congr fun z =>
    (W.bandPoint_chart z.2).symm

/-- A point of the band moved radially to the given radius, seen through the chart. -/
def moveOut (ρ : ℝ) (x : E3) : E3 :=
  W.chart (shellPoint (W.bandPoint x 0) ρ (shellAngle (W.bandPoint x)))

theorem moveOut_mem {ρ : ℝ} (hρ : |ρ - 3 / 2| < W.width) (x : E3) :
    W.moveOut ρ x ∈ shellCylinder ∧ W.term (W.moveOut ρ x) = wallTerm W.width ρ := by
  have hρ0 : 0 ≤ ρ := by linarith [(abs_lt.1 hρ).1, W.width_le]
  have hr := cylinderRadius_shellPoint hρ0 (W.bandPoint x 0) (shellAngle (W.bandPoint x))
  have hb : shellPoint (W.bandPoint x 0) ρ (shellAngle (W.bandPoint x)) ∈ wallBand W.width := by
    show |cylinderRadius _ - 3 / 2| < W.width
    rwa [hr]
  exact ⟨W.mapsTo_chart hb, by rw [moveOut, W.term_chart _ hb, hr]⟩

theorem continuousAt_moveOut {ρ : ℝ} (hρ : |ρ - 3 / 2| < W.width) {y : E3}
    (hy : y ∈ wallBand W.width) : ContinuousAt (W.moveOut ρ) (W.chart y) := by
  have hρ0 : 0 ≤ ρ := by linarith [(abs_lt.1 hρ).1, W.width_le]
  have hchart : ContinuousOn W.chart (wallBand W.width) :=
    continuousOn_iff_continuous_domRestrict.2 W.isOpenEmbedding_chart.continuous
  have hy0 : 0 < cylinderRadius y := by
    linarith [(abs_lt.1 (show |cylinderRadius y - 3 / 2| < W.width from hy)).1, W.width_le]
  have hin : ContinuousAt (fun z : E3 => shellPoint (z 0) ρ (shellAngle z)) y :=
    continuous_shellPoint.continuousAt.comp
      ((PiLp.continuous_apply 2 _ 0).continuousAt.prodMk (continuousAt_const.prodMk
        (continuousOn_shellAngle.continuousAt
          ((isOpen_lt continuous_const continuous_cylinderRadius).mem_nhds hy0))))
  have hb : shellPoint (y 0) ρ (shellAngle y) ∈ wallBand W.width := by
    show |cylinderRadius _ - 3 / 2| < W.width
    rwa [cylinderRadius_shellPoint hρ0]
  have h2 : ContinuousAt (fun z : E3 => W.chart (shellPoint (z 0) ρ (shellAngle z))) y :=
    ContinuousAt.comp (f := fun z : E3 => shellPoint (z 0) ρ (shellAngle z))
      (hchart.continuousAt ((isOpen_wallBand _).mem_nhds hb)) hin
  exact ContinuousAt.comp_of_eq (f := W.bandPoint)
    (g := fun z : E3 => W.chart (shellPoint (z 0) ρ (shellAngle z))) h2
    (W.continuousAt_bandPoint hy) (W.bandPoint_chart hy)

/-- At the term of the given radius moving out does nothing. -/
theorem moveOut_eq_self {σ : ℝ} (h0 : 0 < σ) (h2 : σ < 2) {x : E3} (hx : W.term x = ramp σ)
    (hin : ramp σ ∈ Ioo (0 : ℝ) 2) :
    W.moveOut (3 / 2 + W.width * (1 - σ)) x = x := by
  obtain ⟨y, hy, rfl⟩ := W.term_mem_image x (hx.symm ▸ hin)
  rw [W.term_chart y hy] at hx
  have hr : cylinderRadius y = 3 / 2 + W.width * (1 - σ) := by
    have := eq_of_ramp_eq h0 h2 hx
    have hw := W.width_pos.ne'
    field_simp at this ⊢
    linarith
  have hy0 : 0 < cylinderRadius y := by
    linarith [(abs_lt.1 (show |cylinderRadius y - 3 / 2| < W.width from hy)).1, W.width_le]
  rw [moveOut, W.bandPoint_chart hy, ← hr, shellPoint_coords hy0]

end CellWall

variable {ι : Type*} {c : ι → E2} (hc : Pairwise fun i j => 5 ≤ ‖c i - c j‖) {e : ι → E3 → N}
  (W : ∀ i, CellWall (e i))

include hc in
/-- The chart pulls the term back to the round one. -/
theorem gridTerm_gridChart {x : E3} (hx : x ∈ gridDomain c W) :
    gridTerm c W (gridChart c W x) = roundTerm c W x := by
  rcases hx with h | ⟨i, h⟩
  · rw [gridChart_end hc W h.le, gridTerm_eq_roundTerm_end hc W (by linarith)]
  · rw [gridChart_band hc W h, gridTerm_of_near hc W (i := i)
      (by rw [add_sub_cancel_right]; linarith [((W i).mapsTo_chart h).2]), add_sub_cancel_right,
      (W i).term_chart _ h, roundTerm_of_near hc W (i := i)
      (by linarith [(lt_two_of_mem_band W h).2])]

variable (c) in
open Classical in
/-- The points of term above `ramp σ` moved out to that term. -/
def gridMoveOut (σ : ℝ) : E3 → E3 :=
  cellwise c id fun i x =>
    if (W i).term (x - cellVec c i) ≤ ramp σ then x
    else (W i).moveOut (3 / 2 + (W i).width * (1 - σ)) (x - cellVec c i) + cellVec c i

/-- The first coordinate clamped to the interval from `-L` to `L`. -/
def clampHeight (L : ℝ) (x : E3) : E3 :=
  Cone.join (max (-L) (min L (x 0)), Cone.planeProj x)

include hc in
/-- Outside the inner cylinders there is a continuous map to the points of positive level, fixing
the points whose terms are small. -/
theorem exists_outwardMap : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ < 1 / 2 ∧ ∃ P : E3 → E3,
    ContinuousOn P {x | ∀ i, 1 < cylinderRadius (x - cellVec c i)} ∧
    (∀ x, (∀ i, 1 < cylinderRadius (x - cellVec c i)) → 0 < gridLevel c W (P x)) ∧
    ∀ x, gridTerm c W x ≤ c₁ → endTerm x ≤ c₁ → P x = x := by
  obtain ⟨σ, hσ0, hσ1, hσr⟩ : ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ramp σ < 1 / 2 := by
    have ht : Tendsto ramp (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
      (contDiff_ramp.continuous.tendsto' 0 0 (ramp_of_nonpos le_rfl))
    obtain ⟨σ, hr, hσ⟩ := ((ht.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
    exact ⟨σ, hσ.1, hσ.2, hr⟩
  have hc₁ : 0 < ramp σ := by
    have hs := smoothTransition_strictMonoOn (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
      (show σ / 2 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩) (by linarith)
    rw [Real.smoothTransition.zero] at hs
    exact mul_pos two_pos hs
  have hρ : ∀ i, |3 / 2 + (W i).width * (1 - σ) - 3 / 2| < (W i).width := fun i => by
    rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg (W i).width_pos.le (by linarith))]
    exact mul_lt_of_lt_one_right (W i).width_pos (by linarith)
  have hwall : ∀ i, wallTerm (W i).width (3 / 2 + (W i).width * (1 - σ)) = ramp σ := fun i => by
    rw [wallTerm, add_sub_cancel_left, mul_div_cancel_left₀ _ (W i).width_pos.ne', sub_sub_cancel]
  refine ⟨ramp σ, hc₁, hσr,
    fun x => clampHeight (3 + σ) (gridMoveOut c W σ (gridPush c W x)), ?_, fun x hx => ?_,
    fun x hx hx' => ?_⟩
  · intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    refine (show Continuous (clampHeight (3 + σ)) from Cone.join.continuous.comp
      ((continuous_const.max (continuous_const.min (PiLp.continuous_apply 2 _ 0))).prodMk
        Cone.planeProj.continuous)).continuousAt.comp ?_
    refine ContinuousAt.comp (f := gridPush c W) ?_ (continuousAt_gridPush hc W hx)
    set y := gridPush c W x
    have hy1 : gridTerm c W y ≤ 1 := gridTerm_gridPush_le hc W hx
    refine continuousAt_cellwise hc (fun i z hz => ?_) (fun i hi => ?_) continuousAt_id
    · rw [if_pos (by rw [(W i).term_outer _ (by linarith [(W i).margin_pos])]; exact hc₁.le)]
      rfl
    rw [gridTerm_of_near hc W hi] at hy1
    set g := fun z : E3 => z - cellVec c i with hg
    have hgc : Continuous g := continuous_id.sub continuous_const
    have hterm : Continuous fun z => (W i).term (g z) := (W i).continuous_term.comp hgc
    rcases lt_trichotomy ((W i).term (g y)) (ramp σ) with hlt | heq | hgt
    · exact continuousAt_id.congr_of_eventuallyEq (eventually_of_mem
        ((isOpen_lt hterm continuous_const).mem_nhds hlt) fun z hz => if_pos (le_of_lt hz))
    all_goals have hin : (W i).term (g y) ∈ Ioo (0 : ℝ) 2 :=
      ⟨by linarith, by linarith [show (W i).term (g y) ≤ 1 from hy1]⟩
    all_goals obtain ⟨w, hw, hwy⟩ := (W i).term_mem_image _ hin
    all_goals
      have hret : ContinuousAt
          (fun z => (W i).moveOut (3 / 2 + (W i).width * (1 - σ)) (g z) + cellVec c i) y :=
        (ContinuousAt.comp (f := g) (hwy ▸ (W i).continuousAt_moveOut (hρ i) hw)
          hgc.continuousAt).add continuousAt_const
    · have hfix : (W i).moveOut (3 / 2 + (W i).width * (1 - σ)) (g y) + cellVec c i = y := by
        rw [(W i).moveOut_eq_self hσ0 (by linarith) heq (heq ▸ hin), hg, sub_add_cancel]
      show Tendsto _ (𝓝 y) (𝓝 (if (W i).term (g y) ≤ ramp σ then y else _))
      rw [if_pos heq.le]
      exact (tendsto_id.mono_left inf_le_left).if
        ((hfix ▸ hret.tendsto :).mono_left inf_le_left)
    · exact hret.congr_of_eventuallyEq (eventually_of_mem
        ((isOpen_lt continuous_const hterm).mem_nhds hgt) fun z hz => if_neg (not_le.2 hz))
  · set y := gridMoveOut c W σ (gridPush c W x) with hy
    have hterm : gridTerm c W y ≤ ramp σ := by
      rw [hy, gridMoveOut]
      set z := gridPush c W x
      by_cases hz : ∃ i, cylinderRadius (z - cellVec c i) < 5 / 2
      · obtain ⟨i, hi⟩ := hz
        rw [cellwise_of_near hc hi]
        split_ifs with hle
        · rwa [gridTerm_of_near hc W hi]
        · obtain ⟨hm, ht⟩ := (W i).moveOut_mem (hρ i) (z - cellVec c i)
          rw [gridTerm_of_near hc W (i := i) (by rw [add_sub_cancel_right]; linarith [hm.2]),
            add_sub_cancel_right, ht, hwall]
      · push Not at hz
        rw [cellwise_of_far hz, id, gridTerm, cellwise_of_far hz]
        exact hc₁.le
    have h0 : (clampHeight (3 + σ) y) 0 = max (-(3 + σ)) (min (3 + σ) (y 0)) := by
      simp [clampHeight, Cone.join_apply]
    have hsame : gridTerm c W (clampHeight (3 + σ) y) = gridTerm c W y := by
      rcases le_or_gt |y 0| (3 + σ) with h | h
      · obtain ⟨h1, h2⟩ := abs_le.1 h
        rw [clampHeight, min_eq_right h2, max_eq_right h1, Cone.join_planeProj]
      · have habs : 2 ≤ |clampHeight (3 + σ) y 0| := by
          rw [h0]
          rcases le_total (y 0) 0 with hs | hs
          · rw [abs_of_nonpos hs] at h
            rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_neg,
              abs_of_nonneg (by linarith)]
            linarith
          · rw [abs_of_nonneg hs] at h
            rw [min_eq_left (by linarith), max_eq_right (by linarith),
              abs_of_nonneg (by linarith)]
            linarith
        have hr : ∀ i, cylinderRadius (clampHeight (3 + σ) y - cellVec c i) =
            cylinderRadius (y - cellVec c i) := fun i => by
          rw [cylinderRadius_sub_cellVec, cylinderRadius_sub_cellVec, clampHeight,
            Cone.planeProj_join]
        rw [gridTerm_eq_roundTerm_end hc W habs, gridTerm_eq_roundTerm_end hc W (by linarith)]
        by_cases hn : ∃ i, cylinderRadius (y - cellVec c i) < 5 / 2
        · obtain ⟨i, hi⟩ := hn
          rw [roundTerm_of_near hc W (hr i ▸ hi), roundTerm_of_near hc W hi, hr]
        · push Not at hn
          rw [roundTerm, cellwise_of_far fun i => hr i ▸ hn i, cellwise_of_far hn]
          rfl
    have hend : endTerm (clampHeight (3 + σ) y) ≤ ramp σ := by
      refine monotone_ramp ?_
      rw [h0, sub_le_iff_le_add', abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    show 0 < 1 - gridTerm c W (clampHeight (3 + σ) y) - endTerm (clampHeight (3 + σ) y)
    linarith [hsame]
  · have hout : gridMoveOut c W σ x = x := by
      by_cases hn : ∃ i, cylinderRadius (x - cellVec c i) < 5 / 2
      · obtain ⟨i, hi⟩ := hn
        rw [gridTerm_of_near hc W hi] at hx
        rw [gridMoveOut, cellwise_of_near hc hi, if_pos hx]
      · push Not at hn
        rw [gridMoveOut, cellwise_of_far hn, id]
    show clampHeight (3 + σ) (gridMoveOut c W σ (gridPush c W x)) = x
    rw [gridPush_of_le hc W (by linarith), hout, clampHeight]
    have habs := le_of_ramp_le hσ0 (by linarith) hx'
    obtain ⟨h1, h2⟩ := abs_le.1 (show |x 0| ≤ 3 + σ by linarith)
    rw [min_eq_right h2, max_eq_right h1, Cone.join_planeProj]

end Canon.Smoothing

end

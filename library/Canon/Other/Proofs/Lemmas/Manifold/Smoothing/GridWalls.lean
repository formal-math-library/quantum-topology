import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.CellWall

/-!
# A system of walls about far apart vertical lines

For cell walls about vertical lines whose feet are five or more apart, the charts of the bands and
the identity of the ends make one chart. The level `1 - (terms of the walls) - ramp (|x₀| - 3)`
pulls back by it to the same level of the round walls, and vanishes only on the image of the zero
set of the round one. Retracting the inner sides of the shells gives a map of space outside the
inner cylinders into the outer sides of the walls.

## Main definitions

* `Canon.Smoothing.cellwise`: a map given cell by cell.
* `Canon.Smoothing.gridChart`, `Canon.Smoothing.gridDomain`: the chart.
* `Canon.Smoothing.gridLevel`, `Canon.Smoothing.roundLevel`: the levels.
* `Canon.Smoothing.gridPush`: the map into the outer sides.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Smoothing

attribute [-simp] Cone.planeProj_apply Cone.join_apply

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {ι : Type*} (c : ι → E2)

/-- The foot of a cell as a point of space. -/
def cellVec (i : ι) : E3 :=
  Cone.join (0, c i)

@[simp]
theorem cellVec_zero (i : ι) : cellVec c i 0 = 0 := by
  simp [cellVec, Cone.join_apply]

theorem cylinderRadius_eq (x : E3) : cylinderRadius x = ‖Cone.planeProj x‖ := by
  rw [cylinderRadius, EuclideanSpace.norm_eq]
  simp [Cone.planeProj_apply, Fin.sum_univ_two]

theorem cylinderRadius_sub_cellVec (x : E3) (i : ι) :
    cylinderRadius (x - cellVec c i) = ‖Cone.planeProj x - c i‖ := by
  rw [cylinderRadius_eq, map_sub, cellVec, Cone.planeProj_join]

/-- The map that is `f i` on the cell of radius `5/2` about the line over `c i`, and `d` off all
cells. -/
def cellwise {α : Type*} (d : E3 → α) (f : ι → E3 → α) (x : E3) : α :=
  open Classical in
  if h : ∃ i, cylinderRadius (x - cellVec c i) < 5 / 2 then f h.choose x else d x

variable {c} (hc : Pairwise fun i j => 5 ≤ ‖c i - c j‖) {α : Type*} {d : E3 → α}
  {f : ι → E3 → α}

include hc in
theorem eq_of_near {x : E3} {i j : ι} (hi : cylinderRadius (x - cellVec c i) < 5 / 2)
    (hj : cylinderRadius (x - cellVec c j) < 5 / 2) : i = j := by
  by_contra hne
  rw [cylinderRadius_sub_cellVec] at hi hj
  have := norm_sub_le_norm_sub_add_norm_sub (c i) (Cone.planeProj x) (c j)
  rw [norm_sub_rev (c i) (Cone.planeProj x)] at this
  linarith [hc hne]

include hc in
theorem cellwise_of_near {x : E3} {i : ι} (hi : cylinderRadius (x - cellVec c i) < 5 / 2) :
    cellwise c d f x = f i x := by
  have h : ∃ i, cylinderRadius (x - cellVec c i) < 5 / 2 := ⟨i, hi⟩
  rw [cellwise, dif_pos h, eq_of_near hc h.choose_spec hi]

theorem cellwise_of_far {x : E3} (hx : ∀ i, 5 / 2 ≤ cylinderRadius (x - cellVec c i)) :
    cellwise c d f x = d x :=
  dif_neg fun ⟨i, hi⟩ => (hx i).not_gt hi

theorem cellwise_eq_default (hfd : ∀ i x, 2 ≤ cylinderRadius (x - cellVec c i) → f i x = d x)
    {x : E3} (hx : ∀ i, 2 ≤ cylinderRadius (x - cellVec c i)) : cellwise c d f x = d x := by
  rw [cellwise]
  split_ifs with h
  · exact hfd _ _ (hx _)
  · rfl

include hc in
/-- Near any point a cellwise map is one of the maps, or the default. -/
theorem cellwise_eventuallyEq (hfd : ∀ i x, 2 ≤ cylinderRadius (x - cellVec c i) → f i x = d x)
    (x : E3) :
    (∃ i, cylinderRadius (x - cellVec c i) < 5 / 2 ∧ cellwise c d f =ᶠ[𝓝 x] f i) ∨
      ((∀ i, 5 / 2 ≤ cylinderRadius (x - cellVec c i)) ∧ cellwise c d f =ᶠ[𝓝 x] d) := by
  by_cases h : ∃ i, cylinderRadius (x - cellVec c i) < 5 / 2
  · obtain ⟨i, hi⟩ := h
    refine .inl ⟨i, hi, ?_⟩
    filter_upwards [(isOpen_lt (continuous_cylinderRadius.comp (continuous_id.sub continuous_const))
      continuous_const).mem_nhds hi] with y hy using cellwise_of_near hc hy
  · push Not at h
    refine .inr ⟨h, ?_⟩
    filter_upwards [Metric.ball_mem_nhds x (show (0 : ℝ) < 1 / 2 by norm_num)] with y hy
    refine cellwise_eq_default hfd fun i => ?_
    have hP : ‖Cone.planeProj (y - x)‖ ≤ ‖y - x‖ := by
      refine pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 ?_
      simp [EuclideanSpace.norm_sq_eq, Cone.planeProj_apply, Fin.sum_univ_two, Fin.sum_univ_three]
      nlinarith [sq_nonneg (y 0 - x 0)]
    have := h i
    rw [cylinderRadius_sub_cellVec] at this ⊢
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have htri := norm_sub_le_norm_sub_add_norm_sub (Cone.planeProj x) (Cone.planeProj y) (c i)
    rw [← map_sub, ← neg_sub y x, map_neg, norm_neg] at htri
    linarith

include hc in
theorem continuousAt_cellwise [TopologicalSpace α]
    (hfd : ∀ i x, 2 ≤ cylinderRadius (x - cellVec c i) → f i x = d x) {x : E3}
    (hf : ∀ i, cylinderRadius (x - cellVec c i) < 5 / 2 → ContinuousAt (f i) x)
    (hd : ContinuousAt d x) : ContinuousAt (cellwise c d f) x := by
  rcases cellwise_eventuallyEq hc hfd x with ⟨i, hi, he⟩ | ⟨-, he⟩
  · exact (hf i hi).congr_of_eventuallyEq he
  · exact hd.congr_of_eventuallyEq he

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] {e : ι → E3 → N}
  (W : ∀ i, CellWall (e i))

variable (c) in
/-- The terms of the walls. -/
def gridTerm : E3 → ℝ :=
  cellwise c 0 fun i x => (W i).term (x - cellVec c i)

variable (c) in
/-- The terms of the round walls of the same widths. -/
def roundTerm : E3 → ℝ :=
  cellwise c 0 fun i x => wallTerm (W i).width (cylinderRadius (x - cellVec c i))

variable (c) in
/-- The level whose zero set bounds the outside of the walls in the slab. -/
def gridLevel (x : E3) : ℝ :=
  1 - gridTerm c W x - endTerm x

variable (c) in
/-- The same level for the round walls. -/
def roundLevel (x : E3) : ℝ :=
  1 - roundTerm c W x - endTerm x

variable (c) in
/-- The bands of all walls and the ends. -/
def gridDomain : Set E3 :=
  {x | 11 / 5 < |x 0| ∨ ∃ i, x - cellVec c i ∈ wallBand (W i).width}

variable (c) in
open Classical in
/-- The charts of the bands and the identity of the ends. -/
def gridChart : E3 → E3 :=
  cellwise c id fun i x =>
    if x - cellVec c i ∈ wallBand (W i).width then (W i).chart (x - cellVec c i) + cellVec c i
    else x

theorem lt_two_of_mem_band {x : E3} {i : ι} (h : x - cellVec c i ∈ wallBand (W i).width) :
    1 < cylinderRadius (x - cellVec c i) ∧ cylinderRadius (x - cellVec c i) < 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (show |cylinderRadius (x - cellVec c i) - 3 / 2| < (W i).width from h)
  constructor <;> linarith [(W i).width_le]

include hc in
theorem gridChart_band {x : E3} {i : ι} (h : x - cellVec c i ∈ wallBand (W i).width) :
    gridChart c W x = (W i).chart (x - cellVec c i) + cellVec c i := by
  rw [gridChart, cellwise_of_near hc (i := i) (by linarith [(lt_two_of_mem_band W h).2]), if_pos h]

include hc in
theorem gridChart_end {x : E3} (h : 11 / 5 ≤ |x 0|) : gridChart c W x = x := by
  by_cases hx : ∃ i, cylinderRadius (x - cellVec c i) < 5 / 2
  · obtain ⟨i, hi⟩ := hx
    rw [gridChart, cellwise_of_near hc hi]
    split_ifs with hb
    · rw [(W i).chart_end _ hb (by simpa using h), sub_add_cancel]
    · rfl
  · push Not at hx
    rw [gridChart, cellwise_of_far hx, id]

include hc in
theorem gridChart_eventuallyEq_end {x : E3} (h : 11 / 5 < |x 0|) : gridChart c W =ᶠ[𝓝 x] id := by
  filter_upwards [(isOpen_lt continuous_const
    (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).continuous.abs).mem_nhds
      (show 11 / 5 < |x 0| from h)] with y hy using gridChart_end hc W (le_of_lt hy)

theorem isOpen_gridDomain : IsOpen (gridDomain c W) := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  rcases hx with h | ⟨i, h⟩
  · filter_upwards [(isOpen_lt continuous_const
      (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).continuous.abs).mem_nhds
        (show 11 / 5 < |x 0| from h)] with y hy using .inl hy
  · have hc' : Continuous fun y : E3 => y - cellVec c i := continuous_id.sub continuous_const
    exact mem_of_superset (((isOpen_wallBand (W i).width).preimage hc').mem_nhds h)
      fun y hy => Or.inr ⟨i, hy⟩

include hc in
theorem continuousAt_gridChart {x : E3} (hx : x ∈ gridDomain c W) :
    ContinuousAt (gridChart c W) x := by
  rcases hx with h | ⟨i, h⟩
  · exact continuousAt_id.congr_of_eventuallyEq (gridChart_eventuallyEq_end hc W h)
  · have hopen := (isOpen_wallBand (W i).width).preimage
      (continuous_id.sub (continuous_const (y := cellVec c i)))
    refine ContinuousAt.congr_of_eventuallyEq ?_
      (eventually_of_mem (hopen.mem_nhds h) fun y hy => gridChart_band hc W hy)
    have hchart : ContinuousOn (W i).chart (wallBand (W i).width) :=
      continuousOn_iff_continuous_domRestrict.2 (W i).isOpenEmbedding_chart.continuous
    have hc' : Continuous fun y : E3 => y - cellVec c i := continuous_id.sub continuous_const
    exact (ContinuousAt.comp (f := fun y : E3 => y - cellVec c i)
      (hchart.continuousAt
        ((isOpen_wallBand _).mem_nhds h)) hc'.continuousAt).add continuousAt_const

include hc in
theorem gridTerm_of_near {x : E3} {i : ι} (hi : cylinderRadius (x - cellVec c i) < 5 / 2) :
    gridTerm c W x = (W i).term (x - cellVec c i) :=
  cellwise_of_near hc hi

include hc in
theorem roundTerm_of_near {x : E3} {i : ι} (hi : cylinderRadius (x - cellVec c i) < 5 / 2) :
    roundTerm c W x = wallTerm (W i).width (cylinderRadius (x - cellVec c i)) :=
  cellwise_of_near hc hi

theorem roundTerm_default : ∀ i (x : E3), 2 ≤ cylinderRadius (x - cellVec c i) →
    wallTerm (W i).width (cylinderRadius (x - cellVec c i)) = (0 : E3 → ℝ) x := fun i _ h =>
  wallTerm_of_le (W i).width_pos (by linarith [(W i).width_le])

include hc in
theorem roundTerm_nonneg (x : E3) : 0 ≤ roundTerm c W x := by
  by_cases h : ∃ i, cylinderRadius (x - cellVec c i) < 5 / 2
  · obtain ⟨i, hi⟩ := h
    rw [roundTerm_of_near hc W hi]
    exact wallTerm_nonneg _ _
  · push Not at h
    rw [roundTerm, cellwise_of_far h]
    exact le_rfl

include hc in
theorem contDiff_roundTerm : ContDiff ℝ ∞ (roundTerm c W) :=
  contDiff_iff_contDiffAt.2 fun x => by
    rcases cellwise_eventuallyEq hc (roundTerm_default W) x with ⟨i, -, he⟩ | ⟨-, he⟩
    · refine ContDiffAt.congr_of_eventuallyEq ?_ he
      have : (fun y => wallTerm (W i).width (cylinderRadius (y - cellVec c i))) =
          wallTermAbout (W i).width (c i) :=
        funext fun y => by rw [wallTermAbout, cylinderRadius_sub_cellVec]
      rw [this]
      exact (contDiff_wallTermAbout (W i).width_pos
        (by linarith [(W i).width_le]) _).contDiffAt
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq he

include hc in
theorem contDiff_roundLevel : ContDiff ℝ ∞ (roundLevel c W) :=
  (contDiff_const.sub (contDiff_roundTerm hc W)).sub contDiff_endTerm

include hc in
theorem gridTerm_eq_roundTerm_end {x : E3} (h : 2 ≤ |x 0|) : gridTerm c W x = roundTerm c W x := by
  by_cases hx : ∃ i, cylinderRadius (x - cellVec c i) < 5 / 2
  · obtain ⟨i, hi⟩ := hx
    rw [gridTerm_of_near hc W hi, roundTerm_of_near hc W hi, (W i).term_end _ (by simpa using h)]
  · push Not at hx
    rw [gridTerm, roundTerm, cellwise_of_far hx, cellwise_of_far hx]

include hc in
/-- The chart pulls the level back to the round one. -/
theorem gridLevel_gridChart {x : E3} (hx : x ∈ gridDomain c W) :
    gridLevel c W (gridChart c W x) = roundLevel c W x := by
  rcases hx with h | ⟨i, h⟩
  · rw [gridChart_end hc W h.le, gridLevel, roundLevel,
      gridTerm_eq_roundTerm_end hc W (by linarith)]
  · obtain ⟨-, hy⟩ := (W i).mapsTo_chart h
    have he : endTerm (gridChart c W x) = endTerm x := by
      rcases le_or_gt (11 / 5) |x 0| with ht | ht
      · rw [gridChart_end hc W ht]
      · have : |gridChart c W x 0| < 11 / 5 := by
          by_contra hbig
          have h0 : gridChart c W x 0 = (W i).chart (x - cellVec c i) 0 := by
            rw [gridChart_band hc W h]; simp
          rw [h0] at hbig
          have hfix := (W i).chart_eq_self_of_image_end h (not_lt.1 hbig)
          rw [hfix] at hbig
          simp at hbig
          linarith
        rw [endTerm, endTerm, ramp_of_nonpos (by linarith), ramp_of_nonpos (by linarith)]
    rw [gridLevel, roundLevel, he, gridChart_band hc W h, roundTerm_of_near hc W (i := i)
      (by linarith [(lt_two_of_mem_band W h).2]),
      gridTerm_of_near hc W (i := i) (by rw [add_sub_cancel_right]; linarith),
      add_sub_cancel_right, (W i).term_chart _ h]

include hc in
theorem injOn_gridChart : InjOn (gridChart c W) (gridDomain c W) := by
  intro x hx y hy he
  have key : ∀ {u v : E3}, v ∈ gridDomain c W → 11 / 5 < |u 0| →
      gridChart c W u = gridChart c W v → u = v := fun {u v} hv hu h => by
    rw [gridChart_end hc W hu.le] at h
    rcases hv with hv | ⟨i, hv⟩
    · rw [h, gridChart_end hc W hv.le]
    · rw [gridChart_band hc W hv] at h
      have h0 : u 0 = (W i).chart (v - cellVec c i) 0 := by rw [h]; simp
      have := (W i).chart_eq_self_of_image_end hv (h0 ▸ hu.le)
      rw [this, sub_add_cancel] at h
      exact h
  rcases hx with hx | ⟨i, hx⟩
  · exact key hy hx he
  rcases hy with hy | ⟨j, hy⟩
  · exact (key (.inr ⟨i, hx⟩) hy he.symm).symm
  rw [gridChart_band hc W hx, gridChart_band hc W hy] at he
  have hi := (W i).mapsTo_chart hx
  have hj := (W j).mapsTo_chart hy
  have hij : i = j := eq_of_near hc (x := (W i).chart (x - cellVec c i) + cellVec c i)
    (by rw [add_sub_cancel_right]; linarith [hi.2])
    (by rw [he, add_sub_cancel_right]; linarith [hj.2])
  subst hij
  have := (W i).isOpenEmbedding_chart.injective (a₁ := ⟨_, hx⟩) (a₂ := ⟨_, hy⟩)
    (add_right_cancel he)
  exact sub_left_injective (congrArg Subtype.val this)

include hc in
/-- The chart keeps points outside all inner cylinders outside of them. -/
theorem one_lt_cylinderRadius_gridChart {x : E3} (hx : x ∈ gridDomain c W)
    (h1 : ∀ i, 1 < cylinderRadius (x - cellVec c i)) (i : ι) :
    1 < cylinderRadius (gridChart c W x - cellVec c i) := by
  rcases hx with h | ⟨l, h⟩
  · rw [gridChart_end hc W h.le]; exact h1 i
  · have hm := (W l).mapsTo_chart h
    rw [gridChart_band hc W h]
    rcases eq_or_ne l i with rfl | hne
    · rw [add_sub_cancel_right]; exact hm.1
    · by_contra hle
      exact hne (eq_of_near hc (x := (W l).chart (x - cellVec c l) + cellVec c l)
        (by rw [add_sub_cancel_right]; linarith [hm.2]) (by linarith [not_lt.1 hle]))

include hc in
theorem exists_band_of_roundTerm {x : E3} (h : roundTerm c W x ∈ Ioo (0 : ℝ) 2) :
    ∃ i, x - cellVec c i ∈ wallBand (W i).width := by
  by_cases hx : ∃ i, cylinderRadius (x - cellVec c i) < 5 / 2
  · obtain ⟨i, hi⟩ := hx
    rw [roundTerm_of_near hc W hi] at h
    refine ⟨i, ?_⟩
    show |cylinderRadius (x - cellVec c i) - 3 / 2| < (W i).width
    rw [abs_lt]
    constructor <;> by_contra hh
    · rw [wallTerm_of_ge (W i).width_pos (by linarith)] at h
      exact lt_irrefl _ h.2
    · rw [wallTerm_of_le (W i).width_pos (by linarith)] at h
      exact lt_irrefl _ h.1
  · push Not at hx
    rw [roundTerm, cellwise_of_far hx] at h
    exact absurd h.1 (lt_irrefl _)

variable (c) in
open Classical in
/-- Outside the inner cylinders, the map onto the outer sides of the walls: the retraction on the
inner sides of the shells, the identity elsewhere. -/
def gridPush : E3 → E3 :=
  cellwise c id fun i x =>
    if (W i).term (x - cellVec c i) ≤ 1 then x else (W i).ret (x - cellVec c i) + cellVec c i

include hc in
theorem gridPush_of_le {x : E3} (h : gridTerm c W x ≤ 1) : gridPush c W x = x := by
  by_cases hx : ∃ i, cylinderRadius (x - cellVec c i) < 5 / 2
  · obtain ⟨i, hi⟩ := hx
    rw [gridTerm_of_near hc W hi] at h
    rw [gridPush, cellwise_of_near hc hi, if_pos h]
  · push Not at hx
    rw [gridPush, cellwise_of_far hx, id]

include hc in
theorem gridTerm_gridPush_le {x : E3} (hx : ∀ i, 1 < cylinderRadius (x - cellVec c i)) :
    gridTerm c W (gridPush c W x) ≤ 1 := by
  by_cases h : gridTerm c W x ≤ 1
  · rwa [gridPush_of_le hc W h]
  have hnear : ∃ i, cylinderRadius (x - cellVec c i) < 5 / 2 := by
    by_contra! hfar
    exact h (by rw [gridTerm, cellwise_of_far hfar]; norm_num)
  obtain ⟨i, hi⟩ := hnear
  rw [gridTerm_of_near hc W hi] at h
  have h2 : cylinderRadius (x - cellVec c i) < 2 := by
    by_contra hh
    exact h (by rw [(W i).term_outer _ (by linarith [(W i).margin_pos])]; norm_num)
  obtain ⟨z, hz, hzy⟩ := (W i).mapsTo_ret (show x - cellVec c i ∈ shellCylinder from ⟨hx i, h2⟩)
  have hb := roundWall_subset_wallBand (W i).width_pos hz
  rw [gridPush, cellwise_of_near hc hi, if_neg h, ← hzy]
  rw [gridTerm_of_near hc W (i := i)
    (by rw [add_sub_cancel_right]; linarith [((W i).mapsTo_chart hb).2]),
    add_sub_cancel_right, (W i).term_chart _ hb, show cylinderRadius z = 3 / 2 from hz]
  simp [wallTerm, ramp_one]

include hc in
theorem continuousAt_gridPush {x : E3} (hx : ∀ i, 1 < cylinderRadius (x - cellVec c i)) :
    ContinuousAt (gridPush c W) x := by
  refine continuousAt_cellwise hc (fun i y hy => ?_) (fun i hi => ?_) continuousAt_id
  · rw [if_pos (by rw [(W i).term_outer _ (by linarith [(W i).margin_pos])]; norm_num)]
    rfl
  set g := fun y : E3 => y - cellVec c i with hg
  have hgc : Continuous g := continuous_id.sub continuous_const
  have hterm : Continuous fun y => (W i).term (g y) := (W i).continuous_term.comp hgc
  rcases lt_trichotomy ((W i).term (g x)) 1 with hlt | heq | hgt
  · exact continuousAt_id.congr_of_eventuallyEq (eventually_of_mem
      ((isOpen_lt hterm continuous_const).mem_nhds hlt) fun y hy => if_pos (le_of_lt hy))
  all_goals have hsh : g x ∈ shellCylinder := ⟨hx i, by
    by_contra hh
    have := (W i).term_outer (g x) (by linarith [(W i).margin_pos])
    linarith⟩
  all_goals have hret : ContinuousAt (fun y => (W i).ret (g y) + cellVec c i) x :=
    (((W i).continuousOn_ret.continuousAt (isOpen_shellCylinder.mem_nhds hsh)).comp
      hgc.continuousAt).add continuousAt_const
  · have hfix : (W i).ret (g x) + cellVec c i = x := by
      obtain ⟨z, hz, hzy⟩ := (W i).term_eq_one _ heq
      rw [← hzy, (W i).ret_wall z hz, hzy, hg, sub_add_cancel]
    show Tendsto _ (𝓝 x) (𝓝 (if (W i).term (g x) ≤ 1 then x else _))
    rw [if_pos heq.le]
    exact (tendsto_id.mono_left inf_le_left).if
      ((hfix ▸ hret.tendsto :).mono_left inf_le_left)
  · exact hret.congr_of_eventuallyEq (eventually_of_mem
      ((isOpen_lt continuous_const hterm).mem_nhds hgt) fun y hy => if_neg (not_le.2 hy))

end Canon.Smoothing

end

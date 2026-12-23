import Canon.CobordismProgram.CobordismCategory.Proofs.Stages.Scan
import Canon.Published5.ManifoldSpectrum

/-!
# Two coordinates of loops

The positions at the times of a loop run through the line in two ways: by the inverse of the
sigmoid function, and by `(2 u - 1) / (u (1 - u))`. A change of the time turns one into the other.

## Main definitions

* `Links5.SubmanifoldSpace.loopTimes`: the change of the times of a loop with several coordinates.
-/

open Set CobordismProgram.Stages Published5
open scoped unitInterval

noncomputable section

namespace Links5.SubmanifoldSpace

/-- The coordinate of a time between `0` and `1`. -/
theorem speed_eq {u : ℝ} (hu : u ∈ Ioo 0 1) : speed u = (1 - u)⁻¹ - u⁻¹ := by
  have h0 : u ≠ 0 := hu.1.ne'
  have h1 : 1 - u ≠ 0 := (sub_pos.2 hu.2).ne'
  rw [speed]
  field_simp
  ring

/-- The position runs through the line in the direction of the time. -/
theorem strictMonoOn_speed : StrictMonoOn speed (Ioo 0 1) := by
  intro u hu v hv huv
  rw [speed_eq hu, speed_eq hv]
  have h1 : (1 - u)⁻¹ < (1 - v)⁻¹ := inv_strictAnti₀ (sub_pos.2 hv.2) (by linarith)
  have h2 : v⁻¹ < u⁻¹ := inv_strictAnti₀ hu.1 huv
  linarith

/-- Each position is reached. -/
theorem exists_speed_eq (s : ℝ) : ∃ u ∈ Ioo (0 : ℝ) 1, speed u = s := by
  set r := √(s ^ 2 + 4)
  have hr : r ^ 2 = s ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hsr : |s| < r := by
    rw [← abs_of_nonneg hr0]
    exact sq_lt_sq.1 (by linarith)
  obtain ⟨h1, h2⟩ := abs_lt.1 hsr
  have hp : 0 < 2 + r := by linarith
  refine ⟨(2 + r + s) / (2 * (2 + r)), ⟨div_pos (by linarith) (by linarith),
    (div_lt_one (by linarith)).2 (by linarith)⟩, ?_⟩
  have h3 : 2 * ((2 + r + s) / (2 * (2 + r))) - 1 = s / (2 + r) := by
    field_simp
    ring
  have h4 : (2 + r + s) / (2 * (2 + r)) * (1 - (2 + r + s) / (2 * (2 + r))) = 1 / (2 + r) := by
    field_simp
    linear_combination hr
  rw [speed, h3, h4, div_div_div_cancel_right₀ hp.ne', div_one]

open Classical in
/-- The time at which a loop with the coordinate of the sigmoid function is where one scanning with
`speed` is at the time `u`. -/
def loopTimeFun (u : I) : I :=
  if (u : ℝ) ∈ Ioo 0 1 then unitInterval.sigmoid (speed u) else u

/-- The changed time has for a loop the coordinate that `speed` gives to the first time. -/
theorem loopCoordinate_loopTimeFun {u : I} (hu : (u : ℝ) ∈ Ioo 0 1) :
    loopCoordinate (loopTimeFun u) = speed u := by
  rw [loopTimeFun, if_pos hu, loopCoordinate_sigmoid]

/-- At the ends of the interval the coordinate is infinite. -/
theorem loopCoordinate_loopTimeFun_of_notMem {u : I} (hu : (u : ℝ) ∉ Ioo 0 1) :
    loopCoordinate (loopTimeFun u) = .infty := by
  rw [loopTimeFun, if_neg hu]
  refine collapse_of_notMem ?_
  rw [unitInterval.range_sigmoid]
  exact hu

/-- The change of time is strictly increasing. -/
theorem strictMono_loopTimeFun : StrictMono loopTimeFun := by
  intro u v huv
  unfold loopTimeFun
  split_ifs with hu hv hv
  · exact unitInterval.sigmoid_lt (strictMonoOn_speed hu hv huv)
  · have h : v = 1 := Subtype.ext (le_antisymm v.2.2 (not_lt.1 fun h =>
      hv ⟨hu.1.trans (Subtype.coe_lt_coe.2 huv), h⟩))
    exact h ▸ unitInterval.sigmoid_lt_one _
  · have h : u = 0 := Subtype.ext (le_antisymm (not_lt.1 fun h =>
      hu ⟨h, (Subtype.coe_lt_coe.2 huv).trans hv.2⟩) u.2.1)
    exact h ▸ unitInterval.sigmoid_pos _
  · exact huv

/-- The change of time reaches all times. -/
theorem loopTimeFun_surjective : Function.Surjective loopTimeFun := by
  intro t
  by_cases ht : (t : ℝ) ∈ Ioo 0 1
  · obtain ⟨s, rfl⟩ : t ∈ range unitInterval.sigmoid := by
      rw [unitInterval.range_sigmoid]
      exact ht
    obtain ⟨u, hu, rfl⟩ := exists_speed_eq s
    exact ⟨⟨u, hu.1.le, hu.2.le⟩, if_pos hu⟩
  · exact ⟨t, if_neg ht⟩

/-- The change of the times, as an isomorphism. -/
def loopTime : I ≃o I :=
  strictMono_loopTimeFun.orderIsoOfSurjective _ loopTimeFun_surjective

variable (q : ℕ)

/-- The change of the times of a loop with several coordinates. -/
def loopTimes : (Fin q → I) ≃ₜ (Fin q → I) :=
  Homeomorph.piCongrRight fun _ => loopTime.toHomeomorph

variable {q}

/-- The change of times keeps the boundary of the cube. -/
theorem loopTimes_mem_boundary (t : Fin q → I) :
    loopTimes q t ∈ Cube.boundary (Fin q) ↔ t ∈ Cube.boundary (Fin q) :=
  exists_congr fun i => or_congr (map_eq_bot_iff loopTime (a := t i))
    (map_eq_top_iff loopTime (a := t i))

end Links5.SubmanifoldSpace

/-
A smoothed staircase function of the line and the levels it cuts out over the grid.
-/
import Canon.Lemmas.Topology.Grid.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Smoothed levels over the grid

The step of width `w` rises from `k - 1/2` to `k + 1/2` across the window of half width `w` about
the integer `k` and is constant between the windows, so it commutes with integer translations.
The weighted sum of the steps of the two coordinates of a map to the plane has levels that follow
the staircases.

## Main definitions

* `Topology.Grid.step`: the step of width `w`.
* `Topology.Grid.heightFn`: the weighted sum of the steps of the coordinates.

## Main results

* `Topology.Grid.contDiff_step`, `Topology.Grid.monotone_step`, `Topology.Grid.step_add_intCast`
* `Topology.Grid.step_eq_add_half`: the value between two windows.
-/

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace Topology.Grid

/-- The step of half width `w` at the integers. -/
def step (w t : ℝ) : ℝ :=
  round t - 1 / 2 + smoothTransition ((t - round t + w) / (2 * w))

/-- The step commutes with integer translations. -/
theorem step_add_intCast (w t : ℝ) (k : ℤ) : step w (t + k) = step w t + k := by
  rw [step, step, round_add_intCast]
  push_cast
  ring_nf

/-- In the window about `k` and up to half a unit from it the step is the transition. -/
theorem step_eq_transition {w t : ℝ} {k : ℤ} (hw : 0 < w) (hw' : w < 1 / 2)
    (ht : t ∈ Icc ((k : ℝ) - 1 / 2) (k + 1 / 2)) :
    step w t = k - 1 / 2 + smoothTransition ((t - k + w) / (2 * w)) := by
  obtain ⟨h1, h2⟩ := ht
  rcases h2.lt_or_eq with h2 | h2
  · have : round t = k := by
      rw [round_eq, Int.floor_eq_iff]
      constructor <;> linarith
    rw [step, this]
  · have : round t = k + 1 := by
      rw [round_eq, Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    rw [step, this, h2, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by push_cast; linarith) (by linarith)),
      smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))]
    push_cast
    ring

/-- Between two windows the step is half way between the integers. -/
theorem step_eq_add_half {w t : ℝ} {k : ℤ} (hw : 0 < w) (hw' : w < 1 / 2)
    (ht : t ∈ Icc ((k : ℝ) + w) (k + 1 - w)) : step w t = k + 1 / 2 := by
  obtain ⟨h1, h2⟩ := ht
  rcases le_total t (k + 1 / 2) with h | h
  · rw [step_eq_transition (k := k) hw hw' ⟨by linarith, h⟩,
      smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))]
    ring
  · rw [step_eq_transition (k := k + 1) hw hw' ⟨by push_cast; linarith, by push_cast; linarith⟩,
      smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (by push_cast; linarith) (by linarith))]
    push_cast
    ring

/-- For widths in `(0, 1/2)` the step is smooth. -/
theorem contDiff_step {w : ℝ} (hw : 0 < w) (hw' : w < 1 / 2) : ContDiff ℝ ∞ (step w) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  -- the smooth models
  have htrans : ∀ k : ℤ, ContDiff ℝ ∞
      fun s => (k : ℝ) - 1 / 2 + smoothTransition ((s - k + w) / (2 * w)) := fun k =>
    contDiff_const.add (smoothTransition.contDiff.comp
      (((contDiff_id.sub contDiff_const).add contDiff_const).div_const _))
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℤ, (k : ℝ) ≤ t ∧ t < k + 1 :=
    ⟨⌊t⌋, Int.floor_le t, Int.lt_floor_add_one t⟩
  rcases lt_trichotomy t (k + 1 / 2) with h | h | h
  · refine ((htrans k).contDiffAt (x := t)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show (k : ℝ) - 1 / 2 < t by linarith) h] with s hs
    exact step_eq_transition hw hw' ⟨hs.1.le, hs.2.le⟩
  · refine (contDiffAt_const (c := (k : ℝ) + 1 / 2)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show (k : ℝ) + w < t by linarith)
      (show t < k + 1 - w by linarith)] with s hs
    exact step_eq_add_half hw hw' ⟨hs.1.le, hs.2.le⟩
  · refine ((htrans (k + 1)).contDiffAt (x := t)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h hk'] with s hs
    exact step_eq_transition hw hw' ⟨by push_cast; linarith [hs.1], by push_cast; linarith [hs.2]⟩

/-- For a positive width the step increases weakly. -/
theorem monotone_step {w : ℝ} (hw : 0 < w) : Monotone (step w) := by
  intro s t hst
  have hs : s ∈ Icc ((round s : ℝ) - 1 / 2) (round s + 1 / 2) := by
    have := abs_le.1 (abs_sub_round s)
    constructor <;> linarith
  have ht : t ∈ Icc ((round t : ℝ) - 1 / 2) (round t + 1 / 2) := by
    have := abs_le.1 (abs_sub_round t)
    constructor <;> linarith
  rcases lt_trichotomy (round s) (round t) with h | h | h
  · have h' : (round s : ℝ) + 1 ≤ round t := by exact_mod_cast h
    rw [step, step]
    linarith [smoothTransition.le_one ((s - round s + w) / (2 * w)),
      smoothTransition.nonneg ((t - round t + w) / (2 * w))]
  · rw [step, step, h]
    have := smoothTransition.monotone (a := (s - round t + w) / (2 * w))
      (b := (t - round t + w) / (2 * w)) (by gcongr)
    linarith
  · exfalso
    have h' : round t ≤ round s - 1 := by omega
    rw [round_eq, round_eq] at h'
    have := Int.floor_le_floor (show s + 1 / 2 ≤ t + 1 / 2 by linarith)
    omega

variable {X : Type*} [TopologicalSpace X]

/-- The weighted sum of the steps of the two coordinates. -/
def heightFn (τ : C(X, ℝ × ℝ)) {w : ℝ} (hw : 0 < w) (hw' : w < 1 / 2) (p q : ℕ) : C(X, ℝ) :=
  ⟨fun x => p * step w (τ x).1 + q * step w (τ x).2, by
    have := (contDiff_step hw hw').continuous
    fun_prop⟩

end Topology.Grid

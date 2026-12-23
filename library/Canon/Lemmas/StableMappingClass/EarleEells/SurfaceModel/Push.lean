/-
Pushing the upper half plane down into strips under intervals of its edge.
-/
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Pushing down under intervals

For a depth `d ≥ 0` the map `push d` of heights is strictly increasing; it carries `0` to `-1` when
`d` is positive and fixes the heights above `d`.  With `d` vanishing off some intervals of the edge
this carries the upper half plane, with the intervals, onto the half plane with half strips hung
under the intervals.

## Main definitions and results

* `StableMappingClass.EarleEells.push`, `StableMappingClass.EarleEells.pull`.
* `StableMappingClass.EarleEells.continuousAt_push`.
-/

open Filter Topology

noncomputable section

namespace StableMappingClass.EarleEells

/-- The height to which the height `y` is pushed where the depth is `d`. -/
def push (d y : ℝ) : ℝ := y - max 0 (d - y) / d

/-- The height which is pushed to `v`. -/
def pull (d v : ℝ) : ℝ := v + max 0 (d - v) / (d + 1)

/-- Heights above the depth are kept. -/
theorem push_of_le {d y : ℝ} (h : d ≤ y) : push d y = y := by
  simp [push, max_eq_left (sub_nonpos.2 h)]

/-- Below the depth the map is affine. -/
theorem push_of_ge {d y : ℝ} (hd : 0 < d) (h : y ≤ d) : push d y = y + y / d - 1 := by
  rw [push, max_eq_right (sub_nonneg.2 h)]
  field_simp
  ring

/-- The edge goes to the bottom. -/
theorem push_zero {d : ℝ} (hd : 0 < d) : push d 0 = -1 := by
  simp [push_of_ge hd hd.le]

/-- The map of heights is strictly increasing. -/
theorem strictMono_push {d : ℝ} (hd : 0 ≤ d) : StrictMono (push d) := by
  intro y y' h
  have h' : max 0 (d - y') ≤ max 0 (d - y) := max_le_max le_rfl (by linarith)
  have := div_le_div_of_nonneg_right h' hd
  simp only [push]
  linarith

/-- Positive heights stay above the bottom. -/
theorem neg_one_lt_push {d y : ℝ} (hd : 0 ≤ d) (hy : 0 < y) : -1 < push d y := by
  rcases hd.eq_or_lt with h | h
  · rw [push_of_le (by linarith)]
    linarith
  · exact (push_zero h).symm.trans_lt (strictMono_push hd hy)

/-- A height is pulled back to one pushed to it. -/
theorem push_pull {d v : ℝ} (hd : 0 ≤ d) (h : 0 ≤ v ∨ 0 < d ∧ -1 ≤ v) :
    push d (pull d v) = v := by
  rcases le_total d v with hv | hv
  · rw [pull, max_eq_left (sub_nonpos.2 hv), zero_div, add_zero, push_of_le hv]
  rcases hd.eq_or_lt with rfl | hd'
  · have : v = 0 := le_antisymm hv (h.resolve_right fun h => lt_irrefl _ h.1)
    simp [this, pull, push]
  have e : pull d v = d * (v + 1) / (d + 1) := by
    rw [pull, max_eq_right (sub_nonneg.2 hv)]
    field_simp
    ring
  have hv' : -1 ≤ v := h.elim (fun h => by linarith) fun h => h.2
  rw [e, push_of_ge hd' (by rw [div_le_iff₀ (by linarith)]; nlinarith)]
  field_simp
  ring

/-- Heights above the bottom are pulled back to positive heights. -/
theorem pull_pos {d v : ℝ} (hd : 0 ≤ d) (h : 0 < v ∨ 0 < d ∧ -1 < v) : 0 < pull d v := by
  rcases h with h | ⟨hd', hv⟩
  · have : 0 ≤ max 0 (d - v) / (d + 1) := div_nonneg (le_max_left _ _) (by linarith)
    simp only [pull]
    linarith
  · by_contra hc
    have := (strictMono_push hd).monotone (not_lt.1 hc)
    rw [push_pull hd (Or.inr ⟨hd', hv.le⟩), push_zero hd'] at this
    linarith

/-- The map of heights is continuous in depth and height, except at height zero over depth
zero. -/
theorem continuousAt_push {X : Type*} [TopologicalSpace X] {d y : X → ℝ} {a : X}
    (hd : ContinuousAt d a) (hy : ContinuousAt y a) (h : 0 < d a ∨ d a = 0 ∧ 0 < y a) :
    ContinuousAt (fun x => push (d x) (y x)) a := by
  rcases h with h | ⟨h, h'⟩
  · exact hy.sub (ContinuousAt.div₀ (continuousAt_const.max (hd.sub hy)) hd h.ne')
  · refine hy.congr ?_
    filter_upwards [hd.eventually_lt hy (h.trans_lt h')] with x hx
    exact (push_of_le hx.le).symm

end StableMappingClass.EarleEells

/-
Gluing functions on strips along their seams.
-/
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Basic

/-!
# Gluing over the unit intervals

Functions on the strips `X × [0, 1]`, one for each integer, each agreeing at its end with the
start of the next, make a continuous function on `X × ℝ`.

## Main results

* `continuous_floor_glue`.
-/

open Set Topology Filter

/-- Functions on the unit strips that agree at the seams glue to a continuous one. -/
theorem continuous_floor_glue {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : ℤ → X × ℝ → Y} (hf : ∀ k, ContinuousOn (f k) {z | z.2 ∈ Icc (0 : ℝ) 1})
    (hseam : ∀ k r, f k (r, 1) = f (k + 1) (r, 0)) :
    Continuous fun z : X × ℝ => f ⌊z.2⌋ (z.1, Int.fract z.2) := by
  have hstrip : ∀ k : ℤ, ContinuousOn (fun z : X × ℝ => f ⌊z.2⌋ (z.1, Int.fract z.2))
      {z | (k : ℝ) ≤ z.2 ∧ z.2 ≤ k + 1} := by
    intro k
    refine ((hf k).comp (f := fun z : X × ℝ => (z.1, z.2 - k)) (by fun_prop)
      fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩).congr fun z hz => ?_
    show f ⌊z.2⌋ (z.1, Int.fract z.2) = f k (z.1, z.2 - k)
    rcases eq_or_lt_of_le hz.2 with h | h
    · have hfl : ⌊z.2⌋ = k + 1 := by rw [h]; exact_mod_cast Int.floor_intCast (R := ℝ) (k + 1)
      have hfr : Int.fract z.2 = 0 := by rw [Int.fract, hfl]; push_cast; linarith
      rw [hfl, hfr, ← hseam, h, add_sub_cancel_left]
    · rw [Int.fract, Int.floor_eq_iff.2 ⟨hz.1, h⟩]
  refine continuous_iff_continuousAt.2 fun z => ?_
  set k := ⌊z.2⌋
  have hclosed : ∀ j : ℤ, IsClosed {w : X × ℝ | (j : ℝ) ≤ w.2 ∧ w.2 ≤ j + 1} := fun j =>
    (isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd continuous_const)
  refine ((hstrip (k - 1)).union_of_isClosed (hstrip k) (hclosed _) (hclosed _)).continuousAt ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (Ioo_mem_nhds
    (show (k : ℝ) - 1 < z.2 by linarith [Int.floor_le z.2]) (Int.lt_floor_add_one z.2))] with w hw
  rcases le_or_gt (k : ℝ) w.2 with h | h
  · exact .inr ⟨h, hw.2.le⟩
  · exact .inl ⟨by push_cast; exact hw.1.le, by push_cast; linarith⟩

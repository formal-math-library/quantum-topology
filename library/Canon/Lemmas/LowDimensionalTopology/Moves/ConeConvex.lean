/-
Convexity of the positions from which a segment meets a convex set.
-/
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The positions from which a segment meets a convex set

If one end of a segment is fixed and the other moves along a straight line, the times at which the
segment meets a given convex set form a convex set.  This is what makes the number of incidences
during a slide of a polygon finite and small.

## Main results

* `LowDimensionalTopology.convex_setOf_segment_inter_nonempty`.
* `LowDimensionalTopology.convex_setOf_lineMap_mem`: the times at which a point moving along a straight
  line lies in a convex set form a convex set.
-/

namespace LowDimensionalTopology

variable {P : Type*} [AddCommGroup P] [Module ℝ P]

/-- The points from which the segment to a fixed point `q` meets a convex set form a convex
set. -/
theorem convex_setOf_segment_inter_nonempty (q : P) {K : Set P} (hK : Convex ℝ K) :
    Convex ℝ {x : P | (segment ℝ x q ∩ K).Nonempty} := by
  rintro x₁ ⟨k₁, hk₁, hk₁K⟩ x₂ ⟨k₂, hk₂, hk₂K⟩ a b ha hb hab
  obtain ⟨l₁, m₁, hl₁, hm₁, hlm₁, rfl⟩ := hk₁
  obtain ⟨l₂, m₂, hl₂, hm₂, hlm₂, rfl⟩ := hk₂
  have hsum : 0 ≤ a * l₂ + b * l₁ := by positivity
  rcases hsum.eq_or_lt with hzero | hpos
  · -- one of the two meeting points is `q` itself
    have h₂ : a * l₂ = 0 := by nlinarith
    have h₁ : b * l₁ = 0 := by nlinarith
    refine ⟨q, right_mem_segment ℝ _ _, ?_⟩
    rcases mul_eq_zero.1 h₂ with rfl | rfl
    · rcases mul_eq_zero.1 h₁ with rfl | rfl
      · linarith
      · obtain rfl : m₁ = 1 := by linarith
        simpa using hk₁K
    · obtain rfl : m₂ = 1 := by linarith
      simpa using hk₂K
  · set d := a * l₂ + b * l₁ with hd
    refine ⟨(a * l₂ / d) • (l₁ • x₁ + m₁ • q) + (b * l₁ / d) • (l₂ • x₂ + m₂ • q), ?_,
      hK hk₁K hk₂K (by positivity) (by positivity) (by rw [← add_div, ← hd, div_self hpos.ne'])⟩
    refine ⟨l₁ * l₂ / d, (a * l₂ * m₁ + b * l₁ * m₂) / d, by positivity, by positivity, ?_, ?_⟩
    · rw [← add_div, div_eq_one_iff_eq hpos.ne', hd]
      linear_combination a * l₂ * hlm₁ + b * l₁ * hlm₂ - (l₁ * l₂) * hab
    · match_scalars
      all_goals field_simp

/-- The times at which a point moving along a straight line lies in a convex set form a convex
set. -/
theorem convex_setOf_lineMap_mem {K : Set P} (hK : Convex ℝ K) (u v : P) :
    Convex ℝ {τ : ℝ | (1 - τ) • u + τ • v ∈ K} := by
  intro s hs t ht a b ha hb hab
  have e : (1 - (a • s + b • t)) • u + (a • s + b • t) • v =
      a • ((1 - s) • u + s • v) + b • ((1 - t) • u + t • v) := by
    obtain rfl : b = 1 - a := by linarith
    match_scalars
    all_goals simp
    ring
  show _ ∈ K
  rw [e]
  exact hK hs ht ha hb hab

end LowDimensionalTopology

/-
The path round a closed curve: the circle as a quotient of the line.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The path round a closed curve

A closed curve `γ : Circle → S` is run round by the path `t ↦ γ (exp (2 π t))` of period `1`.

* `MarkedSurface.circleExp_eq_iff`: two parameters give the same point of the circle exactly
  when they differ by an integer.
* `MarkedSurface.exists_mem_Ico_circleExp_eq`: every point of the circle has a parameter in each
  half-open interval of length `1`.
* `MarkedSurface.loopPath γ`: the path round the curve `γ`; for a simple closed curve two
  parameters give the same point exactly when they differ by an integer
  (`MarkedSurface.loopPath_eq_iff`), so the path is injective on every interval shorter than the
  period (`MarkedSurface.injOn_loopPath`).
-/

open Set
open scoped Real

noncomputable section

namespace MarkedSurface

/-! ### The circle as a quotient of the line -/

theorem circleExp_eq_iff {s t : ℝ} :
    Circle.exp (2 * π * s) = Circle.exp (2 * π * t) ↔ ∃ n : ℤ, s = t + n := by
  rw [Circle.exp_eq_exp]
  refine exists_congr fun n => ?_
  have h2 : (2 * π : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  constructor
  · intro h
    have h3 : 2 * π * s = 2 * π * (t + n) := by rw [h]; ring
    exact mul_left_cancel₀ h2 h3
  · intro h
    rw [h]
    ring

theorem circleExp_sub_intCast (t : ℝ) (n : ℤ) :
    Circle.exp (2 * π * (t - n)) = Circle.exp (2 * π * t) :=
  circleExp_eq_iff.2 ⟨-n, by push_cast; ring⟩

/-- Every point of the circle has a parameter in each half-open interval of length `1`. -/
theorem exists_mem_Ico_circleExp_eq (z : Circle) (lo : ℝ) :
    ∃ t ∈ Ico lo (lo + 1), Circle.exp (2 * π * t) = z := by
  obtain ⟨θ, -, rfl⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ z)
  have h2 : (2 * π : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  refine ⟨θ / (2 * π) - ⌊θ / (2 * π) - lo⌋, ⟨?_, ?_⟩, ?_⟩
  · linarith [Int.floor_le (θ / (2 * π) - lo)]
  · linarith [Int.lt_floor_add_one (θ / (2 * π) - lo)]
  · rw [circleExp_sub_intCast, mul_div_cancel₀ _ h2]

/-! ### The path round a closed curve -/

section Path

variable {S : Type*}

/-- The path round a closed curve `γ`: the map `t ↦ γ (exp (2 π t))`, of period `1`. -/
def loopPath (γ : Circle → S) (t : ℝ) : S :=
  γ (Circle.exp (2 * π * t))

theorem loopPath_sub_intCast (γ : Circle → S) (t : ℝ) (n : ℤ) :
    loopPath γ (t - n) = loopPath γ t :=
  congrArg γ (circleExp_sub_intCast t n)

theorem loopPath_add_one (γ : Circle → S) (t : ℝ) : loopPath γ (t + 1) = loopPath γ t := by
  have h := loopPath_sub_intCast γ (t + 1) 1
  rw [Int.cast_one, add_sub_cancel_right] at h
  exact h.symm

theorem loopPath_zero (γ : Circle → S) : loopPath γ 0 = γ 1 := by
  rw [loopPath, mul_zero, Circle.exp_zero]

theorem loopPath_eq_iff {γ : Circle → S} (hγ : Function.Injective γ) {s t : ℝ} :
    loopPath γ s = loopPath γ t ↔ ∃ n : ℤ, s = t + n := by
  rw [loopPath, loopPath, hγ.eq_iff, circleExp_eq_iff]

theorem loopPath_mem_range (γ : Circle → S) (t : ℝ) : loopPath γ t ∈ range γ :=
  mem_range_self _

/-- The path round a simple closed curve is injective on each interval shorter than the
period. -/
theorem injOn_loopPath {γ : Circle → S} (hγ : Function.Injective γ) {a b : ℝ}
    (hab : b - a < 1) : InjOn (loopPath γ) (Icc a b) := by
  intro s hs t ht h
  obtain ⟨n, hn⟩ := (loopPath_eq_iff hγ).1 h
  have h3 : (-1 : ℝ) < n := by linarith [hs.1, ht.2]
  have h4 : (n : ℝ) < 1 := by linarith [hs.2, ht.1]
  have h5 : -1 < n := by exact_mod_cast h3
  have h6 : n < 1 := by exact_mod_cast h4
  have h7 : n = 0 := by omega
  rw [hn, h7]
  simp

theorem continuous_loopPath [TopologicalSpace S] {γ : Circle → S} (hγ : Continuous γ) :
    Continuous (loopPath γ) :=
  hγ.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))

end Path

end MarkedSurface

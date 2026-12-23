/-
Polar coordinates with an angle that increases by a full turn.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

/-!
# Polar coordinates with a monotone angle

On every circle about the origin let an angle increase by a full turn over `[0, k]`.  The radius and
the parameter are polar coordinates, with the same identifications for every such angle.  An angle
with given values at the integers is linear between them.

## Main definitions

* `Surface.interpolate`: the piecewise linear function with given values.

## Main results

* `Surface.polar_eq_iff`: the identifications.
* `Surface.exists_polarAngle_eq`: the coordinates cover the disc.
-/

open Set Function Topology Filter Metric
open scoped Real

noncomputable section

namespace Surface

/-- The piecewise linear function with the values `a 0, …, a k` at `0, …, k`. -/
def interpolate (a : ℕ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  a 0 + ∑ j ∈ Finset.range k, (a (j + 1) - a j) * max 0 (min 1 (x - j))

theorem interpolate_natCast (a : ℕ → ℝ) {k m : ℕ} (hm : m ≤ k) :
    interpolate a k m = a m := by
  rw [interpolate, ← Finset.sum_range_add_sum_Ico _ hm,
    Finset.sum_congr rfl fun j hj => ?_,
    Finset.sum_eq_zero (s := Finset.Ico m k) fun j hj => ?_, add_zero,
    Finset.sum_range_sub a m]
  · ring
  · have : (m : ℝ) ≤ j := Nat.cast_le.2 (Finset.mem_Ico.1 hj).1
    rw [max_eq_left (by exact (min_le_right _ _).trans (by linarith)), mul_zero]
  · have : (j : ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.1 hj
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]

theorem strictMonoOn_interpolate {a : ℕ → ℝ} {k : ℕ} (ha : ∀ j < k, a j < a (j + 1)) :
    StrictMonoOn (interpolate a k) (Icc 0 k) := by
  intro x hx y hy hxy
  refine add_lt_add_of_le_of_lt le_rfl (Finset.sum_lt_sum (fun j hj => ?_) ?_)
  · exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (min_le_min le_rfl (by linarith)))
      (sub_nonneg.2 (ha j (Finset.mem_range.1 hj)).le)
  · have hfl : ⌊x⌋₊ < k := by
      rw [Nat.floor_lt hx.1]
      exact hxy.trans_le hy.2
    refine ⟨⌊x⌋₊, Finset.mem_range.2 hfl, mul_lt_mul_of_pos_left ?_ (sub_pos.2 (ha _ hfl))⟩
    have h1 := Nat.floor_le hx.1
    have h2 := Nat.lt_floor_add_one x
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    exact lt_max_of_lt_right (lt_min (by linarith) (by linarith))

theorem continuous_interpolate {X : Type*} [TopologicalSpace X] {a : ℕ → X → ℝ}
    (ha : ∀ j, Continuous (a j)) {k : ℕ} {x : X → ℝ} (hx : Continuous x) :
    Continuous fun p => interpolate (fun j => a j p) k (x p) :=
  (ha 0).add (continuous_finsetSum _ fun j _ => ((ha (j + 1)).sub (ha j)).mul
    (continuous_const.max (continuous_const.min (hx.sub continuous_const))))

variable {ρ : ℝ} {k : ℕ} {g : ℝ → ℝ → ℝ}

/-- Two points of polar coordinates with an angle that increases by a full turn are equal in the
same cases for every such angle. -/
theorem polar_eq_iff (hg : ∀ r ∈ Icc 0 ρ, StrictMonoOn (g r) (Icc 0 k))
    (hturn : ∀ r ∈ Icc 0 ρ, g r k = g r 0 + 2 * π) {r r' x x' : ℝ} (hr : r ∈ Icc 0 ρ)
    (hr' : r' ∈ Icc 0 ρ) (hx : x ∈ Icc (0 : ℝ) k) (hx' : x' ∈ Icc (0 : ℝ) k) :
    circleMap 0 r (g r x) = circleMap 0 r' (g r' x') ↔
      r = r' ∧ (r = 0 ∨ x = x' ∨ (x = 0 ∧ x' = k) ∨ (x = k ∧ x' = 0)) := by
  constructor
  · intro h
    obtain rfl : r = r' := by
      have := congrArg (‖·‖) h
      simpa [norm_circleMap_zero, abs_of_nonneg hr.1, abs_of_nonneg hr'.1] using this
    refine ⟨rfl, or_iff_not_imp_left.2 fun h0 => ?_⟩
    simp only [circleMap, zero_add, mul_right_inj' (Complex.ofReal_ne_zero.2 h0),
      Complex.exp_eq_exp_iff_exists_int] at h
    obtain ⟨n, hn⟩ := h
    have hn' : g r x = g r x' + n * (2 * π) := by
      have := congrArg Complex.im hn
      simpa using this
    have m1 := (hg r hr).monotoneOn (left_mem_Icc.2 (hx.1.trans hx.2)) hx hx.1
    have m2 := (hg r hr).monotoneOn hx (right_mem_Icc.2 (hx.1.trans hx.2)) hx.2
    have m3 := (hg r hr).monotoneOn (left_mem_Icc.2 (hx.1.trans hx.2)) hx' hx'.1
    have m4 := (hg r hr).monotoneOn hx' (right_mem_Icc.2 (hx.1.trans hx.2)) hx'.2
    have ht := hturn r hr
    have hlo : (-1 : ℝ) ≤ n := by nlinarith [Real.pi_pos]
    have hhi : (n : ℝ) ≤ 1 := by nlinarith [Real.pi_pos]
    rcases (show n = -1 ∨ n = 0 ∨ n = 1 by
      have h1 : (-1 : ℤ) ≤ n := by exact_mod_cast hlo
      have h2 : n ≤ 1 := by exact_mod_cast hhi
      omega) with rfl | rfl | rfl
    · push_cast at hn'
      exact Or.inr (Or.inl ⟨(hg r hr).injOn hx (left_mem_Icc.2 (hx.1.trans hx.2)) (by linarith),
        (hg r hr).injOn hx' (right_mem_Icc.2 (hx.1.trans hx.2)) (by linarith)⟩)
    · exact Or.inl ((hg r hr).injOn hx hx' (by simpa using hn'))
    · push_cast at hn'
      exact Or.inr (Or.inr ⟨(hg r hr).injOn hx (right_mem_Icc.2 (hx.1.trans hx.2)) (by linarith),
        (hg r hr).injOn hx' (left_mem_Icc.2 (hx.1.trans hx.2)) (by linarith)⟩)
  · rintro ⟨rfl, rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · simp [circleMap]
    · rfl
    · rw [hturn r hr, periodic_circleMap 0 r]
    · rw [hturn r hr, periodic_circleMap 0 r]

/-- Polar coordinates with such an angle cover the disc. -/
theorem exists_polarAngle_eq (hc : ∀ r ∈ Icc 0 ρ, ContinuousOn (g r) (Icc 0 k))
    (hturn : ∀ r ∈ Icc 0 ρ, g r k = g r 0 + 2 * π) {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    ∃ x ∈ Icc (0 : ℝ) k, circleMap 0 ‖z‖ (g ‖z‖ x) = z := by
  have hr : ‖z‖ ∈ Icc 0 ρ := ⟨norm_nonneg z, hz⟩
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos z.arg (g ‖z‖ 0)
  rw [zsmul_eq_mul] at hn
  obtain ⟨x, hx, hxn⟩ := intermediate_value_Icc (Nat.cast_nonneg k) (hc _ hr)
    (show z.arg + n * (2 * π) ∈ Icc (g ‖z‖ 0) (g ‖z‖ k) by
      rw [hturn _ hr]
      exact ⟨hn.1, hn.2.le⟩)
  refine ⟨x, hx, ?_⟩
  rw [hxn, (periodic_circleMap 0 ‖z‖).int_mul n, circleMap, zero_add,
    Complex.norm_mul_exp_arg_mul_I]

end Surface

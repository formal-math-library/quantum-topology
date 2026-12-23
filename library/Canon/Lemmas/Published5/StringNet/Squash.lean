import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# The line squashed to a half-line

A strictly increasing function on the line that fixes the numbers up to zero and carries the others
to numbers below one half. It has infinitely many affine pieces, but only finitely many near every
point.

## Main definitions

* `Published5.StringNet.squash`: the function.
-/

open Set Filter Topology

namespace Published5.StringNet

/-- The part of the function between `n` and `n + 1`. -/
noncomputable def squashStep (n : ℕ) (y : ℝ) : ℝ :=
  (1 / 2) ^ (n + 2) * min 1 (max 0 (y - n))

/-- The function that fixes the numbers up to zero and has the slope `2⁻ⁿ⁻²` from `n` to `n + 1`. -/
noncomputable def squash (y : ℝ) : ℝ :=
  min y 0 + ∑' n, squashStep n y

theorem squashStep_nonneg (n : ℕ) (y : ℝ) : 0 ≤ squashStep n y :=
  mul_nonneg (by positivity) (le_min zero_le_one (le_max_left _ _))

theorem squashStep_le (n : ℕ) (y : ℝ) : squashStep n y ≤ (1 / 2) ^ (n + 2) :=
  mul_le_of_le_one_right (by positivity) (min_le_left _ _)

theorem summable_half : Summable fun n : ℕ => (1 / 2 : ℝ) ^ (n + 2) :=
  (summable_nat_add_iff 2).2 summable_geometric_two

theorem summable_squashStep (y : ℝ) : Summable fun n => squashStep n y :=
  .of_nonneg_of_le (fun n => squashStep_nonneg n y) (fun n => squashStep_le n y) summable_half

theorem continuous_squash : Continuous squash := by
  refine (continuous_id.min continuous_const).add (continuous_tsum (fun n => ?_) summable_half
    fun n y => ?_)
  · unfold squashStep
    fun_prop
  · rw [Real.norm_of_nonneg (squashStep_nonneg n y)]
    exact squashStep_le n y

theorem monotone_squash : Monotone squash := fun y z h => by
  refine add_le_add (min_le_min_right _ h) ((summable_squashStep y).tsum_le_tsum (fun n => ?_)
    (summable_squashStep z))
  exact mul_le_mul_of_nonneg_left (min_le_min_left _ (max_le_max_left _ (by linarith)))
    (by positivity)

theorem squash_of_nonpos {y : ℝ} (hy : y ≤ 0) : squash y = y := by
  have h : ∀ n, squashStep n y = 0 := fun n => by
    rw [squashStep, max_eq_left (by linarith [n.cast_nonneg (α := ℝ)]), min_eq_right zero_le_one,
      mul_zero]
  rw [squash, min_eq_left hy]
  simp [h]

/-- The pieces above zero. -/
theorem squash_of_mem {m : ℕ} {y : ℝ} (hy : y ∈ Icc (m : ℝ) (m + 1)) :
    squash y = 1 / 2 - (1 / 2) ^ (m + 1) + (1 / 2) ^ (m + 2) * (y - m) := by
  have h0 : ∀ k : ℕ,
      ∑ n ∈ Finset.range k, (1 / 2 : ℝ) ^ (n + 2) = 1 / 2 - (1 / 2) ^ (k + 1) := fun k => by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have h1 : ∀ n ∈ Finset.range m, squashStep n y = (1 / 2) ^ (n + 2) := fun n hn => by
    have hn : (n : ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.1 hn
    rw [squashStep, max_eq_right (by linarith [hy.1]), min_eq_left (by linarith [hy.1]), mul_one]
  have h2 : ∀ n ∉ Finset.range (m + 1), squashStep n y = 0 := fun n hn => by
    have hn : (m : ℝ) + 1 ≤ n := by exact_mod_cast not_lt.1 fun h => hn (Finset.mem_range.2 h)
    rw [squashStep, max_eq_left (by linarith [hy.2]), min_eq_right zero_le_one, mul_zero]
  rw [squash, min_eq_right (m.cast_nonneg.trans hy.1), zero_add, tsum_eq_sum h2,
    Finset.sum_range_succ, Finset.sum_congr rfl h1, h0, squashStep,
    max_eq_right (by linarith [hy.1]), min_eq_right (by linarith [hy.2])]

theorem squash_lt_half (y : ℝ) : squash y < 1 / 2 := by
  rcases le_total y 0 with h | h
  · rw [squash_of_nonpos h]
    linarith
  · rw [squash_of_mem ⟨Nat.floor_le h, (Nat.lt_floor_add_one y).le⟩]
    have h1 := (Nat.lt_floor_add_one y).le
    have h2 : (0 : ℝ) < (1 / 2) ^ (⌊y⌋₊ + 2) := by positivity
    rw [pow_succ (1 / 2 : ℝ) (⌊y⌋₊ + 1)] at h2 ⊢
    nlinarith

theorem strictMono_squash : StrictMono squash := fun y z h => by
  rcases lt_or_ge y 0 with hy | hy
  · have h' : y < min z 0 := lt_min h hy
    refine ((squash_of_nonpos hy.le).trans_lt h').trans_le ?_
    rw [← squash_of_nonpos (min_le_right z 0)]
    exact monotone_squash (min_le_left _ _)
  · have h' : y < min z (⌊y⌋₊ + 1) := lt_min h (Nat.lt_floor_add_one y)
    refine lt_of_lt_of_le ?_ (monotone_squash (min_le_left z (⌊y⌋₊ + 1)))
    rw [squash_of_mem ⟨Nat.floor_le hy, (Nat.lt_floor_add_one y).le⟩,
      squash_of_mem ⟨(Nat.floor_le hy).trans h'.le, min_le_right _ _⟩]
    have h2 : (0 : ℝ) < (1 / 2) ^ (⌊y⌋₊ + 2) := by positivity
    nlinarith

/-- Near every point there are only finitely many pieces. -/
theorem exists_pieces_squash (y : ℝ) : ∃ u ∈ 𝓝 y, ∃ A : Finset (ℝ × ℝ), (∀ p ∈ A, 0 < p.1) ∧
    ∀ z ∈ u, ∃ p ∈ A, squash z = p.1 * z + p.2 := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt y
  refine ⟨Iio (N : ℝ), Iio_mem_nhds hN, insert (1, 0) ((Finset.range N).image fun m : ℕ =>
    ((1 / 2) ^ (m + 2), 1 / 2 - (1 / 2) ^ (m + 1) - (1 / 2) ^ (m + 2) * m)), fun p hp => ?_,
    fun z hz => ?_⟩
  · rcases Finset.mem_insert.1 hp with rfl | hp
    · exact one_pos
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hp
      positivity
  · rcases le_total z 0 with h | h
    · exact ⟨_, Finset.mem_insert_self _ _, (squash_of_nonpos h).trans (by ring)⟩
    · refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.2
        ((Nat.floor_lt h).2 hz))), ?_⟩
      rw [squash_of_mem ⟨Nat.floor_le h, (Nat.lt_floor_add_one z).le⟩]
      ring

end Published5.StringNet

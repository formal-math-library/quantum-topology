/-
The coordinates of the line modulo the integers used to plumb two bands in the plane.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.Plumbing.Profiles
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Coordinates modulo the integers for the plumbing of two bands

The immersion of the plumbing of two bands in the twice-punctured disc is invariant under the
integer lattice.  It is written in the two coordinates of the line modulo the integers of this
file, which are affine near every point where they are continuous.

## Main definitions

* `Skein.TwicePuncturedDisc.Plumbing.offInt`, `Skein.TwicePuncturedDisc.Plumbing.offHalf`: the
  signed distances of a real number to the nearest integer and to the nearest half-integer.
-/

open Real
open scoped ContDiff Real Topology

noncomputable section

namespace Skein.TwicePuncturedDisc.Plumbing

/-! ### Coordinates modulo the integers -/

/-- The signed distance of a real number to the nearest integer. -/
def offInt (x : ℝ) : ℝ :=
  x - round x

/-- The signed distance of a real number to the nearest half-integer. -/
def offHalf (x : ℝ) : ℝ :=
  offInt (x - 1 / 2)

/-- The signed distance to the nearest integer is invariant under translations by integers. -/
theorem offInt_add_intCast (x : ℝ) (n : ℤ) : offInt (x + n) = offInt x := by
  simp [offInt, round_add_intCast]

/-- The signed distance to the nearest half-integer is invariant under translations by integers. -/
theorem offHalf_add_intCast (x : ℝ) (n : ℤ) : offHalf (x + n) = offHalf x := by
  rw [offHalf, offHalf, ← offInt_add_intCast (x - 1 / 2) n]
  congr 1
  ring

/-- The distance of a real number to the nearest integer is at most `1/2`. -/
theorem abs_offInt_le (x : ℝ) : |offInt x| ≤ 1 / 2 := abs_sub_round x

/-- The distance of a real number to the nearest half-integer is at most `1/2`. -/
theorem abs_offHalf_le (x : ℝ) : |offHalf x| ≤ 1 / 2 := abs_offInt_le _

/-- A real number at distance less than `1/2` from the integer `k` has signed distance `x - k`
to the nearest integer. -/
theorem offInt_of_abs_lt {x : ℝ} {k : ℤ} (h : |x - k| < 1 / 2) : offInt x = x - k := by
  have h' := abs_lt.1 h
  have : round x = k := by
    rw [round_eq_iff]
    constructor <;> linarith [h'.1, h'.2]
  rw [offInt, this]

/-- A real number at distance less than `1/2` from the half-integer `k + 1/2` has signed distance
`x - (k + 1/2)` to the nearest half-integer. -/
theorem offHalf_of_abs_lt {x : ℝ} {k : ℤ} (h : |x - (k + 1 / 2)| < 1 / 2) :
    offHalf x = x - (k + 1 / 2) := by
  rw [offHalf, offInt_of_abs_lt (k := k) (by rwa [sub_sub, add_comm (1 / 2 : ℝ)])]
  ring

/-- A real number differs from its signed distance to the nearest integer by an integer. -/
theorem exists_eq_offInt_add (x : ℝ) : ∃ k : ℤ, x = offInt x + k :=
  ⟨round x, by simp [offInt]⟩

/-- A real number differs from its signed distance to the nearest half-integer by a
half-integer. -/
theorem exists_eq_offHalf_add (x : ℝ) : ∃ k : ℤ, x = offHalf x + (k + 1 / 2) :=
  ⟨round (x - 1 / 2), by simp only [offHalf, offInt]; ring⟩

/-- Near a real number which is not half-way between two integers, the signed distance to the
nearest integer is the distance to a fixed integer. -/
theorem offInt_eventuallyEq {x : ℝ} (h : |offInt x| < 1 / 2) :
    offInt =ᶠ[𝓝 x] fun y => y - round x := by
  have h' := abs_lt.1 h
  have hmem : Set.Ioo ((round x : ℝ) - 1 / 2) (round x + 1 / 2) ∈ 𝓝 x :=
    Ioo_mem_nhds (by unfold offInt at h'; linarith [h'.1]) (by unfold offInt at h'; linarith [h'.2])
  filter_upwards [hmem] with y hy
  exact offInt_of_abs_lt (abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)

/-- Near a real number which is not an integer, the signed distance to the nearest half-integer
is the distance to a fixed half-integer. -/
theorem offHalf_eventuallyEq {x : ℝ} (h : |offHalf x| < 1 / 2) :
    offHalf =ᶠ[𝓝 x] fun y => y - 1 / 2 - round (x - 1 / 2) := by
  have h1 : Filter.Tendsto (fun y : ℝ => y - 1 / 2) (𝓝 x) (𝓝 (x - 1 / 2)) :=
    (continuous_id.sub continuous_const).tendsto x
  exact h1.eventually (offInt_eventuallyEq (x := x - 1 / 2) h)

/-- On the upper half of a band about a half-integer, the signed distance to the nearest integer
is the signed distance to the nearest half-integer minus `1/2`. -/
theorem offInt_of_offHalf_pos {x : ℝ} (h : 0 < offHalf x) : offInt x = offHalf x - 1 / 2 := by
  obtain ⟨k, hk⟩ := exists_eq_offHalf_add x
  have h2 := abs_le.1 (abs_offHalf_le x)
  have h3 : |x - ((k + 1 : ℤ) : ℝ)| < 1 / 2 := by
    push_cast
    rw [abs_lt]
    constructor <;> linarith [h2.1, h2.2]
  rw [offInt_of_abs_lt h3]
  push_cast
  linarith

/-- On the lower half of a band about a half-integer, the signed distance to the nearest integer
is the signed distance to the nearest half-integer plus `1/2`. -/
theorem offInt_of_offHalf_neg {x : ℝ} (h : offHalf x < 0) (h' : -(1 / 2) < offHalf x) :
    offInt x = offHalf x + 1 / 2 := by
  obtain ⟨k, hk⟩ := exists_eq_offHalf_add x
  have h3 : |x - (k : ℝ)| < 1 / 2 := by
    rw [abs_lt]
    constructor <;> linarith
  rw [offInt_of_abs_lt h3]
  linarith

/-- The distances of a real number to the nearest integer and to the nearest half-integer add up
to `1/2`. -/
theorem abs_offInt_add_abs_offHalf (x : ℝ) : |offInt x| + |offHalf x| = 1 / 2 := by
  obtain ⟨k, hk⟩ := exists_eq_offHalf_add x
  have h2 := abs_le.1 (abs_offHalf_le x)
  rcases lt_trichotomy (offHalf x) 0 with h | h | h
  · rcases h2.1.lt_or_eq with h' | h'
    · rw [offInt_of_offHalf_neg h h', abs_of_neg h, abs_of_nonneg (by linarith)]
      ring
    · have h3 : |x - ((k : ℤ) : ℝ)| < 1 / 2 := by
        rw [abs_lt]
        constructor <;> linarith
      rw [offInt_of_abs_lt h3, ← h', abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have : x - (k : ℝ) = 0 := by linarith
      rw [this]
      simp
  · have h3 : round x = k + 1 := by
      rw [round_eq_iff]
      push_cast
      constructor <;> linarith
    rw [offInt, h3, h]
    push_cast
    have : x - ((k : ℝ) + 1) = -(1 / 2) := by linarith
    rw [this, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    simp
  · rw [offInt_of_offHalf_pos h, abs_of_pos h, abs_of_nonpos (by linarith)]
    ring

/-- The signed distance to the nearest integer is smooth at a real number which is not half-way
between two integers. -/
theorem contDiffAt_offInt {x : ℝ} (h : |offInt x| < 1 / 2) : ContDiffAt ℝ ∞ offInt x :=
  (contDiff_id.sub contDiff_const).contDiffAt.congr_of_eventuallyEq (offInt_eventuallyEq h)

/-- The signed distance to the nearest half-integer is smooth at a real number which is not an
integer. -/
theorem contDiffAt_offHalf {x : ℝ} (h : |offHalf x| < 1 / 2) : ContDiffAt ℝ ∞ offHalf x :=
  ((contDiff_id.sub contDiff_const).sub contDiff_const).contDiffAt.congr_of_eventuallyEq
    (offHalf_eventuallyEq h)

end Skein.TwicePuncturedDisc.Plumbing

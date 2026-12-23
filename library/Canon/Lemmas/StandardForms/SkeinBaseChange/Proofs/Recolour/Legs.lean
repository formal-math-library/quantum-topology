/-
The places and the curves of the legs of the standard expression of a coupon.
-/
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.TubeSystem

/-!
# The legs of a standard coupon

The places of the entries of a row that is bracketed to the right are disjoint strips of the
square in increasing order, and the legs of the standard expression of a coupon are curves in
the middle plane over these places.

## Main definitions

* `StandardForms.SkeinBaseChange.legColumn`: the second coordinate over which a leg stands.
* `StandardForms.SkeinBaseChange.standardLeg`: the second coordinate of a standard leg at a
  height.
* `StandardForms.SkeinBaseChange.legStart`: the height at which a standard leg meets the square.
-/

open Set RibbonGraphB RibbonDiagramB
open scoped ContDiff

noncomputable section

namespace StandardForms.SkeinBaseChange

/-- The second coordinate of the points of a place depends affinely on that of the square. -/
theorem app_listPlace_snd : ∀ (n i : ℕ) (a v : ℝ),
    ((listPlace n i).app (a, v)).2 = ((listPlace n i).app (1 / 2, 1 / 2)).2 +
      (listPlace n i).2.2.2 * (v - 1 / 2) ∧ 0 < (listPlace n i).2.2.2
  | 0, i, a, v => by simp [listPlace, Block.app_snd, Block.one]
  | 1, i, a, v => by simp [listPlace, Block.app_snd, Block.one]
  | n + 2, 0, a, v => by
      simp only [listPlace, Block.comp_one, Block.app_snd, Block.lHalf, Block.rect]
      norm_num
      ring
  | n + 2, i + 1, a, v => by
      obtain ⟨h, hk⟩ := app_listPlace_snd (n + 1) i a v
      refine ⟨?_, ?_⟩
      · simp only [listPlace, Block.app_comp]
        simp only [Block.rHalf, Block.app_rect, h]
        simp [Block.comp, Block.rect, Block.lin]
        ring
      · simp [listPlace, Block.comp, Block.rHalf, Block.rect, Block.lin]
        positivity

/-- The places lie inside the square. -/
theorem app_listPlace_mem : ∀ (n i : ℕ) (a : ℝ) {v : ℝ}, v ∈ Ioo (0 : ℝ) 1 →
    ((listPlace n i).app (a, v)).2 ∈ Ioo (0 : ℝ) 1
  | 0, _, a, v, hv => by simpa [listPlace] using hv
  | 1, _, a, v, hv => by simpa [listPlace] using hv
  | n + 2, 0, a, v, hv => by
      simp only [listPlace, Block.app_comp, Block.app_one, Block.lHalf, Block.app_rect]
      constructor <;> linarith [hv.1, hv.2]
  | n + 2, i + 1, a, v, hv => by
      have h := app_listPlace_mem (n + 1) i a hv
      simp only [listPlace, Block.app_comp, Block.rHalf, Block.app_rect]
      constructor <;> linarith [h.1, h.2]

/-- The places come in increasing order and do not overlap. -/
theorem app_listPlace_lt : ∀ {n i j : ℕ}, i < j → j < n → ∀ (a a' : ℝ) {v v' : ℝ},
    v ∈ Ioo (0 : ℝ) 1 → v' ∈ Ioo (0 : ℝ) 1 →
    ((listPlace n i).app (a, v)).2 < ((listPlace n j).app (a', v')).2
  | 0, _, _, _, h, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | 1, i, j, hij, h, _, _, _, _, _, _ => by omega
  | n + 2, 0, j + 1, _, _, a, a', v, v', hv, hv' => by
      have h := app_listPlace_mem (n + 1) j a' hv'
      simp only [listPlace, Block.app_comp, Block.app_one, Block.lHalf, Block.rHalf,
        Block.app_rect]
      linarith [h.1, hv.2]
  | n + 2, i + 1, j + 1, hij, h, a, a', v, v', hv, hv' => by
      have := app_listPlace_lt (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ h) a a' hv hv'
      simp only [listPlace, Block.app_comp, Block.rHalf, Block.app_rect]
      linarith

/-- The second coordinate over which the leg `i` of `n` stands. -/
def legColumn (n i : ℕ) : ℝ :=
  ((listPlace n i).app (1 / 2, 1 / 2)).2

/-- The second coordinate of the standard leg over `y` at the height `z`. -/
def standardLeg (top : Bool) (y z : ℝ) : ℝ :=
  y + (if top then 1 - smoothStep (1 / 3) (2 / 3) (12 * z - 5)
    else smoothStep (1 / 3) (2 / 3) (12 * z - 3)) * (1 / 4 - y / 2)

/-- The height at which a standard leg meets the square of its coupon. -/
def legStart (top : Bool) : ℝ :=
  if top then 5 / 12 else 1 / 3

/-- The columns of the legs lie inside the square. -/
theorem legColumn_mem (n i : ℕ) : legColumn n i ∈ Ioo (0 : ℝ) 1 :=
  app_listPlace_mem n i _ (by norm_num)

/-- The columns of the legs increase. -/
theorem legColumn_lt {n i j : ℕ} (hij : i < j) (hj : j < n) : legColumn n i < legColumn n j :=
  app_listPlace_lt hij hj _ _ (by norm_num) (by norm_num)

/-- Standard legs depend smoothly on the height. -/
theorem contDiff_standardLeg (top : Bool) (y : ℝ) : ContDiff ℝ ∞ (standardLeg top y) := by
  have h : ∀ k : ℝ, ContDiff ℝ ∞ fun z : ℝ => smoothStep (1 / 3) (2 / 3) (12 * z - k) := fun k =>
    (contDiff_smoothStep _ _).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  cases top
  · exact contDiff_const.add ((h 3).mul contDiff_const)
  · exact contDiff_const.add ((contDiff_const.sub (h 5)).mul contDiff_const)

/-- Standard legs keep their order. -/
theorem standardLeg_lt (top : Bool) (z : ℝ) {y y' : ℝ} (h : y < y') :
    standardLeg top y z < standardLeg top y' z := by
  simp only [standardLeg]
  set u := (if top then 1 - smoothStep (1 / 3) (2 / 3) (12 * z - 5)
    else smoothStep (1 / 3) (2 / 3) (12 * z - 3)) with hu
  have hu1 : u ≤ 1 := by
    rw [hu]
    cases top <;> simp [smoothStep_le_one, smoothStep_nonneg]
  nlinarith [mul_le_mul_of_nonneg_right hu1 (sub_pos.2 h).le]

/-- Standard legs stay inside the square. -/
theorem standardLeg_mem (top : Bool) (z : ℝ) {y : ℝ} (h : y ∈ Ioo (0 : ℝ) 1) :
    standardLeg top y z ∈ Ioo (0 : ℝ) 1 := by
  simp only [standardLeg]
  set u := (if top then 1 - smoothStep (1 / 3) (2 / 3) (12 * z - 5)
    else smoothStep (1 / 3) (2 / 3) (12 * z - 3)) with hu
  have hu1 : u ∈ Icc (0 : ℝ) 1 := by
    rw [hu]
    cases top <;> simp [smoothStep_le_one, smoothStep_nonneg]
  constructor <;> nlinarith [hu1.1, hu1.2, h.1, h.2]

/-- At the square a standard leg stands over the middle half. -/
theorem standardLeg_legStart (top : Bool) (y : ℝ) :
    standardLeg top y (legStart top) = 1 / 4 + y / 2 := by
  cases top
  · simp only [standardLeg, legStart, Bool.false_eq_true, if_false]
    rw [smoothStep_of_ge (by norm_num) (by norm_num)]
    ring
  · simp only [standardLeg, legStart, if_true]
    rw [smoothStep_of_le (by norm_num) (by norm_num)]
    ring

/-- A little away from the square a standard leg is vertical over its column. -/
theorem standardLeg_vertical (top : Bool) (y : ℝ) {z : ℝ}
    (h : if top then 17 / 36 ≤ z else z ≤ 5 / 18) : standardLeg top y z = y := by
  cases top
  · simp only [Bool.false_eq_true, if_false] at h
    simp only [standardLeg, Bool.false_eq_true, if_false]
    rw [smoothStep_of_le (by norm_num) (by linarith)]
    ring
  · simp only [if_true] at h
    simp only [standardLeg, if_true]
    rw [smoothStep_of_ge (by norm_num) (by linarith)]
    ring

end StandardForms.SkeinBaseChange

end

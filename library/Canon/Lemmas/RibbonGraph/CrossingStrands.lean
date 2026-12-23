/-
Two ribbons that cross: the moving points of a crossing of two strands in the square.
-/
import Canon.Lemmas.RibbonGraph.StructureDiagrams

/-!
# Two crossing strands

Two points of the square that exchange their places, the first passing in front of the second,
sweep out a ribbon diagram of two ribbons without coupons: a crossing.

## Main definitions

* `RibbonGraphB.crossPos`: the position of one of the two points at a time.
* `RibbonGraphB.crossPoints`: the two moving points.
-/

open Set
open scoped ContDiff

universe u

noncomputable section

namespace RibbonGraphB

/-- The position at the time `t` of a point that moves across the square: for `σ = 1` from
`(1 / 2, 1 / 4)` to `(1 / 2, 3 / 4)` through the front half `x > 1 / 2`, and for `σ = -1` from
`(1 / 2, 3 / 4)` to `(1 / 2, 1 / 4)` through the back half `x < 1 / 2`. The point leaves the
line `x = 1 / 2` between the times `1 / 9` and `2 / 9`, changes its second coordinate between
the times `1 / 3` and `2 / 3`, and comes back to the line between the times `7 / 9` and
`8 / 9`. -/
def crossPos (σ t : ℝ) : ℝ × ℝ :=
  (1 / 2 + σ * ((smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 4),
    1 / 2 + σ * (smoothStep (1 / 3) (2 / 3) t / 2 - 1 / 4))

theorem contDiff_crossPos (σ : ℝ) : ContDiff ℝ ∞ (crossPos σ) :=
  (contDiff_const.add (contDiff_const.mul
    (((contDiff_smoothStep _ _).sub (contDiff_smoothStep _ _)).div_const _))).prodMk
    (contDiff_const.add (contDiff_const.mul
      (((contDiff_smoothStep _ _).div_const _).sub contDiff_const)))

/-- Up to the time `1 / 9` the point rests. -/
theorem crossPos_of_le (σ : ℝ) {t : ℝ} (h : t ≤ 1 / 9) :
    crossPos σ t = (1 / 2, 1 / 2 - σ / 4) := by
  simp only [crossPos, smoothStep_of_le (by norm_num : (1 / 9 : ℝ) < 2 / 9) h,
    smoothStep_of_le (by norm_num : (7 / 9 : ℝ) < 8 / 9) (by linarith : t ≤ 7 / 9),
    smoothStep_of_le (by norm_num : (1 / 3 : ℝ) < 2 / 3) (by linarith : t ≤ 1 / 3)]
  exact Prod.ext (by simp) (by show (1 : ℝ) / 2 + σ * (0 / 2 - 1 / 4) = 1 / 2 - σ / 4; ring)

/-- From the time `8 / 9` on the point rests. -/
theorem crossPos_of_ge (σ : ℝ) {t : ℝ} (h : 8 / 9 ≤ t) :
    crossPos σ t = (1 / 2, 1 / 2 + σ / 4) := by
  simp only [crossPos, smoothStep_of_ge (by norm_num : (1 / 9 : ℝ) < 2 / 9)
      (by linarith : 2 / 9 ≤ t),
    smoothStep_of_ge (by norm_num : (7 / 9 : ℝ) < 8 / 9) h,
    smoothStep_of_ge (by norm_num : (1 / 3 : ℝ) < 2 / 3) (by linarith : 2 / 3 ≤ t)]
  exact Prod.ext (by simp) (by show (1 : ℝ) / 2 + σ * (1 / 2 - 1 / 4) = 1 / 2 + σ / 4; ring)

/-- At the time `1 / 2` the point is over the middle line `y = 1 / 2`, at the distance `1 / 4`
from the line `x = 1 / 2`. -/
theorem crossPos_half (σ : ℝ) : crossPos σ (1 / 2) = (1 / 2 + σ / 4, 1 / 2) := by
  simp only [crossPos, smoothStep_of_ge (by norm_num : (1 / 9 : ℝ) < 2 / 9)
      (by norm_num : (2 / 9 : ℝ) ≤ 1 / 2),
    smoothStep_of_le (by norm_num : (7 / 9 : ℝ) < 8 / 9) (by norm_num : (1 / 2 : ℝ) ≤ 7 / 9),
    smoothStep_half (by norm_num : (1 / 3 : ℝ) < 2 / 3) (by norm_num : (1 / 3 : ℝ) + 2 / 3 = 1)]
  exact Prod.ext (by show (1 : ℝ) / 2 + σ * ((1 - 0) / 4) = 1 / 2 + σ / 4; ring)
    (by show (1 : ℝ) / 2 + σ * (1 / 2 / 2 - 1 / 4) = 1 / 2; ring)

/-- The two points are over the same second coordinate only at the time `1 / 2`. -/
theorem eq_half_of_crossPos_snd_eq {t : ℝ} (h : (crossPos 1 t).2 = (crossPos (-1) t).2) :
    t = 1 / 2 := by
  simp only [crossPos] at h
  have h2 : smoothStep (1 / 3) (2 / 3) t = 1 / 2 := by linarith
  rcases lt_trichotomy t (1 / 2) with ht | ht | ht
  · exact absurd h2 (ne_of_lt (smoothStep_third_lt_half ht))
  · exact ht
  · exact absurd h2 (ne_of_gt (half_lt_smoothStep_third ht))

/-- The two points never meet. -/
theorem crossPos_ne (t : ℝ) : crossPos 1 t ≠ crossPos (-1) t := by
  intro h
  have ht := eq_half_of_crossPos_snd_eq (congrArg Prod.snd h)
  rw [ht, crossPos_half, crossPos_half] at h
  have h1 := congrArg Prod.fst h
  norm_num at h1

/-- The points stay in the open square. -/
theorem crossPos_mem_openSquare {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (t : ℝ) :
    crossPos σ t ∈ openSquare := by
  have a0 := smoothStep_nonneg (1 / 9) (2 / 9) t
  have a1 := smoothStep_le_one (1 / 9) (2 / 9) t
  have b0 := smoothStep_nonneg (7 / 9) (8 / 9) t
  have b1 := smoothStep_le_one (7 / 9) (8 / 9) t
  have c0 := smoothStep_nonneg (1 / 3) (2 / 3) t
  have c1 := smoothStep_le_one (1 / 3) (2 / 3) t
  simp only [openSquare, crossPos, mem_prod, mem_Ioo]
  rcases hσ with rfl | rfl <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Two crossing strands: the point of colour `X` moves from `(1 / 2, 1 / 4)` to
`(1 / 2, 3 / 4)` through the front half of the square, the point of colour `Y` from
`(1 / 2, 3 / 4)` to `(1 / 2, 1 / 4)` through the back half; both are framed by the first
coordinate direction and directed upwards. -/
def crossPoints {C : Type u} (X Y : C) : MovingPoints (Fin 2) C where
  pos i := crossPos (![1, -1] i)
  frame _ _ := (1, 0)
  colour := ![X, Y]
  dir _ := true
  pos_contDiff i := contDiff_crossPos _
  frame_contDiff _ := contDiff_const
  pos_mem i t := crossPos_mem_openSquare (by fin_cases i <;> simp) t
  frame_ne_zero _ _ := by simp
  pos_injective i j t h := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h (crossPos_ne t)
    · exact absurd h.symm (crossPos_ne t)
    · rfl
  const_near := ⟨1 / 9, by norm_num, fun i t =>
    ⟨fun ht => ⟨by rw [crossPos_of_le _ ht, crossPos_of_le _ (by norm_num)], rfl⟩,
      fun ht => ⟨by rw [crossPos_of_ge _ (by linarith), crossPos_of_ge _ (by norm_num)], rfl⟩⟩⟩

end RibbonGraphB

end

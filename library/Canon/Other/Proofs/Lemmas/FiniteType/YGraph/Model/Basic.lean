import Canon.Other.Proofs.FiniteType.HomologySphere.YGraph
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Track

/-!
# The loop of the local model of a Y-graph

Among three points at the standard positions the middle one runs round the outer neighbours in
turn, along four circles, while the outer ones rest. This is the track that surgery on the
standard six-component link inserts into three parallel lines.

## Main definitions

* `Canon.YGraphModel.circleLoop`: the loop of the middle point.
* `Canon.YGraphModel.middlePoint`: the motion of three points of which only the middle one moves.
-/

noncomputable section

open Real
open scoped ContDiff

namespace Canon.YGraphModel

/-- From time `0` to time `1` once round the circle about `(c, 0)` through `(2, 0)`, against the
clock for `σ = 1` and with it for `σ = -1`. -/
def turnLoop (c σ t : ℝ) : ℝ × ℝ :=
  (c + (2 - c) * cos (σ * (2 * π * smoothTransition t)),
    (2 - c) * sin (σ * (2 * π * smoothTransition t)))

theorem contDiff_turnLoop (c σ : ℝ) : ContDiff ℝ ∞ (turnLoop c σ) := by
  have h : ContDiff ℝ ∞ fun t => σ * (2 * π * smoothTransition t) :=
    contDiff_const.mul (contDiff_const.mul smoothTransition.contDiff)
  exact (contDiff_const.add (contDiff_const.mul h.cos)).prodMk (contDiff_const.mul h.sin)

theorem turnLoop_of_le_zero (c σ : ℝ) {t : ℝ} (ht : t ≤ 0) : turnLoop c σ t = (2, 0) := by
  simp [turnLoop, smoothTransition.zero_of_nonpos ht]

theorem turnLoop_of_one_le (c : ℝ) (k : ℤ) {t : ℝ} (ht : 1 ≤ t) : turnLoop c k t = (2, 0) := by
  have hc : cos (k * (2 * π)) = 1 := cos_int_mul_two_pi k
  have hs : sin (k * (2 * π)) = 0 := by
    rw [show (k : ℝ) * (2 * π) = ((2 * k : ℤ) : ℝ) * π by push_cast; ring, sin_int_mul_pi]
  rw [turnLoop, smoothTransition.one_of_one_le ht, mul_one, hc, hs, mul_one, mul_zero,
    add_sub_cancel]

/-- The loop of the middle point: four quarters of the time, each once round a neighbour. -/
def circleLoop (t : ℝ) : ℝ × ℝ :=
  turnLoop 3 (1 : ℤ) (4 * t) + turnLoop 1 (-1 : ℤ) (4 * t - 1) + turnLoop 3 (-1 : ℤ) (4 * t - 2) +
    turnLoop 1 (1 : ℤ) (4 * t - 3) - (3 : ℝ) • ((2, 0) : ℝ × ℝ)

theorem contDiff_circleLoop : ContDiff ℝ ∞ circleLoop :=
  (((((contDiff_turnLoop _ _).comp (contDiff_const.mul contDiff_id)).add
    ((contDiff_turnLoop _ _).comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).add
    ((contDiff_turnLoop _ _).comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).add
    ((contDiff_turnLoop _ _).comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).sub
    contDiff_const

theorem circleLoop_of_le_zero {t : ℝ} (ht : t ≤ 0) : circleLoop t = (2, 0) := by
  rw [circleLoop, turnLoop_of_le_zero _ _ (by linarith), turnLoop_of_le_zero _ _ (by linarith),
    turnLoop_of_le_zero _ _ (by linarith), turnLoop_of_le_zero _ _ (by linarith)]
  norm_num

theorem circleLoop_of_one_le {t : ℝ} (ht : 1 ≤ t) : circleLoop t = (2, 0) := by
  rw [circleLoop, turnLoop_of_one_le _ _ (by linarith), turnLoop_of_one_le _ _ (by linarith),
    turnLoop_of_one_le _ _ (by linarith), turnLoop_of_one_le _ _ (by linarith)]
  norm_num

/-- Three points: the middle one moves along `γ`, the others rest at the standard positions. -/
def middlePoint (γ : ℝ → ℝ × ℝ) (q : Fin 3) (t : ℝ) : ℝ × ℝ :=
  if q = 1 then γ t else StrandSystem.base q

end Canon.YGraphModel

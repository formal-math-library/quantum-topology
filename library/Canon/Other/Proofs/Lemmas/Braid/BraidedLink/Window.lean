import Canon.Other.Proofs.Lemmas.Knot.CapMoves
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cut-offs for the twist of a braided component

Periodic functions that are constant on fixed windows of parameters around the integers and on
the rest of the line: a cut-off and the angle of a number of full turns.
-/

noncomputable section

open scoped ContDiff Topology
open Real Set Filter

namespace Canon.BraidTwist

/-- A function of period one that is `1` within `a` of the integers and `0` farther than `b`
from them. -/
def cutoff (a b t : ℝ) : ℝ :=
  smoothTransition ((cos (2 * π * t) - cos (2 * π * b)) / (cos (2 * π * a) - cos (2 * π * b)))

variable {a b t : ℝ}

lemma contDiff_cutoff : ContDiff ℝ ∞ (cutoff a b) :=
  smoothTransition.contDiff.comp (by fun_prop)

lemma periodic_cutoff : Function.Periodic (cutoff a b) 1 := fun t => by
  simp [cutoff, mul_add, cos_add_two_pi]

lemma cutoff_sub_int (k : ℤ) : cutoff a b (t - k) = cutoff a b t := by
  simpa using periodic_cutoff.sub_int_mul_eq k (x := t)

lemma cos_sub_cos_pos (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1 / 2) :
    0 < cos (2 * π * a) - cos (2 * π * b) := by
  have hp := pi_pos
  exact sub_pos.2 (cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith))

lemma cutoff_eq_one (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1 / 2) (ht : |t| ≤ a) :
    cutoff a b t = 1 := by
  refine smoothTransition.one_of_one_le ((one_le_div (cos_sub_cos_pos ha hab hb)).2 ?_)
  have hp := pi_pos
  have h : cos (2 * π * a) ≤ cos (2 * π * |t|) :=
    cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
  rw [show 2 * π * |t| = |2 * π * t| by rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)],
    cos_abs] at h
  linarith

lemma cutoff_eq_zero (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1 / 2) (ht : t ∈ Icc b (1 - b)) :
    cutoff a b t = 0 := by
  refine smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg ?_ (cos_sub_cos_pos ha hab hb).le)
  have hp := pi_pos
  have hb0 : 0 ≤ b := ha.trans hab.le
  rcases le_total t (1 / 2) with h | h
  · exact sub_nonpos.2 (cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith)
      (by nlinarith [ht.1]))
  · rw [show cos (2 * π * t) = cos (2 * π * (1 - t)) by
      rw [mul_sub, mul_one, cos_two_pi_sub]]
    exact sub_nonpos.2 (cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith)
      (by nlinarith [ht.2]))

lemma cutoff_mem : cutoff a b t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

lemma cutoff_eq_zero' (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1 / 2) (h1 : b ≤ |t|)
    (h2 : |t| ≤ 1 / 2) : cutoff a b t = 0 := by
  have h : cutoff a b |t| = cutoff a b t := by
    rcases abs_choice t with e | e <;> simp [e, cutoff]
  rw [← h]
  exact cutoff_eq_zero ha hab hb ⟨h1, by linarith⟩

/-- The angle of `N` full turns, made within `1 / 10` of each integer. -/
def angle (N : ℕ) (t : ℝ) : ℝ := N * (2 * π) * CapMoves.stair (t + 1 / 2)

variable {N : ℕ}

lemma contDiff_angle : ContDiff ℝ ∞ (angle N) :=
  contDiff_const.mul (CapMoves.contDiff_stair.comp (contDiff_id.add contDiff_const))

lemma angle_add_one (t : ℝ) : angle N (t + 1) = angle N t + (N : ℤ) * (2 * π) := by
  simp only [angle, show t + 1 + 1 / 2 = t + 1 / 2 + 1 by ring, CapMoves.stair_add_one]
  push_cast
  ring

lemma deriv_angle_nonneg (t : ℝ) : 0 ≤ deriv (angle N) t := by
  have hd : HasDerivAt (angle N)
      (N * (2 * π) * deriv CapMoves.stair (t + 1 / 2)) t :=
    ((CapMoves.contDiff_stair.differentiable (by simp) _).hasDerivAt.comp_add_const t
      (1 / 2)).const_mul _
  rw [hd.deriv]
  have := CapMoves.deriv_stair_nonneg (t + 1 / 2)
  positivity

/-- Away from the windows the angle is a whole number of turns. -/
lemma exists_angle_eq (h1 : 1 / 10 ≤ |t|) (h2 : |t| < 9 / 10) :
    ∃ j : ℤ, angle N t = j * (2 * π) := by
  have hs := abs_lt.1 h2
  rw [angle, CapMoves.stair_eq (n := 0) (by constructor <;> push_cast <;> linarith)]
  rcases le_abs'.1 h1 with h | h
  · refine ⟨0, ?_⟩
    rw [smoothTransition.zero_of_nonpos (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨N, ?_⟩
    rw [smoothTransition.one_of_one_le (by push_cast; linarith)]
    push_cast; ring

lemma cos_angle_eq (h1 : 1 / 10 ≤ |t|) (h2 : |t| < 9 / 10) :
    cos (angle N t) = 1 ∧ sin (angle N t) = 0 := by
  obtain ⟨j, hj⟩ := exists_angle_eq (N := N) h1 h2
  constructor
  · simp [hj]
  · simpa [hj] using sin_add_int_mul_two_pi 0 j

lemma cos_angle_add_int (t : ℝ) (k : ℤ) :
    cos (angle N (t + k)) = cos (angle N t) ∧ sin (angle N (t + k)) = sin (angle N t) := by
  have h : angle N (t + k) = angle N t + (k * N : ℤ) * (2 * π) := by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih => push_cast at ih ⊢; rw [← add_assoc, angle_add_one, ih]; push_cast; ring
    | pred n ih =>
      push_cast at ih ⊢
      have := angle_add_one (N := N) (t + (-(n : ℝ) - 1))
      rw [show t + (-(n : ℝ) - 1) + 1 = t + -(n : ℝ) by ring, ih] at this
      push_cast at this
      linarith
  rw [h, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  exact ⟨rfl, rfl⟩

end Canon.BraidTwist

import Canon.Other.Proofs.Knot.Diagram.Projection
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Pushing across the origin along a direction

The linear map `q ↦ q + push u q` of the plane keeps the component at right angles to `u` and
multiplies the component along `u` by `-1/2`. It turns clockwise motion about the origin into
anticlockwise motion, and the segments that it sweeps out only approach the origin.
-/

namespace Canon.Braiding

open Link (planeCross)

/-- The inner product of two plane vectors. -/
def planeDot (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- Three halves of the component along `u`, turned backwards. -/
noncomputable def push (u q : ℝ × ℝ) : ℝ × ℝ := (-(3 / 2 * planeDot q u / planeDot u u)) • u

variable {u q w v : ℝ × ℝ} {c : ℝ}

theorem planeDot_comm (u v : ℝ × ℝ) : planeDot u v = planeDot v u := by
  simp [planeDot, mul_comm]

theorem planeDot_self_pos (h : u ≠ 0) : 0 < planeDot u u := by
  rcases eq_or_ne u.1 0 with h1 | h1
  · have h2 : u.2 ≠ 0 := fun h2 => h (Prod.ext h1 h2)
    simp only [planeDot, h1, mul_zero, zero_add]
    exact mul_self_pos.2 h2
  · have := mul_self_pos.2 h1
    have := mul_self_nonneg u.2
    simp only [planeDot]
    linarith

theorem planeCross_sq_add_planeDot_sq (u v : ℝ × ℝ) :
    planeCross u v ^ 2 + planeDot u v ^ 2 = planeDot u u * planeDot v v := by
  simp [planeCross, planeDot]
  ring

theorem planeCross_self (u : ℝ × ℝ) : planeCross u u = 0 := by simp [planeCross, mul_comm]

theorem planeCross_comm (u v : ℝ × ℝ) : planeCross u v = -planeCross v u := by
  simp [planeCross]; ring

theorem planeCross_add_left (u v w : ℝ × ℝ) :
    planeCross (u + v) w = planeCross u w + planeCross v w := by
  simp [planeCross]; ring

theorem planeCross_add_right (u v w : ℝ × ℝ) :
    planeCross u (v + w) = planeCross u v + planeCross u w := by
  simp [planeCross]; ring

theorem planeCross_sub_left (u v w : ℝ × ℝ) :
    planeCross (u - v) w = planeCross u w - planeCross v w := by
  simp [planeCross]; ring

theorem planeCross_smul_left (c : ℝ) (u v : ℝ × ℝ) :
    planeCross (c • u) v = c * planeCross u v := by
  simp [planeCross]; ring

theorem planeCross_smul_right (c : ℝ) (u v : ℝ × ℝ) :
    planeCross u (c • v) = c * planeCross u v := by
  simp [planeCross]; ring

theorem planeDot_sub_left (u v w : ℝ × ℝ) :
    planeDot (u - v) w = planeDot u w - planeDot v w := by
  simp [planeDot]; ring

theorem planeDot_smul_left (c : ℝ) (u v : ℝ × ℝ) :
    planeDot (c • u) v = c * planeDot u v := by
  simp [planeDot]; ring

theorem push_sub (u q w : ℝ × ℝ) : push u (q - w) = push u q - push u w := by
  simp only [push, planeDot, Prod.fst_sub, Prod.snd_sub, ← sub_smul]
  congr 1
  ring

theorem planeCross_pushed_self (c : ℝ) (u q : ℝ × ℝ) :
    planeCross (q + c • push u q) u = planeCross q u := by
  simp [push, planeCross]
  ring

theorem planeDot_pushed (hu : u ≠ 0) (c : ℝ) (q : ℝ × ℝ) :
    planeDot (q + c • push u q) u = (1 - 3 / 2 * c) * planeDot q u := by
  have ha := div_mul_cancel₀ (3 / 2 * planeDot q u) (planeDot_self_pos hu).ne'
  simp only [push]
  generalize 3 / 2 * planeDot q u / planeDot u u = a at ha ⊢
  simp only [planeDot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at ha ⊢
  linear_combination -c * ha

theorem planeCross_pushed (hu : u ≠ 0) (c : ℝ) (q w : ℝ × ℝ) :
    planeCross (q + c • push u q) (w + c • push u w) = (1 - 3 / 2 * c) * planeCross q w := by
  have hN := (planeDot_self_pos hu).ne'
  have ha := div_mul_cancel₀ (3 / 2 * planeDot q u) hN
  have hb := div_mul_cancel₀ (3 / 2 * planeDot w u) hN
  simp only [push]
  generalize 3 / 2 * planeDot q u / planeDot u u = a at ha ⊢
  generalize 3 / 2 * planeDot w u / planeDot u u = b at hb ⊢
  refine mul_right_cancel₀ hN ?_
  simp only [planeCross, planeDot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at ha hb ⊢
  linear_combination -c * (q.1 * u.2 - q.2 * u.1) * hb + c * (w.1 * u.2 - w.2 * u.1) * ha

theorem planeCross_pushed_push (c : ℝ) (u q : ℝ × ℝ) :
    planeCross (q + c • push u q) (push u q) =
      3 / 2 * planeDot q u / planeDot u u * planeCross u q := by
  simp [push, planeCross]
  ring

theorem planeDot_pushed_self (hu : u ≠ 0) (c : ℝ) (q : ℝ × ℝ) :
    planeDot (q + c • push u q) (q + c • push u q) * planeDot u u =
      planeCross q u ^ 2 + (1 - 3 / 2 * c) ^ 2 * planeDot q u ^ 2 := by
  rw [← planeCross_sq_add_planeDot_sq, planeCross_pushed_self, planeDot_pushed hu]
  ring

theorem planeDot_push (hu : u ≠ 0) (q : ℝ × ℝ) :
    planeDot (push u q) u = -(3 / 2) * planeDot q u := by
  have := (planeDot_self_pos hu).ne'
  rw [push, planeDot_smul_left]
  field_simp

theorem planeCross_push_self (u q : ℝ × ℝ) : planeCross (push u q) u = 0 := by
  rw [push, planeCross_smul_left, planeCross_self, mul_zero]

theorem HasDerivAt.push {f : ℝ → ℝ × ℝ} {f' : ℝ × ℝ} {t : ℝ} (h : HasDerivAt f f' t)
    (u : ℝ × ℝ) : HasDerivAt (fun x => push u (f x)) (push u f') t := by
  have h1 : HasDerivAt (fun x => (f x).1) f'.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  have h2 : HasDerivAt (fun x => (f x).2) f'.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  exact (((((h1.mul_const u.1).add (h2.mul_const u.2)).const_mul (3 / 2)).div_const
    (planeDot u u)).neg).smul_const u

theorem contDiff_push {n : WithTop ℕ∞} (u : ℝ × ℝ) : ContDiff ℝ n (push u) := by
  unfold Braiding.push planeDot
  fun_prop

end Canon.Braiding

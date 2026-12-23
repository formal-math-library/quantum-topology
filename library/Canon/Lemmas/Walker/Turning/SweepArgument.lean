/-
The argument of the Lagrangian subspaces of the second side along a sweep.
-/
import Canon.Lemmas.Walker.Turning.StandardSide
import Canon.Lemmas.Walker.Turning.SideAngle

/-!
# The second side of a sweep

The second handlebody kills one generator of each handle.  In a sweep its representations move on
one handle, from the line on which the product of the two generators is trivial to those on which
one of them is.  The Lagrangian subspaces at a moving character are products of lines, and the
arguments of these lines at the ends of the sweep are explicit.

## Main definition

* `ComparisonTheorems.Walker.angleSide`: products of lines, one for each handle.

## Main results

* `ComparisonTheorems.Walker.IsSidePoint.sideAngle_snd_zero`
* `ComparisonTheorems.Walker.IsSidePoint.sideAngle_fst_zero`
-/

open Complex Set
open scoped ComplexConjugate Real

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {F : Type*} [Group F] {a b : Fin g → F}

/-- The crossed homomorphisms whose values at the handles are multiples of the vectors
`angleVector` for the absolute values `X i` and `Y i`. -/
def angleSide (a b : Fin g → F) (v : Additive F →+ ℝ) (X Y : Fin g → ℝ) : Set (F → ℂ) :=
  {z | IsCrossed (character v) z ∧ ∀ i, ∃ c : ℂ, handleValue a b (character v) z i =
    c • angleVector (v (.ofMul (a i))) (v (.ofMul (b i))) (X i) (Y i)}

/-- The argument of the line on which the second generator of a handle is trivial. -/
lemma exp_sub_round_sq (x : ℝ) :
    exp (2 * π * ((2 * x - round (2 * x)) ^ 2 - 4 * x ^ 2 + 1 / 2 : ℝ) * I) =
    -(exp (-(8 * π * round (2 * (x + 0)) * x) * I) *
        (((-1) ^ round (2 * (x + 0)) * (1 : ℝ) + (0 : ℝ) * I) /
          ((-1) ^ round (2 * (x + 0)) * (1 : ℝ) - (0 : ℝ) * I))) := by
  rw [add_zero]
  set k := round (2 * x)
  have h1 : ((-1 : ℂ) ^ k * (1 : ℝ) + (0 : ℝ) * I) / ((-1) ^ k * (1 : ℝ) - (0 : ℝ) * I) = 1 := by
    simp [div_self, zpow_ne_zero]
  rw [h1, mul_one, ← exp_add_pi_mul_I, exp_eq_exp_iff_exists_int]
  refine ⟨k ^ 2, ?_⟩
  push_cast
  ring

/-- The angle of the line on which the product of the generators is trivial. -/
lemma sideAngle_neg {X : ℝ} (hX : 0 < X) (x : ℝ) : sideAngle x (-x) X (-X) = -(1 / 4) := by
  have h1 : arg ((X : ℂ) + (-X : ℝ) * I) = -(π / 4) := by
    have h2 := Real.pi_pos
    refine arg_eq_of_mul_sin hX.le (by linarith) (.inl hX.ne') ⟨by linarith, by linarith⟩ ?_
    rw [Real.sin_neg, Real.cos_neg, Real.sin_pi_div_four, Real.cos_pi_div_four]
    ring
  have h2 := Real.pi_ne_zero
  rw [sideAngle, abs_neg, if_pos (by linarith), if_pos (by linarith), h1]
  field_simp

/-- The distance from the integers, for small numbers. -/
lemma sub_round_sq_eq {x : ℝ} (hx : |x| ≤ 1 / 2) :
    (2 * x - round (2 * x)) ^ 2 = if |x| ≤ 1 / 4 then 4 * x ^ 2 else (1 - 2 * |x|) ^ 2 := by
  have h1 := abs_le.1 hx
  split_ifs with h
  · have h2 := abs_le.1 h
    rcases h2.2.lt_or_eq with h3 | rfl
    · rw [round_eq_zero_iff.2 ⟨by linarith, by linarith⟩]
      push_cast
      ring
    · norm_num [round_eq]
  · rcases lt_abs.1 (not_le.1 h) with h2 | h2
    · rw [show round (2 * x) = 1 from round_eq_iff.2 (by push_cast; constructor <;> linarith),
        abs_of_pos (by linarith)]
      push_cast
      ring
    · rw [show round (2 * x) = -1 from round_eq_iff.2 (by push_cast; constructor <;> linarith),
        abs_of_neg (by linarith)]
      push_cast
      ring

/-- The logarithms of the central elements. -/
lemma abs_eq_zero_or_of_sin_eq_zero {x : ℝ} (hx : |x| ≤ 1 / 2) (h : Real.sin (2 * π * x) = 0) :
    |x| = 0 ∨ |x| = 1 / 2 := by
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
  have h1 : (n : ℝ) = 2 * x := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
  have h2 := abs_le.1 hx
  have h3 : (-2 : ℝ) < n := by linarith
  have h4 : (n : ℝ) < 2 := by linarith
  have h5 : -2 < n := by exact_mod_cast h3
  have h6 : n < 2 := by exact_mod_cast h4
  obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = -1 := by omega
  all_goals push_cast at h1
  · exact .inl (abs_eq_zero.2 (by linarith))
  · exact .inr ((abs_eq (by norm_num)).2 (.inl (by linarith)))
  · exact .inr ((abs_eq (by norm_num)).2 (.inr (by linarith)))

/-- The angle of a line on which the second generator is central. -/
lemma IsSidePoint.sideAngle_snd_zero {x y X : ℝ} (h : IsSidePoint x y X 0) :
    sideAngle x y X 0 + 4 * x * (x + y) =
      (2 * x - round (2 * x)) ^ 2 - 2 * |y| * (1 - 2 * |x|) := by
  have hX : 0 < X := h.fst_nonneg.lt_of_ne' (h.ne_zero.resolve_right fun h => h rfl)
  have h1 : arg ((X : ℂ) + (0 : ℝ) * I) = 0 := by
    rw [ofReal_zero, zero_mul, add_zero, arg_ofReal_of_nonneg hX.le]
  have h2 : x * y = -(|x| * |y|) := by rw [← abs_mul, abs_of_nonpos h.signs, neg_neg]
  have h3 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have h4 : |y| = 0 ∨ |y| = 1 / 2 := abs_eq_zero_or_of_sin_eq_zero h.snd_le_half <| by
    simpa [hX.ne'] using h.mul_sin
  have h5 := h.fst_le_half
  have h6 := abs_nonneg x
  rw [sub_round_sq_eq h5, sideAngle, h1, zero_div]
  rcases h4 with h4 | h4 <;> rw [h4] at h2 ⊢ <;> split_ifs <;> linarith

/-- The angle of a line on which the first generator is central. -/
lemma IsSidePoint.sideAngle_fst_zero {x y Y : ℝ} (h : IsSidePoint x y 0 Y) :
    sideAngle x y 0 Y + 4 * x * (x + y) = 2 * |x| * (1 - 2 * |y|) - 1 / 2 := by
  have hY : Y < 0 := h.snd_nonpos.lt_of_ne (h.ne_zero.resolve_left fun h => h rfl)
  have h1 : arg ((0 : ℝ) + (Y : ℂ) * I) = -(π / 2) := by
    have h1 : ((0 : ℝ) + (Y : ℂ) * I) = (-Y : ℝ) * -I := by push_cast; ring
    rw [h1, arg_real_mul _ (neg_pos.2 hY), arg_neg_I]
  have h2 : x * y = -(|x| * |y|) := by rw [← abs_mul, abs_of_nonpos h.signs, neg_neg]
  have h3 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have h4 : |x| = 0 ∨ |x| = 1 / 2 := abs_eq_zero_or_of_sin_eq_zero h.fst_le_half <| by
    simpa [hY.ne] using h.mul_sin
  have h5 := h.snd_le_half
  have h6 := abs_nonneg y
  have h7 : -(π / 2) / π = -(1 / 2) := by field_simp
  rw [sideAngle, h1, h7]
  rcases h4 with h4 | h4 <;> rw [h4] at h2 h3 ⊢ <;> split_ifs <;> linarith

/-- A product of lines is the same at all logarithms of a character. -/
lemma angleSide_add {v ν : Additive F →+ ℝ} (hν : character ν = 1) (X Y : Fin g → ℝ) :
    angleSide a b (v + ν) X Y = angleSide a b v X Y := by
  have h (γ : F) : exp (2 * π * (v + ν) (.ofMul γ) * I) = exp (2 * π * v (.ofMul γ) * I) := by
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (DFunLike.congr_fun hν γ)
    have h1 : (2 * π * ν (.ofMul γ) : ℂ) = n * (2 * π) := by exact_mod_cast hn
    rw [exp_eq_exp_iff_exists_int]
    refine ⟨n, ?_⟩
    rw [AddMonoidHom.add_apply]
    push_cast
    linear_combination I * h1
  simp only [angleSide, angleVector, character_add, hν, mul_one, h]

end ComparisonTheorems.Walker

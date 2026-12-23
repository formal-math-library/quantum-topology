import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Taylor polynomials bounding sine and cosine

For `x ≥ 0` the Taylor polynomials of sine and cosine lie alternately above and below them, and
the same polynomials give Gaussian bounds for `sin x / x` on `(0, π / 2]`.

## Main results

* `Canon.sin_le_taylor_five`, `Canon.taylor_seven_le_sin`
* `Canon.cos_le_taylor_eight`, `Canon.taylor_six_le_cos`
* `Canon.sin_le_mul_exp`, `Canon.mul_exp_le_sin`
-/

noncomputable section

open Real Set

namespace Canon

/-- A function vanishing at `0` with non-negative derivative is non-negative on `[0, ∞)`. -/
theorem nonneg_of_hasDerivAt_nonneg {g g' : ℝ → ℝ} (h : ∀ t, HasDerivAt g (g' t) t) (h0 : g 0 = 0)
    (hg : ∀ t, 0 ≤ t → 0 ≤ g' t) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ g x := by
  have hm : MonotoneOn g (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t _ => (h t).continuousAt.continuousWithinAt) (fun t _ => (h t).hasDerivWithinAt)
    fun t ht => hg t (interior_subset ht)
  exact h0 ▸ hm self_mem_Ici hx hx

variable {x : ℝ}

/-- The fourth Taylor polynomial bounds cosine above. -/
theorem cos_le_taylor_four (hx : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have := nonneg_of_hasDerivAt_nonneg
    (g := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t) (g' := fun t => sin t - (t - t ^ 3 / 6))
    (fun t => by
      refine (((((hasDerivAt_pow 2 t).div_const 2).const_sub 1).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (hasDerivAt_cos t)).congr_deriv ?_
      simp; ring)
    (by simp) (fun t ht => sub_nonneg.2 (sin_ge_sub_cube ht)) hx
  linarith

/-- The fifth Taylor polynomial bounds sine above. -/
theorem sin_le_taylor_five (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have := nonneg_of_hasDerivAt_nonneg
    (g := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - sin t)
    (g' := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t)
    (fun t => by
      refine ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub (hasDerivAt_sin t)).congr_deriv ?_
      simp; ring)
    (by simp) (fun t ht => sub_nonneg.2 (cos_le_taylor_four ht)) hx
  linarith

/-- The sixth Taylor polynomial bounds cosine below. -/
theorem taylor_six_le_cos (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  have := nonneg_of_hasDerivAt_nonneg
    (g := fun t => cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (g' := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - sin t)
    (fun t => by
      refine ((hasDerivAt_cos t).sub (((((hasDerivAt_pow 2 t).div_const 2).const_sub 1).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub
          ((hasDerivAt_pow 6 t).div_const 720))).congr_deriv ?_
      simp; ring)
    (by simp) (fun t ht => sub_nonneg.2 (sin_le_taylor_five ht)) hx
  linarith

/-- The seventh Taylor polynomial bounds sine below. -/
theorem taylor_seven_le_sin (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x := by
  have := nonneg_of_hasDerivAt_nonneg
    (g := fun t => sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (g' := fun t => cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (fun t => by
      refine
        ((hasDerivAt_sin t).sub ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub
          ((hasDerivAt_pow 7 t).div_const 5040))).congr_deriv ?_
      simp; ring)
    (by simp) (fun t ht => sub_nonneg.2 (taylor_six_le_cos ht)) hx
  linarith

/-- The eighth Taylor polynomial bounds cosine above. -/
theorem cos_le_taylor_eight (hx : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have := nonneg_of_hasDerivAt_nonneg
    (g := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - cos t)
    (g' := fun t => sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (fun t => by
      refine ((((((hasDerivAt_pow 2 t).div_const 2).const_sub 1).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
          ((hasDerivAt_pow 8 t).div_const 40320) |>.sub (hasDerivAt_cos t)).congr_deriv ?_
      simp; ring)
    (by simp) (fun t ht => sub_nonneg.2 (taylor_seven_le_sin ht)) hx
  linarith

/-- Sine lies below `x exp (-x² / 6)` up to `π / 2`. -/
theorem sin_le_mul_exp (hx : 0 ≤ x) (hx' : x ≤ π / 2) : sin x ≤ x * exp (-(x ^ 2 / 6)) := by
  have ha : x ^ 2 ≤ 5 / 2 := by nlinarith [pi_lt_d4]
  have hu : 0 ≤ x ^ 2 / 6 := by positivity
  have hexp : 1 - x ^ 2 / 6 + (x ^ 2 / 6) ^ 2 / 2 - (x ^ 2 / 6) ^ 3 / 6 ≤ exp (-(x ^ 2 / 6)) := by
    have := nonneg_of_hasDerivAt_nonneg
      (g := fun t => exp (-t) * exp t - (1 - t + t ^ 2 / 2 - t ^ 3 / 6) * exp t)
      (g' := fun t => t ^ 3 / 6 * exp t)
      (fun t => by
        refine (((hasDerivAt_neg t).exp.mul (hasDerivAt_exp t)).sub
          ((((((hasDerivAt_id t).const_sub 1).add ((hasDerivAt_pow 2 t).div_const 2)).sub
            ((hasDerivAt_pow 3 t).div_const 6))).mul (hasDerivAt_exp t))).congr_deriv ?_
        simp; ring)
      (by simp) (fun t ht => by positivity) hu
    rw [← sub_mul] at this
    nlinarith [exp_pos (x ^ 2 / 6)]
  calc sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := sin_le_taylor_five hx
    _ = x * (1 - x ^ 2 / 6 + x ^ 4 / 120) := by ring
    _ ≤ x * exp (-(x ^ 2 / 6)) := mul_le_mul_of_nonneg_left (le_trans
      (by nlinarith [mul_nonneg (mul_nonneg (sq_nonneg x) (sq_nonneg x)) (sub_nonneg.2 ha)]) hexp)
        hx

/-- Sine lies above `x exp (-x² / 6 - x⁴ / 140)` up to `π / 2`. -/
theorem mul_exp_le_sin (hx : 0 ≤ x) (hx' : x ≤ π / 2) :
    x * exp (-(x ^ 2 / 6 + x ^ 4 / 140)) ≤ sin x := by
  have ha : x ^ 2 ≤ 247 / 100 := by nlinarith [pi_lt_d4]
  set u := x ^ 2 / 6 + x ^ 4 / 140 with hu'
  have hu : 0 ≤ u := by positivity
  have hexp := sum_le_exp_of_nonneg hu 4
  simp [Finset.sum_range_succ, Nat.factorial] at hexp
  have h7 := taylor_seven_le_sin hx
  have hpos : 0 ≤ 1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040 := by
    nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg x)]
  have key : 1 ≤ (1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040) *
      (1 + u + u ^ 2 / 2 + u ^ 3 / 6) := by
    rw [hu', show x ^ 4 = (x ^ 2) ^ 2 by ring, show x ^ 6 = (x ^ 2) ^ 3 by ring]
    have hA : 0 ≤ x ^ 2 := sq_nonneg x
    generalize x ^ 2 = a at hA ha ⊢
    have hk : ∀ k : ℕ, a ^ k ≤ (247 / 100) ^ k := fun k => pow_le_pow_left₀ hA ha k
    have hR : 0 ≤ 1 / 630 - a / 2835 - a ^ 2 * (229 / 3810240) - a ^ 3 * (83 / 19051200) +
        a ^ 4 * (17 / 8001504000) + a ^ 5 / 1778112000 - a ^ 6 / 2963520000 -
          a ^ 7 / 82978560000 := by
      have := hk 2
      have := hk 3
      have := hk 6
      have := hk 7
      have := pow_nonneg hA 4
      have := pow_nonneg hA 5
      norm_num at *
      linarith
    nlinarith [mul_nonneg (sq_nonneg a) hR]
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  calc x ≤ x * ((1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040) *
        (1 + u + u ^ 2 / 2 + u ^ 3 / 6)) := le_mul_of_one_le_right hx key
    _ ≤ sin x * exp u := by
      rw [← mul_assoc]
      exact mul_le_mul (le_trans (le_of_eq (by ring)) h7) (le_trans (le_of_eq (by ring)) hexp)
        (by positivity) ((le_trans (mul_nonneg hx hpos) (le_trans (le_of_eq (by ring)) h7)))

end Canon

end

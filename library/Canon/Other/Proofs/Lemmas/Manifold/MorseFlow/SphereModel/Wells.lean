import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# A field on the line with wells of equal depth

For `n : ℕ` a smooth field on the line with the zeros `0, 1, …, 2n`, of slope exactly `1` near
the even and `-1` near the odd ones, and a height that it increases, which is `-1` at the even
zeros, `1` at the odd ones and grows quadratically.

## Main definitions

* `wellField n`: the field;
* `wellHeight n`, `wellSlope n`: the height and its derivative.
-/

noncomputable section

open Set Filter Real
open scoped ContDiff Topology

namespace Canon

/-- The bump used to switch from the identity to the arcsine. -/
def arcsinBump : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- A smooth function of the sign of its argument, equal to `arcsin u / π` near zero. -/
def arcsinStep (u : ℝ) : ℝ := arcsinBump u * (arcsin u / π) + (1 - arcsinBump u) * u

/-- The function is smooth. -/
theorem contDiff_arcsinStep : ContDiff ℝ ∞ arcsinStep := by
  refine ContDiff.add ?_ ((contDiff_const.sub arcsinBump.contDiff).mul contDiff_id)
  refine contDiff_iff_contDiffAt.2 fun u => ?_
  by_cases hu : |u| < 1
  · exact arcsinBump.contDiff.contDiffAt.mul ((contDiffAt_arcsin (fun e => by
      rw [e] at hu; simp at hu) fun e => by rw [e] at hu; simp at hu).div_const π)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
      (show (1 / 2 : ℝ) < |u| by linarith)] with v hv
    rw [arcsinBump.zero_of_le_dist (by
      rw [dist_zero_right, norm_eq_abs]; exact (show (1 / 2 : ℝ) < |v| from hv).le), zero_mul]

/-- The function is odd. -/
theorem arcsinStep_neg (u : ℝ) : arcsinStep (-u) = -arcsinStep u := by
  simp only [arcsinStep, arcsinBump.neg, arcsin_neg]
  ring

/-- The function is positive on positive numbers. -/
theorem arcsinStep_pos {u : ℝ} (hu : 0 < u) : 0 < arcsinStep u := by
  have h1 : 0 < arcsin u / π := div_pos (arcsin_pos.2 hu) pi_pos
  rcases (arcsinBump.nonneg (x := u)).eq_or_lt with h | h
  · simp [arcsinStep, ← h, hu]
  · exact add_pos_of_pos_of_nonneg (mul_pos h h1)
      (mul_nonneg (sub_nonneg.2 arcsinBump.le_one) hu.le)

/-- The function is negative on negative numbers. -/
theorem arcsinStep_neg' {u : ℝ} (hu : u < 0) : arcsinStep u < 0 := by
  have := arcsinStep_pos (neg_pos.2 hu)
  rw [arcsinStep_neg] at this
  linarith

/-- The periodic field: near an integer `k` it is `(-1) ^ k * (x - k)`. -/
def latticeField (x : ℝ) : ℝ := arcsinStep (sin (π * x))

/-- The periodic field is linear near each integer. -/
theorem latticeField_eq (k : ℕ) {x : ℝ} (hx : |x - k| < 1 / 16) :
    latticeField x = (-1) ^ k * (x - k) := by
  have hs : sin (π * x) = (-1) ^ k * sin (π * (x - k)) := by
    rw [← sin_add_nat_mul_pi (π * (x - k)) k]
    ring_nf
  set θ := π * (x - k)
  have hθ : |θ| < 1 / 4 := by
    rw [abs_mul, abs_of_pos pi_pos]
    nlinarith [pi_lt_d2, pi_pos, abs_nonneg (x - (k : ℝ))]
  have hb : arcsinBump (sin θ) = 1 := arcsinBump.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff, norm_eq_abs]
    exact ((abs_sin_le_abs (x := θ)).trans hθ.le))
  have ha : arcsin (sin θ) = θ := arcsin_sin (by linarith [(abs_lt.1 hθ).1, pi_gt_three])
    (by linarith [(abs_lt.1 hθ).2, pi_gt_three])
  have hval : arcsinStep (sin θ) = x - k := by
    simp only [arcsinStep, hb, ha, θ, sub_self, zero_mul, add_zero, one_mul]
    field_simp
  rcases neg_one_pow_eq_or ℝ k with e | e <;>
    simp [latticeField, hs, e, arcsinStep_neg, hval]

/-- The cut-off of the periodic field. -/
def wellGate (n : ℕ) (x : ℝ) : ℝ :=
  smoothTransition (4 * x + 2) * smoothTransition (4 * (2 * n - x) + 2)

/-- The field with `n + 1` wells. -/
def wellField (n : ℕ) (x : ℝ) : ℝ :=
  wellGate n x * latticeField x + (1 - wellGate n x) * (x - n)

variable (n : ℕ)

/-- The field is smooth. -/
theorem contDiff_wellField : ContDiff ℝ ∞ (wellField n) := by
  have hg : ContDiff ℝ ∞ (wellGate n) :=
    (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).mul
      (smoothTransition.contDiff.comp
        ((contDiff_const.mul (contDiff_const.sub contDiff_id)).add contDiff_const))
  exact (hg.mul (contDiff_arcsinStep.comp (contDiff_sin.comp (contDiff_const.mul contDiff_id)))).add
    ((contDiff_const.sub hg).mul (contDiff_id.sub contDiff_const))

variable {n}

/-- The cut-off is one on the range of the wells, with a margin. -/
theorem wellGate_eq_one {x : ℝ} (h0 : -(1 / 4) ≤ x) (h1 : x ≤ 2 * n + 1 / 4) :
    wellGate n x = 1 := by
  rw [wellGate, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.one_of_one_le (by linarith), one_mul]

/-- Near its zeros the field is linear. -/
theorem wellField_eq {k : ℕ} (hk : k ≤ 2 * n) {x : ℝ} (hx : |x - k| < 1 / 16) :
    wellField n x = (-1) ^ k * (x - k) := by
  have hk' : (k : ℝ) ≤ 2 * n := by exact_mod_cast hk
  rw [wellField, wellGate_eq_one (by linarith [(abs_lt.1 hx).1, Nat.cast_nonneg (α := ℝ) k])
    (by linarith [(abs_lt.1 hx).2]), latticeField_eq k hx]
  ring

/-- Two derivatives agreeing at a point glue. -/
theorem hasDerivAt_ite_le {f g f' g' : ℝ → ℝ} {c : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hv : f c = g c) (hd : f' c = g' c) (x : ℝ) :
    HasDerivAt (fun y => if y ≤ c then f y else g y) (if x ≤ c then f' x else g' x) x := by
  rcases lt_trichotomy x c with h | rfl | h
  · rw [if_pos h.le]
    refine (hf x).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds h] with y hy
    rw [if_pos hy.le]
  · rw [if_pos le_rfl, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := x)]
    refine ((hf x).hasDerivWithinAt.congr (f₁ := fun y => if y ≤ x then f y else g y)
      (fun y hy => if_pos (show y ≤ x from hy)) (if_pos le_rfl)).union
      ((hd ▸ (hg x).hasDerivWithinAt).congr (fun y hy => ?_) (by rw [if_pos le_rfl, hv]))
    split_ifs with h'
    · rw [le_antisymm h' hy, hv]
    · rfl
  · rw [if_neg h.not_ge]
    refine (hg x).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds h] with y hy
    rw [if_neg hy.not_ge]

variable (n)

/-- The height of the wells. -/
def wellHeight (x : ℝ) : ℝ :=
  if x ≤ 0 then x ^ 2 - 1 else if x ≤ 2 * n then -cos (π * x) else (x - 2 * n) ^ 2 - 1

/-- The derivative of the height. -/
def wellSlope (x : ℝ) : ℝ :=
  if x ≤ 0 then 2 * x else if x ≤ 2 * n then π * sin (π * x) else 2 * (x - 2 * n)

/-- The slope is the derivative of the height. -/
theorem hasDerivAt_wellHeight (x : ℝ) : HasDerivAt (wellHeight n) (wellSlope n x) x := by
  have h1 : ∀ x : ℝ, HasDerivAt (fun y => -cos (π * y)) (π * sin (π * x)) x := fun x =>
    ((hasDerivAt_id x).const_mul π).cos.neg.congr_deriv (by simp; ring)
  have h2 : ∀ x : ℝ, HasDerivAt (fun y : ℝ => (y - 2 * n) ^ 2 - 1) (2 * (x - 2 * n)) x := fun x =>
    ((((hasDerivAt_id x).sub_const (2 * n : ℝ)).fun_pow 2).sub_const 1).congr_deriv (by simp)
  have h0 : ∀ x : ℝ, HasDerivAt (fun y => y ^ 2 - 1) (2 * x) x := fun x =>
    (((hasDerivAt_id x).fun_pow 2).sub_const 1).congr_deriv (by simp)
  have hcos : cos (π * (2 * n)) = 1 := by
    rw [show π * (2 * (n : ℝ)) = n * (2 * π) by ring, cos_nat_mul_two_pi]
  have hsin : sin (π * (2 * n)) = 0 := by
    rw [show π * (2 * (n : ℝ)) = (2 * n : ℕ) * π by push_cast; ring, sin_nat_mul_pi]
  have hn : (0 : ℝ) ≤ 2 * n := by positivity
  exact hasDerivAt_ite_le h0
    (hasDerivAt_ite_le h1 h2 (by simp [hcos]) (by simp [hsin]))
    (by simp [hn]) (by simp [hn]) x

/-- The slope times the position grows quadratically. -/
theorem sq_sub_le_wellSlope_mul (x : ℝ) :
    x ^ 2 - (8 * n + 4 * n ^ 2) ≤ wellSlope n x * x := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  unfold wellSlope
  split_ifs with h0 h1
  · nlinarith
  · have hb : -4 ≤ π * sin (π * x) := by
      nlinarith [neg_one_le_sin (π * x), pi_le_four, pi_pos]
    nlinarith [mul_le_mul_of_nonneg_right hb (not_le.1 h0).le]
  · nlinarith [sq_nonneg (x - 2 * n)]

/-- The height grows quadratically. -/
theorem sq_half_sub_le_wellHeight (x : ℝ) : x ^ 2 / 2 - (4 * n ^ 2 + 1) ≤ wellHeight n x := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  unfold wellHeight
  split_ifs with h0 h1
  · nlinarith
  · nlinarith [cos_le_one (π * x)]
  · nlinarith [sq_nonneg (x - 4 * n)]

/-- The height is at least `-1`. -/
theorem neg_one_le_wellHeight (x : ℝ) : -1 ≤ wellHeight n x := by
  unfold wellHeight
  split_ifs
  · nlinarith [sq_nonneg x]
  · linarith [cos_le_one (π * x)]
  · nlinarith [sq_nonneg (x - 2 * n)]

variable {n}

/-- The height at a zero of the field. -/
theorem wellHeight_natCast {k : ℕ} (hk : k ≤ 2 * n) : wellHeight n k = -(-1) ^ k := by
  have hk' : (k : ℝ) ≤ 2 * n := by exact_mod_cast hk
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · simp [wellHeight]
  · have h0 : ¬(k : ℝ) ≤ 0 := not_le.2 (Nat.cast_pos.2 hpos)
    rw [wellHeight, if_neg h0, if_pos hk', mul_comm, cos_nat_mul_pi]

/-- The slope vanishes at the zeros of the field. -/
theorem wellSlope_natCast {k : ℕ} (hk : k ≤ 2 * n) : wellSlope n k = 0 := by
  have hk' : (k : ℝ) ≤ 2 * n := by exact_mod_cast hk
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · simp [wellSlope]
  · have h0 : ¬(k : ℝ) ≤ 0 := not_le.2 (Nat.cast_pos.2 hpos)
    rw [wellSlope, if_neg h0, if_pos hk', mul_comm π (k : ℝ), sin_nat_mul_pi, mul_zero]

/-- Away from the zeros `0, …, 2n` the field increases the height. -/
theorem wellSlope_mul_wellField_pos {x : ℝ} (hx : ∀ k : ℕ, k ≤ 2 * n → x ≠ k) :
    0 < wellSlope n x * wellField n x := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hg0 : 0 ≤ wellGate n x := mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)
  have hg1 : wellGate n x ≤ 1 := mul_le_one₀ (smoothTransition.le_one _)
    (smoothTransition.nonneg _) (smoothTransition.le_one _)
  unfold wellSlope
  split_ifs with h0 h1
  · have hx0 : x < 0 := h0.lt_of_ne (by simpa using hx 0 (Nat.zero_le _))
    refine mul_pos_of_neg_of_neg (by linarith) ?_
    rcases hg0.eq_or_lt with e | e
    · simp [wellField, ← e]; linarith
    · have hl : latticeField x < 0 := by
        refine arcsinStep_neg' (sin_neg_of_neg_of_neg_pi_lt (by nlinarith [pi_pos]) ?_)
        have : -(1 / 2) < x := by
          by_contra h
          rw [wellGate, smoothTransition.zero_of_nonpos (by linarith), zero_mul] at e
          exact lt_irrefl _ e
        nlinarith [pi_pos]
      exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg e hl)
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hg1) (by linarith))
  · have hs : sin (π * x) ≠ 0 := fun e => by
      obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 e
      have hxk : x = k := mul_left_cancel₀ pi_ne_zero (by rw [← hk, mul_comm])
      subst hxk
      have hk0 : 0 ≤ k := by exact_mod_cast (not_le.1 h0).le
      lift k to ℕ using hk0
      exact hx k (by exact_mod_cast h1) (by simp)
    simp only [wellField, wellGate_eq_one (n := n) (x := x) (by linarith) (by linarith), one_mul,
      sub_self, zero_mul, add_zero, latticeField]
    rcases hs.lt_or_gt with h | h
    · exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg pi_pos h) (arcsinStep_neg' h)
    · exact mul_pos (mul_pos pi_pos h) (arcsinStep_pos h)
  · have hx1 := not_le.1 h1
    refine mul_pos (by linarith) ?_
    rcases hg0.eq_or_lt with e | e
    · simp [wellField, ← e]; linarith
    · have hl : 0 < latticeField x := by
        refine arcsinStep_pos ?_
        have : x < 2 * n + 1 / 2 := by
          by_contra h
          rw [wellGate, smoothTransition.zero_of_nonpos (x := 4 * (2 * n - x) + 2) (by linarith),
            mul_zero] at e
          exact lt_irrefl _ e
        rw [← sin_sub_nat_mul_two_pi (π * x) n]
        exact sin_pos_of_pos_of_lt_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
      exact add_pos_of_pos_of_nonneg (mul_pos e hl)
        (mul_nonneg (sub_nonneg.2 hg1) (by linarith))

/-- The field increases the height. -/
theorem wellSlope_mul_wellField_nonneg (x : ℝ) : 0 ≤ wellSlope n x * wellField n x := by
  by_cases h : ∃ k : ℕ, k ≤ 2 * n ∧ x = k
  · obtain ⟨k, hk, rfl⟩ := h
    simp [wellSlope_natCast hk]
  · exact (wellSlope_mul_wellField_pos fun k hk e => h ⟨k, hk, e⟩).le

end Canon

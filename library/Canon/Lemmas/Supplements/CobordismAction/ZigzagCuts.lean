import Canon.Lemmas.Supplements.CobordismAction.StrandBall

/-!
# The cuts of two zigzags

For the values `1` and `-1` of the first parameter the cubic function is `x ↦ x ^ 3 - 3 * a * x` up
to the sign of the last coordinate.  It has a minimum and a saddle when the second parameter is `1`
and no critical point when it is `-1`.

## Main results

* `Supplements.hasGoodCuts_of_sign`: good cuts in terms of the function `x ↦ x ^ 3 - 3 * a * x`.
-/

open HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {k : Fin 3 → ℕ} {c : ∀ i : Fin 3, Fin (k i + 1) → ℝ} {κ a x : ℝ}

/-- For a sign as first parameter the cubic function is odd. -/
theorem cubicValue_of_sign (hκ : κ = 1 ∨ κ = -1) (h : ℝ) :
    cubicValue κ a h = (κ * h) ^ 3 - 3 * a * (κ * h) := by
  rcases hκ with rfl | rfl <;> rw [cubicValue] <;> ring

/-- The slope of the cubic function for a sign as first parameter. -/
theorem cubicSlope_of_sign (hκ : κ = 1 ∨ κ = -1) (h : ℝ) :
    cubicSlope κ a h = 3 * κ * ((κ * h) ^ 2 - a) := by
  rcases hκ with rfl | rfl <;> rw [cubicSlope] <;> ring

/-- For a sign as first parameter good cuts are described by the odd cubic function. -/
theorem hasGoodCuts_of_sign (hκ : κ = 1 ∨ κ = -1) (ha : |a| ≤ 1)
    (h₀ : ∀ j, 15 ≤ |c 0 j|) (h₁ : ∀ j, |c 1 j| ≤ 3) (h₂ : ∀ j, c 2 j ≤ 7 / 2)
    (hwall : ∀ j x, |x + κ * c 1 j| ≤ 1 / 4 → c 2 (Fin.last _) + 1 / 2 ≤ x ^ 3 - 3 * a * x ∨
      x ^ 3 - 3 * a * x + 1 / 8 ≤ c 2 0 - 1 / 2)
    (hlevel : ∀ j x t, 0 ≤ t → t < 1 / 8 → c 1 0 - 1 / 4 < -(κ * x) →
      -(κ * x) < c 1 (Fin.last _) + 1 / 4 → x ^ 2 = a → 1 / 2 < |t - 2 * a * x - c 2 j|) :
    HasGoodCuts c κ a ∅ := by
  have hsq : κ * κ = 1 := by rcases hκ with rfl | rfl <;> norm_num
  refine ⟨?_, ha, h₀, h₁, h₂, fun j h hh => ?_, fun j h t ht₀ ht₁ hh₀ hh₁ hh => ⟨?_, id⟩⟩
  · rcases hκ with rfl | rfl <;> norm_num
  · rw [cubicValue_of_sign hκ]
    refine hwall j _ ?_
    have e : κ * h + κ * c 1 j = -κ * (-h - c 1 j) := by ring
    have e' : |(-κ)| = 1 := by rcases hκ with rfl | rfl <;> norm_num
    rwa [e, abs_mul, e', one_mul]
  · rw [cubicSlope_of_sign hκ]
    intro h₃
    have hκ₀ : 3 * κ ≠ 0 :=
      mul_ne_zero three_ne_zero (left_ne_zero_of_mul (hsq.trans_ne one_ne_zero))
    have h₄ : (κ * h) ^ 2 = a := sub_eq_zero.1 ((mul_eq_zero.1 h₃).resolve_left hκ₀)
    have e : κ * (κ * h) = h := by rw [← mul_assoc, hsq, one_mul]
    refine absurd hh (not_le.2 ?_)
    have h₅ := hlevel j (κ * h) t ht₀ ht₁ (by rwa [e]) (by rwa [e]) h₄
    have e₂ : t + cubicValue κ a h - c 2 j = t - 2 * a * (κ * h) - c 2 j := by
      rw [cubicValue_of_sign hκ, ← h₄]
      ring
    rwa [e₂]

/-- The odd cubic function near its minimum. -/
theorem cubic_near_one (h : |x - 1| ≤ 1 / 4) : -2 ≤ x ^ 3 - 3 * x ∧ x ^ 3 - 3 * x ≤ -(7 / 4) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  have h₃ : (x - 1) ^ 2 ≤ 1 / 16 := by nlinarith
  constructor <;> nlinarith [sq_nonneg (x - 1)]

/-- The odd cubic function near its maximum. -/
theorem cubic_near_neg_one (h : |x + 1| ≤ 1 / 4) : 7 / 4 ≤ x ^ 3 - 3 * x ∧ x ^ 3 - 3 * x ≤ 2 := by
  have h₁ := cubic_near_one (x := -x) (by rwa [← abs_neg, neg_sub, sub_neg_eq_add, add_comm])
  constructor <;> nlinarith [h₁.1, h₁.2]

/-- The cubic function is large behind its maximum. -/
theorem cubic_near_three (ha : |a| ≤ 1) (h : |x - 3| ≤ 1 / 4) : 12 ≤ x ^ 3 - 3 * a * x := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  obtain ⟨h₃, h₄⟩ := abs_le.1 ha
  nlinarith [mul_nonneg (sub_nonneg.2 h₄) (by linarith : (0 : ℝ) ≤ x), sq_nonneg (x - 3)]

/-- The cubic function is small before its minimum. -/
theorem cubic_near_neg_three (ha : |a| ≤ 1) (h : |x + 3| ≤ 1 / 4) : x ^ 3 - 3 * a * x ≤ -12 := by
  have h₁ := cubic_near_three (x := -x) ha (by rwa [← abs_neg, neg_sub, sub_neg_eq_add, add_comm])
  nlinarith

section Regular

variable (hκ : κ = 1 ∨ κ = -1) (h₀ : ∀ j, 15 ≤ |c 0 j|)

include hκ h₀

/-- Cuts before the maximum of the cubic function, with times below the middle, are good. -/
theorem hasGoodCuts_lower (h₁ : ∀ j, κ * c 1 j = 3 ∨ κ * c 1 j = 1)
    (h₂ : ∀ j, c 2 j ∈ Set.Icc (-(7 / 2)) 0) : HasGoodCuts c κ 1 ∅ := by
  have h₃ : ∀ j, |c 1 j| ≤ 3 ∧ 1 ≤ κ * c 1 j := fun j => by
    rcases hκ with rfl | rfl <;> rcases h₁ j with h | h <;>
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
  refine hasGoodCuts_of_sign hκ (by norm_num) h₀ (fun j => (h₃ j).1)
    (fun j => (h₂ j).2.trans (by norm_num)) (fun j x hx => ?_) fun j x t ht₀ ht₁ hx₀ hx₁ hx => ?_
  · rw [mul_one]
    rcases h₁ j with h | h <;> rw [h] at hx
    · have h₄ := cubic_near_neg_three (a := 1) (by norm_num) hx
      exact .inr (by linarith [(h₂ 0).1])
    · have h₄ := cubic_near_neg_one hx
      exact .inl (by linarith [(h₂ (Fin.last _)).2])
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hx.trans (one_pow 2).symm) with rfl | rfl
    · have h₄ := (h₃ 0).2
      have h₅ := (h₃ (Fin.last _)).2
      rcases hκ with rfl | rfl <;> linarith
    · exact lt_abs.2 (.inl (by linarith [(h₂ j).2]))

/-- Cuts behind the minimum of the cubic function, with times above the middle, are good. -/
theorem hasGoodCuts_upper (h₁ : ∀ j, κ * c 1 j = -1 ∨ κ * c 1 j = -3)
    (h₂ : ∀ j, c 2 j ∈ Set.Icc 0 (7 / 2)) : HasGoodCuts c κ 1 ∅ := by
  have h₃ : ∀ j, |c 1 j| ≤ 3 ∧ κ * c 1 j ≤ -1 := fun j => by
    rcases hκ with rfl | rfl <;> rcases h₁ j with h | h <;>
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
  refine hasGoodCuts_of_sign hκ (by norm_num) h₀ (fun j => (h₃ j).1)
    (fun j => (h₂ j).2) (fun j x hx => ?_) fun j x t ht₀ ht₁ hx₀ hx₁ hx => ?_
  · rw [mul_one]
    rcases h₁ j with h | h <;> rw [h] at hx
    · have h₄ := cubic_near_one hx
      exact .inr (by linarith [(h₂ 0).1])
    · have h₄ := cubic_near_three (a := 1) (by norm_num) hx
      exact .inl (by linarith [(h₂ (Fin.last _)).2])
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hx.trans (one_pow 2).symm) with rfl | rfl
    · exact lt_abs.2 (.inr (by linarith [(h₂ j).1]))
    · have h₄ := (h₃ 0).2
      have h₅ := (h₃ (Fin.last _)).2
      rcases hκ with rfl | rfl <;> linarith

/-- Cuts outside both critical points are good when the times in the last direction are outside the
critical values. -/
theorem hasGoodCuts_long (ha : |a| ≤ 1) (h₁ : ∀ j, κ * c 1 j = 3 ∨ κ * c 1 j = -3)
    (h₂ : ∀ j, |c 2 j| ≤ 7 / 2) (h₃ : ∀ j, a < 0 ∨ 5 / 8 + 2 * a < |c 2 j|) :
    HasGoodCuts c κ a ∅ := by
  have h₄ : ∀ j, |c 1 j| ≤ 3 := fun j => by
    rcases hκ with rfl | rfl <;> rcases h₁ j with h | h <;>
      exact abs_le.2 ⟨by linarith, by linarith⟩
  refine hasGoodCuts_of_sign hκ ha h₀ h₄ (fun j => (abs_le.1 (h₂ j)).2) (fun j x hx => ?_)
    fun j x t ht₀ ht₁ hx₀ hx₁ hx => ?_
  · rcases h₁ j with h | h <;> rw [h] at hx
    · have h₅ := cubic_near_neg_three ha hx
      exact .inr (by linarith [(abs_le.1 (h₂ 0)).1])
    · have h₅ := cubic_near_three ha hx
      exact .inl (by linarith [(abs_le.1 (h₂ (Fin.last _))).2])
  · have h₅ : 0 ≤ a := hx ▸ sq_nonneg x
    have h₆ := (h₃ j).resolve_left h₅.not_gt
    have h₇ : |t - 2 * a * x| ≤ 1 / 8 + 2 * a := by
      have h₈ : |x| ≤ 1 := abs_le_of_sq_le_sq (by rw [hx]; linarith [(abs_le.1 ha).2]) one_pos.le
      have h₉ : |2 * a * x| ≤ 2 * a := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * a)]
        exact mul_le_of_le_one_right (by positivity) h₈
      obtain ⟨h₁₀, h₁₁⟩ := abs_le.1 h₉
      exact abs_le.2 ⟨by linarith, by linarith⟩
    linarith [abs_sub_abs_le_abs_sub (c 2 j) (t - 2 * a * x), abs_sub_comm (c 2 j) (t - 2 * a * x)]

/-- At the lowest time the cuts behind the maximum are good. -/
theorem hasGoodCuts_bottom (h₁ : ∀ j, κ * c 1 j ∈ Set.Icc (-3) 1)
    (h₂ : ∀ j, c 2 j = -(7 / 2)) : HasGoodCuts c κ 1 ∅ := by
  refine hasGoodCuts_of_sign hκ (by norm_num) h₀ (fun j => ?_)
    (fun j => by rw [h₂]; norm_num) (fun j x hx => .inl ?_) fun j x t ht₀ ht₁ hx₀ hx₁ hx => ?_
  · have h₃ := h₁ j
    rcases hκ with rfl | rfl <;> exact abs_le.2 ⟨by linarith [h₃.1, h₃.2], by linarith [h₃.1, h₃.2]⟩
  · rw [h₂]
    have h₃ := (abs_le.1 hx).1
    have h₄ := (h₁ j).2
    nlinarith [mul_nonneg (sq_nonneg (x - 1)) (by linarith : (0 : ℝ) ≤ x + 2)]
  · rw [h₂, lt_abs]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hx.trans (one_pow 2).symm) with rfl | rfl <;>
      exact .inl (by linarith)

/-- At the highest time the cuts before the minimum are good. -/
theorem hasGoodCuts_top (h₁ : ∀ j, κ * c 1 j ∈ Set.Icc (-1) 3)
    (h₂ : ∀ j, c 2 j = 7 / 2) : HasGoodCuts c κ 1 ∅ := by
  refine hasGoodCuts_of_sign hκ (by norm_num) h₀ (fun j => ?_)
    (fun j => by rw [h₂]) (fun j x hx => .inr ?_) fun j x t ht₀ ht₁ hx₀ hx₁ hx => ?_
  · have h₃ := h₁ j
    rcases hκ with rfl | rfl <;> exact abs_le.2 ⟨by linarith [h₃.1, h₃.2], by linarith [h₃.1, h₃.2]⟩
  · rw [h₂]
    have h₃ := (abs_le.1 hx).2
    have h₄ := (h₁ j).1
    nlinarith [mul_nonneg (sq_nonneg (x + 1)) (by linarith : (0 : ℝ) ≤ 2 - x)]
  · rw [h₂, lt_abs]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hx.trans (one_pow 2).symm) with rfl | rfl <;>
      exact .inr (by linarith)

end Regular

/-- The cuts around a ball are good for every first parameter. -/
theorem hasGoodCuts_corner (hκ : |κ| ≤ 1) (h₀ : ∀ j, 15 ≤ |c 0 j|)
    (h₁ : ∀ j, c 1 j + κ = -2 ∨ c 1 j + κ = 2 ∨ c 1 j + κ = 0 ∧ ∀ y, c 2 y = 0)
    (h₂ : ∀ j, c 2 j = -(7 / 2) ∨ c 2 j = 0) : HasGoodCuts c κ 1 ∅ := by
  obtain ⟨hκ₀, hκ₁⟩ := abs_le.1 hκ
  have hle : ∀ j, c 2 j ≤ 0 := fun j => by rcases h₂ j with h | h <;> rw [h]; norm_num
  refine ⟨hκ, by norm_num, h₀, fun j => ?_, fun j => (hle j).trans (by norm_num),
    fun j h hh => ?_, fun j h t ht₀ ht₁ _ _ hh => ⟨fun hs => ?_, id⟩⟩
  · rcases h₁ j with h | h | ⟨h, -⟩ <;> exact abs_le.2 ⟨by linarith, by linarith⟩
  · have e : cubicValue κ 1 h = (h - κ) ^ 2 * (κ * (h - κ) + 3) - 2 := by
      rw [cubicValue]
      ring
    have e' : -h - c 1 j = -((h - κ) + (c 1 j + κ)) := by ring
    rw [e', abs_neg] at hh
    rw [e]
    generalize h - κ = x at hh ⊢
    have key : ∀ y : ℝ, |y| ≤ 1 / 4 → 5 / 2 ≤ (2 + y) ^ 2 * (1 - y) := fun y hy => by
      obtain ⟨h₃, h₄⟩ := abs_le.1 hy
      nlinarith [mul_nonneg (sub_nonneg.2 h₃) (sub_nonneg.2 h₄)]
    rcases h₁ j with h | h | ⟨h, h'⟩ <;> rw [h] at hh
    · have h₃ := key (x - 2) (by rwa [sub_eq_add_neg])
      have h₄ := (abs_le.1 hh).1
      refine .inl ?_
      nlinarith [hle (Fin.last _), mul_nonneg (sq_nonneg x)
        (mul_nonneg (by linarith : (0 : ℝ) ≤ κ + 1) (by linarith : (0 : ℝ) ≤ x))]
    · have h₃ := key (-x - 2) (by rwa [← abs_neg, neg_sub, sub_neg_eq_add, add_comm])
      have h₄ := (abs_le.1 hh).2
      refine .inl ?_
      nlinarith [hle (Fin.last _), mul_nonneg (sq_nonneg x)
        (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - κ) (by linarith : (0 : ℝ) ≤ -x))]
    · rw [add_zero] at hh
      obtain ⟨h₃, h₄⟩ := abs_le.1 hh
      have h₅ : |κ * x| ≤ 1 / 4 := by
        rw [abs_mul]
        nlinarith [abs_nonneg κ, abs_nonneg x]
      obtain ⟨h₆, h₇⟩ := abs_le.1 h₅
      have h₈ : x ^ 2 ≤ 1 / 16 := by nlinarith
      refine .inr ?_
      rw [h']
      nlinarith [mul_le_mul h₈ (by linarith : κ * x + 3 ≤ 13 / 4) (by linarith) (by norm_num)]
  · have e : cubicValue κ 1 h = (h - κ) ^ 2 * (κ * (h - κ) + 3) - 2 := by
      rw [cubicValue]
      ring
    have e' : (h - κ) * (κ * (h - κ) + 2) = 0 := by
      rw [cubicSlope] at hs
      linarith
    rw [e] at hh
    generalize h - κ = x at hh e'
    refine absurd hh (not_le.2 (lt_abs.2 ?_))
    rcases mul_eq_zero.1 e' with rfl | h₃
    · rcases h₂ j with h | h <;> rw [h]
      · exact .inl (by linarith)
      · exact .inr (by linarith)
    · have h₄ : κ * x + 3 = 1 := by linarith
      have h₅ : 4 ≤ x ^ 2 := by
        have h₆ : (κ * x) ^ 2 = 4 := by
          rw [eq_neg_of_add_eq_zero_left h₃]
          norm_num
        nlinarith [sq_nonneg x, mul_nonneg (by linarith : (0 : ℝ) ≤ κ + 1)
          (by linarith : (0 : ℝ) ≤ 1 - κ)]
      rw [h₄]
      exact .inl (by linarith [hle j])

/-- The places of the cuts of a zigzag: two in the first direction, four in the second one and three
in the last one. -/
def zigzagCut (i : Fin 3) (n : ℕ) : ℝ := ![-15, -3, -(7 / 2)] i + ![30, 2, 7 / 2] i * n

/-- The cuts of a zigzag in the first direction. -/
theorem zigzagCut_zero (n : ℕ) : zigzagCut 0 n = -15 + 30 * n := rfl

/-- The cuts of a zigzag in the first direction are far outside. -/
theorem le_abs_zigzagCut (j : Fin 2) : 15 ≤ |zigzagCut 0 j| := by
  rw [zigzagCut_zero]
  fin_cases j <;> norm_num

/-- The cuts of a zigzag in the second direction. -/
theorem zigzagCut_one (n : ℕ) : zigzagCut 1 n = -3 + 2 * n := rfl

/-- The cuts of a zigzag in the last direction. -/
theorem zigzagCut_two (n : ℕ) : zigzagCut 2 n = -(7 / 2) + 7 / 2 * n := rfl

/-- The cuts of a zigzag are ordered. -/
theorem monotone_zigzagCut (i : Fin 3) : Monotone (zigzagCut i) := fun m n h => by
  have h₁ : (m : ℝ) ≤ n := by exact_mod_cast h
  have h₂ : 0 ≤ (![30, 2, 7 / 2] : Fin 3 → ℝ) i := by fin_cases i <;> norm_num
  exact add_le_add_right (mul_le_mul_of_nonneg_left h₁ h₂) _

/-- **The cuts of a zigzag.**  A cut through the minimum is good below or above it, and a cut
through the saddle too. -/
theorem hasGoodCuts_zigzagCut (hκ : κ = 1 ∨ κ = -1) (f : ∀ i : Fin 3, Fin (k i + 1) →o ℕ)
    (h₀ : ∀ j, f 0 j ≤ 1) (h₁ : ∀ j, f 1 j ≤ 3) (h₂ : ∀ j, f 2 j ≤ 2)
    (hmin : ∀ j, κ * zigzagCut 1 (f 1 j) = -1 → (∀ y, f 2 y = 0) ∨ ∀ y, 1 ≤ f 2 y)
    (hmax : ∀ j, κ * zigzagCut 1 (f 1 j) = 1 → (∀ y, f 2 y ≤ 1) ∨ ∀ y, f 2 y = 2) :
    HasGoodCuts (fun i j => zigzagCut i (f i j)) κ 1 ∅ := by
  have hlow : ∀ j, -(7 / 2) ≤ zigzagCut 2 (f 2 j) := fun j => by
    have : (0 : ℝ) ≤ f 2 j := Nat.cast_nonneg _
    rw [zigzagCut_two]
    linarith
  have hhigh : ∀ j, zigzagCut 2 (f 2 j) ≤ 7 / 2 := fun j => by
    have : (f 2 j : ℝ) ≤ 2 := by exact_mod_cast h₂ j
    rw [zigzagCut_two]
    linarith
  refine hasGoodCuts_of_sign hκ (by norm_num)
    (fun j => ?_) (fun j => ?_) hhigh (fun j x hx => ?_) fun j x t ht₀ ht₁ _ _ hx => ?_
  · have := h₀ j
    rw [zigzagCut_zero]
    interval_cases f 0 j <;> norm_num
  · have := h₁ j
    rw [zigzagCut_one]
    interval_cases f 1 j <;> norm_num [abs_le]
  · have h₃ : κ * zigzagCut 1 (f 1 j) = -3 ∨ κ * zigzagCut 1 (f 1 j) = -1 ∨
        κ * zigzagCut 1 (f 1 j) = 1 ∨ κ * zigzagCut 1 (f 1 j) = 3 := by
      have := h₁ j
      rw [zigzagCut_one]
      rcases hκ with rfl | rfl <;> interval_cases f 1 j <;> norm_num
    rw [mul_one]
    rcases h₃ with h₃ | h₃ | h₃ | h₃ <;> rw [h₃] at hx
    · have h₄ := cubic_near_three (a := 1) (by norm_num) hx
      exact .inl (by linarith [hhigh (Fin.last _)])
    · have h₄ := cubic_near_one hx
      refine (hmin j h₃).imp (fun h => ?_) fun h => ?_
      · rw [h, zigzagCut_two, Nat.cast_zero]
        linarith
      · have : (1 : ℝ) ≤ f 2 0 := by exact_mod_cast h 0
        rw [zigzagCut_two]
        linarith
    · have h₄ := cubic_near_neg_one hx
      refine (hmax j h₃).imp (fun h => ?_) fun h => ?_
      · have : (f 2 (Fin.last _) : ℝ) ≤ 1 := by exact_mod_cast h (Fin.last _)
        rw [zigzagCut_two]
        linarith
      · rw [h, zigzagCut_two]
        push_cast
        linarith
    · have h₄ := cubic_near_neg_three (a := 1) (by norm_num) hx
      exact .inr (by linarith [hlow 0])
  · have := h₂ j
    rw [zigzagCut_two, lt_abs]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hx.trans (one_pow 2).symm) with rfl | rfl <;>
      interval_cases f 2 j <;> norm_num <;>
      first | exact .inl (by linarith) | exact .inr (by linarith)

end Supplements

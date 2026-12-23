/-
The other points of the long trefoil in a plane orthogonal to its axis.
-/
import Canon.Lemmas.SurfaceKnot.TwistSpun.Angle

/-!
# Points of the long trefoil in one plane

For `|t| ≤ 2` the parameters `u` with `u³ - 3u = t³ - 3t` other than `t` are `thirdLeft t` and
`thirdRight t`.  The angle between the two chords from `t` is `chordGap t`; it is a multiple of
`π` exactly where the cubic is `±1`, at the points `±cubicRoot k`, and this fixes the range of the
gap between these points.

## Main results

* `SurfaceKnot.TwistSpun.thirdLeft_eq`: the three parameters know each other;
* `SurfaceKnot.TwistSpun.chordGap_mem_zero` and the three following ones: the ranges of the gap.
-/

noncomputable section

open Real Set

namespace SurfaceKnot.TwistSpun

/-- The first coordinate of the long trefoil. -/
def cubic (t : ℝ) : ℝ := t ^ 3 - 3 * t

theorem cubic_neg (t : ℝ) : cubic (-t) = -cubic t := by simp only [cubic]; ring

theorem continuous_cubic : Continuous cubic := by unfold cubic; fun_prop

theorem cubic_sub (t u : ℝ) : cubic t - cubic u = (t - u) * (t ^ 2 + t * u + u ^ 2 - 3) := by
  simp only [cubic]; ring

theorem strictMonoOn_cubic : StrictMonoOn cubic (Ici 1) := fun a ha b hb h => by
  have ha : 1 ≤ a := ha
  have := cubic_sub b a
  have : 0 < b ^ 2 + b * a + a ^ 2 - 3 := by nlinarith
  nlinarith [mul_pos (sub_pos.2 h) this]

theorem strictAntiOn_cubic : StrictAntiOn cubic (Icc (-1) 1) := fun a ha b hb h => by
  have := cubic_sub b a
  have : b ^ 2 + b * a + a ^ 2 - 3 < 0 := by nlinarith [ha.1, ha.2, hb.1, hb.2]
  nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 h) this]

theorem strictMonoOn_cubic' : StrictMonoOn cubic (Iic (-1)) := fun a ha b hb h => by
  have := strictMonoOn_cubic (mem_Ici.2 (le_neg.1 (mem_Iic.1 hb)))
    (mem_Ici.2 (le_neg.1 (mem_Iic.1 ha))) (neg_lt_neg h)
  rw [cubic_neg, cubic_neg] at this
  linarith

/-- The smaller of the two other parameters in the plane of `t`. -/
def thirdLeft (t : ℝ) : ℝ := (-t - √(12 - 3 * t ^ 2)) / 2

/-- The larger of the two other parameters in the plane of `t`. -/
def thirdRight (t : ℝ) : ℝ := (-t + √(12 - 3 * t ^ 2)) / 2

theorem continuous_thirdLeft : Continuous thirdLeft := by unfold thirdLeft; fun_prop

theorem continuous_thirdRight : Continuous thirdRight := by unfold thirdRight; fun_prop

theorem thirdLeft_neg (t : ℝ) : thirdLeft (-t) = -thirdRight t := by
  simp only [thirdLeft, thirdRight, neg_sq]; ring

theorem thirdRight_neg (t : ℝ) : thirdRight (-t) = -thirdLeft t := by
  simp only [thirdLeft, thirdRight, neg_sq]; ring

theorem thirdLeft_add_thirdRight (t : ℝ) : thirdLeft t + thirdRight t = -t := by
  simp only [thirdLeft, thirdRight]; ring

theorem thirdLeft_le_thirdRight (t : ℝ) : thirdLeft t ≤ thirdRight t := by
  simp only [thirdLeft, thirdRight]
  linarith [sqrt_nonneg (12 - 3 * t ^ 2)]

theorem thirdLeft_lt_thirdRight {t : ℝ} (ht : t ∈ Ioo (-2) 2) : thirdLeft t < thirdRight t := by
  simp only [thirdLeft, thirdRight]
  have : 0 < √(12 - 3 * t ^ 2) := sqrt_pos.2 (by nlinarith [ht.1, ht.2])
  linarith

/-- Three parameters in one plane, two of them in order, know each other. -/
theorem thirdLeft_eq {a b c : ℝ} (hs : a + b + c = 0) (hp : a * b + b * c + c * a = -3)
    (hbc : b ≤ c) : thirdLeft a = b ∧ thirdRight a = c := by
  have ha : a = -(b + c) := by linarith
  subst ha
  have : √(12 - 3 * (-(b + c)) ^ 2) = c - b := by
    rw [show 12 - 3 * (-(b + c)) ^ 2 = (c - b) ^ 2 by nlinarith, sqrt_sq (sub_nonneg.2 hbc)]
  simp only [thirdLeft, thirdRight, this]
  constructor <;> ring

theorem third_mul (t : ℝ) (ht : t ∈ Icc (-2) 2) : thirdLeft t * thirdRight t = t ^ 2 - 3 := by
  have := sq_sqrt (show 0 ≤ 12 - 3 * t ^ 2 by nlinarith [ht.1, ht.2])
  simp only [thirdLeft, thirdRight]
  linear_combination -(1 / 4 : ℝ) * this

theorem cubic_thirdLeft {t : ℝ} (ht : t ∈ Icc (-2) 2) : cubic (thirdLeft t) = cubic t := by
  have h1 := thirdLeft_add_thirdRight t
  have h2 := third_mul t ht
  rw [eq_sub_of_add_eq' h1] at h2
  simp only [cubic]
  linear_combination (thirdLeft t - t) * (-1 : ℝ) * h2

theorem cubic_thirdRight {t : ℝ} (ht : t ∈ Icc (-2) 2) : cubic (thirdRight t) = cubic t := by
  have := cubic_thirdLeft (t := -t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [thirdLeft_neg, cubic_neg, cubic_neg] at this
  linarith

/-- Two parameters with the same cubic are in each other's planes. -/
theorem eq_third {t u : ℝ} (hne : u ≠ t) (h : cubic u = cubic t) :
    t ∈ Icc (-2) 2 ∧ (u = thirdLeft t ∨ u = thirdRight t) := by
  have hq : u ^ 2 + u * t + t ^ 2 - 3 = 0 := by
    have := cubic_sub u t
    rw [h, sub_self] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (sub_ne_zero.2 hne)
  have ht : t ^ 2 ≤ 4 := by nlinarith [sq_nonneg (2 * u + t)]
  refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
  rcases le_total u (-t - u) with h' | h'
  · exact Or.inl (thirdLeft_eq (a := t) (b := u) (c := -t - u) (by ring) (by linarith) h').1.symm
  · exact Or.inr (thirdLeft_eq (a := t) (b := -t - u) (c := u) (by ring) (by linarith) h').2.symm

theorem thirdLeft_mem {t : ℝ} (ht : t ∈ Icc (-2) 2) : thirdLeft t ∈ Icc (-2) 1 := by
  have hs := sq_sqrt (show 0 ≤ 12 - 3 * t ^ 2 by nlinarith [ht.1, ht.2])
  have h0 := sqrt_nonneg (12 - 3 * t ^ 2)
  simp only [thirdLeft]
  constructor <;> nlinarith [ht.1, ht.2, sq_nonneg (t - 1)]

theorem thirdRight_mem {t : ℝ} (ht : t ∈ Icc (-2) 2) : thirdRight t ∈ Icc (-1) 2 := by
  have := thirdLeft_mem (t := -t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [thirdLeft_neg] at this
  exact ⟨by linarith [this.2], by linarith [this.1]⟩

theorem lt_thirdLeft {t : ℝ} (ht : t ∈ Ico (-2) (-1)) : t < thirdLeft t := by
  have hs := sq_sqrt (show 0 ≤ 12 - 3 * t ^ 2 by nlinarith [ht.1, ht.2])
  have h0 := sqrt_nonneg (12 - 3 * t ^ 2)
  simp only [thirdLeft]
  nlinarith [ht.1, ht.2]

theorem thirdLeft_lt {t : ℝ} (ht : t ∈ Ioc (-1) 2) : thirdLeft t < t := by
  have h0 := sqrt_nonneg (12 - 3 * t ^ 2)
  simp only [thirdLeft]
  rcases lt_or_ge 0 t with h | h
  · linarith
  · have hs := sq_sqrt (show 0 ≤ 12 - 3 * t ^ 2 by nlinarith [ht.1])
    nlinarith [ht.1]

theorem thirdRight_lt {t : ℝ} (ht : t ∈ Ioc 1 2) : thirdRight t < t := by
  have := lt_thirdLeft (t := -t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [thirdLeft_neg] at this
  linarith

theorem lt_thirdRight {t : ℝ} (ht : t ∈ Ico (-2) 1) : t < thirdRight t := by
  have := thirdLeft_lt (t := -t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [thirdLeft_neg] at this
  linarith

theorem chordP_eq (u : ℝ) : chordP u = cubic u + u := by simp only [chordP, cubic]; ring

theorem chordQ_eq (u : ℝ) : chordQ u = cubic u * u + 1 := by simp only [chordQ, cubic]; ring

/-- The chords in one plane are parallel only where the cubic is `±1`. -/
theorem chord_mul_sin_sub_chordAngle {u w : ℝ} (h : cubic u = cubic w) :
    √(chordNormSq u) * √(chordNormSq w) * sin (chordAngle u - chordAngle w) =
      (u - w) * (1 - cubic u ^ 2) := by
  have := chord_mul_sin_sub (chordAngle u) w
  rw [mul_assoc, this, mul_sub, ← mul_assoc, ← mul_assoc, sin_chordAngle, cos_chordAngle,
    chordP_eq, chordQ_eq, chordP_eq, chordQ_eq, ← h]
  ring

/-- The angle between the two chords from `t`. -/
def chordGap (t : ℝ) : ℝ := chordAngle (thirdLeft t) - chordAngle (thirdRight t)

theorem continuous_chordGap : Continuous chordGap :=
  (continuous_chordAngle.comp continuous_thirdLeft).sub
    (continuous_chordAngle.comp continuous_thirdRight)

theorem chordGap_neg (t : ℝ) : chordGap (-t) = chordGap t := by
  simp only [chordGap, thirdLeft_neg, thirdRight_neg, chordAngle_neg]; ring

theorem chordGap_ne_int_mul_pi {t : ℝ} (ht : t ∈ Ioo (-2) 2) (h : cubic t ^ 2 ≠ 1) (k : ℤ) :
    chordGap t ≠ k * π := fun he => by
  have ht' : t ∈ Icc (-2) 2 := Ioo_subset_Icc_self ht
  have := chord_mul_sin_sub_chordAngle ((cubic_thirdLeft ht').trans (cubic_thirdRight ht').symm)
  rw [show chordAngle (thirdLeft t) - chordAngle (thirdRight t) = k * π from he, sin_int_mul_pi,
    mul_zero, cubic_thirdLeft ht'] at this
  rcases mul_eq_zero.1 this.symm with e | e
  · linarith [thirdLeft_lt_thirdRight ht]
  · exact h (by linarith)

/-- The positive roots of `u³ - 3u = ±1`. -/
def cubicRoot (k : ℕ) : ℝ := 2 * cos (k * π / 9)

theorem cubic_cubicRoot (k : ℕ) : cubic (cubicRoot k) = 2 * cos (k * π / 3) := by
  rw [show (k : ℝ) * π / 3 = 3 * (k * π / 9) by ring, cos_three_mul]
  simp only [cubic, cubicRoot]
  ring

theorem cubic_cubicRoot_one : cubic (cubicRoot 1) = 1 := by
  rw [cubic_cubicRoot, Nat.cast_one, one_mul, cos_pi_div_three]; norm_num

theorem cubic_cubicRoot_two : cubic (cubicRoot 2) = -1 := by
  rw [cubic_cubicRoot, show ((2 : ℕ) : ℝ) * π / 3 = π - π / 3 by push_cast; ring, cos_pi_sub,
    cos_pi_div_three]
  norm_num

theorem cubic_cubicRoot_four : cubic (cubicRoot 4) = -1 := by
  rw [cubic_cubicRoot, show ((4 : ℕ) : ℝ) * π / 3 = π / 3 + π by push_cast; ring, cos_add_pi,
    cos_pi_div_three]
  norm_num

theorem cubicRoot_one_lt : cubicRoot 1 < 2 := by
  have := cos_lt_cos_of_nonneg_of_le_pi le_rfl (show π / 9 ≤ π by linarith [pi_pos])
    (show 0 < π / 9 by positivity)
  simp only [cubicRoot, Nat.cast_one, one_mul]
  linarith [cos_zero]

theorem cubicRoot_two_lt_one : cubicRoot 2 < cubicRoot 1 := by
  have := cos_lt_cos_of_nonneg_of_le_pi (show (0 : ℝ) ≤ π / 9 by positivity)
    (show 2 * π / 9 ≤ π by linarith [pi_pos]) (show π / 9 < 2 * π / 9 by linarith [pi_pos])
  simp only [cubicRoot, Nat.cast_one, Nat.cast_ofNat, one_mul]
  linarith

theorem sqrt_two_lt_cubicRoot_two : √2 < cubicRoot 2 := by
  have := cos_lt_cos_of_nonneg_of_le_pi (show (0 : ℝ) ≤ 2 * π / 9 by positivity)
    (show π / 4 ≤ π by linarith [pi_pos]) (show 2 * π / 9 < π / 4 by linarith [pi_pos])
  rw [cos_pi_div_four] at this
  simp only [cubicRoot, Nat.cast_ofNat]
  linarith

theorem one_lt_cubicRoot_two : 1 < cubicRoot 2 :=
  lt_trans (by rw [lt_sqrt zero_le_one]; norm_num) sqrt_two_lt_cubicRoot_two

theorem cubicRoot_four_mem : cubicRoot 4 ∈ Ioo 0 1 := by
  constructor
  · refine mul_pos two_pos (cos_pos_of_mem_Ioo ⟨?_, ?_⟩) <;> push_cast <;> linarith [pi_pos]
  · have := cos_lt_cos_of_nonneg_of_le_pi (show (0 : ℝ) ≤ π / 3 by positivity)
      (show 4 * π / 9 ≤ π by linarith [pi_pos]) (show π / 3 < 4 * π / 9 by linarith [pi_pos])
    rw [cos_pi_div_three] at this
    simp only [cubicRoot, Nat.cast_ofNat]
    linarith

theorem thirdLeft_cubicRoot_one :
    thirdLeft (cubicRoot 1) = -cubicRoot 2 ∧ thirdRight (cubicRoot 1) = -cubicRoot 4 := by
  have h1 := cubicRoot_two_lt_one
  have h2 := cubicRoot_four_mem
  have h3 := one_lt_cubicRoot_two
  have e2 : cubic (-cubicRoot 2) = cubic (cubicRoot 1) := by
    rw [cubic_neg, cubic_cubicRoot_two, cubic_cubicRoot_one, neg_neg]
  have e4 : cubic (-cubicRoot 4) = cubic (cubicRoot 1) := by
    rw [cubic_neg, cubic_cubicRoot_four, cubic_cubicRoot_one, neg_neg]
  have f2 := (eq_third (show -cubicRoot 2 ≠ cubicRoot 1 by intro h; linarith) e2).2
  have f4 := (eq_third (show -cubicRoot 4 ≠ cubicRoot 1 by intro h; linarith [h2.1]) e4).2
  have := thirdLeft_le_thirdRight (cubicRoot 1)
  rcases f2 with f2 | f2 <;> rcases f4 with f4 | f4 <;>
    first
      | exact ⟨f2.symm, f4.symm⟩
      | (exfalso; linarith [h2.2])

/-- The three roots of `u³ - 3u = 1` add up to zero and have pairwise products adding up to
`-3`. -/
theorem cubicRoot_relations : cubicRoot 1 = cubicRoot 2 + cubicRoot 4 ∧
    cubicRoot 2 * cubicRoot 4 = cubicRoot 1 ^ 2 - 3 := by
  obtain ⟨e2, e4⟩ := thirdLeft_cubicRoot_one
  have h1 := thirdLeft_add_thirdRight (cubicRoot 1)
  have h2 := third_mul (cubicRoot 1)
    ⟨by linarith [cubicRoot_two_lt_one, one_lt_cubicRoot_two], cubicRoot_one_lt.le⟩
  rw [e2, e4] at h1 h2
  exact ⟨by linarith, by linarith⟩

theorem thirdLeft_cubicRoot_two :
    thirdLeft (cubicRoot 2) = -cubicRoot 1 ∧ thirdRight (cubicRoot 2) = cubicRoot 4 := by
  obtain ⟨h1, h2⟩ := cubicRoot_relations
  refine thirdLeft_eq (by linarith) ?_ (by linarith [cubicRoot_four_mem.1,
    one_lt_cubicRoot_two])
  rw [h1] at h2 ⊢
  linarith

theorem thirdLeft_cubicRoot_four :
    thirdLeft (cubicRoot 4) = -cubicRoot 1 ∧ thirdRight (cubicRoot 4) = cubicRoot 2 := by
  obtain ⟨h1, h2⟩ := cubicRoot_relations
  refine thirdLeft_eq (by linarith) ?_ (by linarith [cubicRoot_four_mem.1,
    one_lt_cubicRoot_two, cubicRoot_two_lt_one])
  rw [h1] at h2 ⊢
  linarith

theorem chordAngle_cubicRoot_one : chordAngle (cubicRoot 1) = -(7 * π / 4) := by
  have hm := chordAngle_mem_second (sqrt_two_lt_cubicRoot_two.trans cubicRoot_two_lt_one)
  refine chordAngle_eq_of_mem (a := -(2 * π)) ⟨hm.1, by linarith [hm.2]⟩
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ ?_
  rw [show -(7 * π / 4) = π / 4 - 2 * π by ring, cos_sub_two_pi, sin_sub_two_pi, cos_pi_div_four,
    sin_pi_div_four, chordP_eq, chordQ_eq, cubic_cubicRoot_one]
  ring

theorem chordAngle_cubicRoot_two : chordAngle (cubicRoot 2) = -(5 * π / 4) := by
  have hm := chordAngle_mem_second sqrt_two_lt_cubicRoot_two
  refine chordAngle_eq_of_mem (a := -(2 * π)) ⟨hm.1, by linarith [hm.2]⟩
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ ?_
  rw [show -(5 * π / 4) = (π - π / 4) - 2 * π by ring, cos_sub_two_pi, sin_sub_two_pi, cos_pi_sub,
    sin_pi_sub, cos_pi_div_four, sin_pi_div_four, chordP_eq, chordQ_eq, cubic_cubicRoot_two]
  ring

theorem chordAngle_cubicRoot_four : chordAngle (cubicRoot 4) = -(π / 4) := by
  have hm := chordAngle_mem_first
    ⟨cubicRoot_four_mem.1, cubicRoot_four_mem.2.trans (by rw [lt_sqrt zero_le_one]; norm_num)⟩
  refine chordAngle_eq_of_mem (a := -π) ⟨hm.1, by simpa using hm.2⟩
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ ?_
  rw [cos_neg, sin_neg, cos_pi_div_four, sin_pi_div_four, chordP_eq, chordQ_eq,
    cubic_cubicRoot_four]
  ring

theorem chordGap_cubicRoot_one : chordGap (cubicRoot 1) = π := by
  rw [chordGap, thirdLeft_cubicRoot_one.1, thirdLeft_cubicRoot_one.2, chordAngle_neg,
    chordAngle_neg, chordAngle_cubicRoot_two, chordAngle_cubicRoot_four]
  ring

theorem chordGap_cubicRoot_two : chordGap (cubicRoot 2) = 2 * π := by
  rw [chordGap, thirdLeft_cubicRoot_two.1, thirdLeft_cubicRoot_two.2, chordAngle_neg,
    chordAngle_cubicRoot_one, chordAngle_cubicRoot_four]
  ring

theorem chordGap_cubicRoot_four : chordGap (cubicRoot 4) = 3 * π := by
  rw [chordGap, thirdLeft_cubicRoot_four.1, thirdLeft_cubicRoot_four.2, chordAngle_neg,
    chordAngle_cubicRoot_one, chordAngle_cubicRoot_two]
  ring

theorem chordGap_two : chordGap 2 = 0 := by
  have : √(12 - 3 * (2 : ℝ) ^ 2) = 0 := by norm_num
  simp [chordGap, thirdLeft, thirdRight, this]

theorem chordGap_zero : chordGap 0 = 10 * π / 3 := by
  obtain ⟨h1, h2⟩ := thirdLeft_eq (a := 0) (b := -√3) (c := √3) (by ring)
    (by linear_combination -1 * sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num))
    (neg_le_self (sqrt_nonneg 3))
  rw [chordGap, h1, h2, chordAngle_neg, chordAngle_sqrt_three]
  ring

/-- A continuous function that avoids the multiples of `π` on a preconnected set stays between
two of them. -/
theorem mem_Ioo_of_isPreconnected {f : ℝ → ℝ} {J : Set ℝ} (hJ : IsPreconnected J)
    (hf : ContinuousOn f J) {k : ℤ} (hne : ∀ x ∈ J, ∀ m : ℤ, f x ≠ m * π) {a : ℝ} (ha : a ∈ J)
    (hfa : f a ∈ Ioo (k * π) ((k + 1) * π)) {x : ℝ} (hx : x ∈ J) :
    f x ∈ Ioo (k * π) ((k + 1) * π) := by
  refine ⟨?_, ?_⟩ <;> by_contra h
  · obtain ⟨y, hy, e⟩ := hJ.intermediate_value hx ha hf ⟨not_lt.1 h, hfa.1.le⟩
    exact hne y hy k e
  · obtain ⟨y, hy, e⟩ := hJ.intermediate_value ha hx hf ⟨hfa.2.le, not_lt.1 h⟩
    exact hne y hy (k + 1) (by push_cast; linarith)

/-- Between parameters at which it is `kπ` and `(k+1)π` the gap stays between these values. -/
theorem chordGap_mem_of_endpoints {a b : ℝ} {k : ℤ}
    (hne : ∀ t ∈ Ioo a b, ∀ m : ℤ, chordGap t ≠ m * π) (ha : chordGap a = (k + 1) * π)
    (hb : chordGap b = k * π) {t : ℝ} (ht : t ∈ Ioo a b) :
    chordGap t ∈ Ioo (k * π) ((k + 1) * π) := by
  have hc := continuous_chordGap.continuousOn (s := Icc a b)
  refine ⟨?_, ?_⟩ <;> by_contra h
  · obtain ⟨y, hy, e⟩ := intermediate_value_Icc' ht.1.le
      (hc.mono (Icc_subset_Icc_right ht.2.le))
      (show (k : ℝ) * π ∈ Icc (chordGap t) (chordGap a) from
        ⟨not_lt.1 h, by rw [ha]; linarith [pi_pos]⟩)
    refine hne y ⟨lt_of_le_of_ne hy.1 ?_, hy.2.trans_lt ht.2⟩ k e
    rintro rfl; linarith [pi_pos]
  · obtain ⟨y, hy, e⟩ := intermediate_value_Icc' ht.2.le
      (hc.mono (Icc_subset_Icc_left ht.1.le))
      (show ((k : ℝ) + 1) * π ∈ Icc (chordGap b) (chordGap t) from
        ⟨by rw [hb]; linarith [pi_pos], not_lt.1 h⟩)
    refine hne y ⟨ht.1.trans_le hy.1, lt_of_le_of_ne hy.2 ?_⟩ (k + 1) (by push_cast; linarith)
    rintro rfl; linarith [pi_pos]

theorem chordGap_abs (t : ℝ) : chordGap |t| = chordGap t := by
  rcases abs_choice t with h | h <;> rw [h]
  exact chordGap_neg t

theorem cubic_sq_ne_one_of_mem_inner {t : ℝ} (ht : t ∈ Ioo 0 (cubicRoot 4)) :
    cubic t ^ 2 ≠ 1 := fun h => by
  have h1 := strictAntiOn_cubic ⟨by linarith [ht.1], by linarith [ht.2, cubicRoot_four_mem.2]⟩
    ⟨by linarith [cubicRoot_four_mem.1], cubicRoot_four_mem.2.le⟩ ht.2
  have h2 := strictAntiOn_cubic ⟨by norm_num, by norm_num⟩
    ⟨by linarith [ht.1], by linarith [ht.2, cubicRoot_four_mem.2]⟩ ht.1
  rw [cubic_cubicRoot_four] at h1
  simp only [cubic] at h2
  nlinarith [show cubic t = t ^ 3 - 3 * t from rfl]

theorem cubic_sq_ne_one_of_mem_middle {t : ℝ} (ht : t ∈ Ioo (cubicRoot 4) (cubicRoot 2)) :
    cubic t ^ 2 ≠ 1 := fun h => by
  have h4 := cubicRoot_four_mem
  have : cubic t < -1 := by
    rcases le_total t 1 with h1 | h1
    · rw [← cubic_cubicRoot_four]
      exact strictAntiOn_cubic ⟨by linarith [h4.1], h4.2.le⟩ ⟨by linarith [ht.1, h4.1], h1⟩ ht.1
    · rw [← cubic_cubicRoot_two]
      exact strictMonoOn_cubic h1 one_lt_cubicRoot_two.le ht.2
  nlinarith

theorem cubic_sq_ne_one_of_mem_outer {t : ℝ}
    (ht : t ∈ Ioo (cubicRoot 2) (cubicRoot 1) ∪ Ioi (cubicRoot 1)) : cubic t ^ 2 ≠ 1 := fun h => by
  rcases ht with ht | ht
  · have h1 := strictMonoOn_cubic one_lt_cubicRoot_two.le
      (one_lt_cubicRoot_two.le.trans ht.1.le) ht.1
    have h2 := strictMonoOn_cubic (one_lt_cubicRoot_two.le.trans ht.1.le)
      (one_lt_cubicRoot_two.trans cubicRoot_two_lt_one).le ht.2
    rw [cubic_cubicRoot_two] at h1
    rw [cubic_cubicRoot_one] at h2
    nlinarith
  · have h1 := strictMonoOn_cubic (one_lt_cubicRoot_two.trans cubicRoot_two_lt_one).le
      ((one_lt_cubicRoot_two.trans cubicRoot_two_lt_one).trans ht).le ht
    rw [cubic_cubicRoot_one] at h1
    nlinarith

theorem chordGap_mem_zero {t : ℝ} (ht : |t| ∈ Ioo (cubicRoot 1) 2) :
    chordGap t ∈ Ioo 0 π := by
  rw [← chordGap_abs]
  have := chordGap_mem_of_endpoints (a := cubicRoot 1) (b := 2) (k := 0) (fun s hs m => ?_)
    (by simpa using chordGap_cubicRoot_one) (by simpa using chordGap_two) ht
  · simpa using this
  · exact chordGap_ne_int_mul_pi
      ⟨by linarith [hs.1, cubicRoot_two_lt_one, one_lt_cubicRoot_two], hs.2⟩
      (cubic_sq_ne_one_of_mem_outer (Or.inr hs.1)) m

theorem chordGap_mem_one {t : ℝ} (ht : |t| ∈ Ioo (cubicRoot 2) (cubicRoot 1)) :
    chordGap t ∈ Ioo π (2 * π) := by
  rw [← chordGap_abs]
  have := chordGap_mem_of_endpoints (a := cubicRoot 2) (b := cubicRoot 1) (k := 1)
    (fun s hs m => ?_)
    (by rw [chordGap_cubicRoot_two]; norm_num) (by rw [chordGap_cubicRoot_one]; norm_num) ht
  · norm_num at this; exact this
  · exact chordGap_ne_int_mul_pi
      ⟨by linarith [hs.1, one_lt_cubicRoot_two], hs.2.trans cubicRoot_one_lt⟩
      (cubic_sq_ne_one_of_mem_outer (Or.inl hs)) m

theorem chordGap_mem_two {t : ℝ} (ht : |t| ∈ Ioo (cubicRoot 4) (cubicRoot 2)) :
    chordGap t ∈ Ioo (2 * π) (3 * π) := by
  rw [← chordGap_abs]
  have := chordGap_mem_of_endpoints (a := cubicRoot 4) (b := cubicRoot 2) (k := 2)
    (fun s hs m => ?_)
    (by rw [chordGap_cubicRoot_four]; norm_num) (by rw [chordGap_cubicRoot_two]; norm_num) ht
  · norm_num at this; exact this
  · exact chordGap_ne_int_mul_pi
      ⟨by linarith [hs.1, cubicRoot_four_mem.1],
        hs.2.trans (cubicRoot_two_lt_one.trans cubicRoot_one_lt)⟩
      (cubic_sq_ne_one_of_mem_middle hs) m

theorem chordGap_mem_three {t : ℝ} (ht : |t| < cubicRoot 4) :
    chordGap t ∈ Ioo (3 * π) (4 * π) := by
  rw [← chordGap_abs]
  have := mem_Ioo_of_isPreconnected (k := 3) isPreconnected_Ico
    continuous_chordGap.continuousOn (fun s hs m => ?_)
    (show (0 : ℝ) ∈ Ico 0 (cubicRoot 4) from ⟨le_rfl, cubicRoot_four_mem.1⟩)
    (by rw [chordGap_zero]; push_cast; constructor <;> linarith [pi_pos])
    (show |t| ∈ Ico 0 (cubicRoot 4) from ⟨abs_nonneg t, ht⟩)
  · norm_num at this; exact this
  · refine chordGap_ne_int_mul_pi
      ⟨by linarith [hs.1], by linarith [hs.2, cubicRoot_four_mem.2]⟩ ?_ m
    rcases eq_or_lt_of_le hs.1 with e | e
    · rw [← e]; norm_num [cubic]
    · exact cubic_sq_ne_one_of_mem_inner ⟨e, hs.2⟩

end SurfaceKnot.TwistSpun

/-
The lower decker set of the turning long trefoil and its colouring.
-/
import Canon.Lemmas.SurfaceKnot.TwistSpun.Partner
import Mathlib.Data.ZMod.Basic

/-!
# The lower decker set of the turning trefoil

When the long trefoil is turned by the angle `φ` about its axis, the points `(φ, t)` that lie below
another point form two families of curves, `φ ≡ deckerPlus t` and `φ ≡ deckerMinus t` modulo `2π`.
Counting the curves passed gives two integers, and from them the function `colourShift` with
values in `ℤ/3`, which is constant on each piece between the curves.

## Main results

* `SurfaceKnot.TwistSpun.eventually_colourShift_eq`: it is locally constant off the closed lower
  decker set.
-/

noncomputable section

open Real Set Filter Topology

namespace SurfaceKnot.TwistSpun

/-- The angles, modulo `2π`, at which the point at `t` lies below the point at `thirdRight t`. -/
def deckerPlus (t : ℝ) : ℝ := chordAngle (thirdLeft t) + if t < 1 then π else 0

/-- The angles, modulo `2π`, at which the point at `t` lies below the point at `thirdLeft t`. -/
def deckerMinus (t : ℝ) : ℝ := chordAngle (thirdRight t) + if t < -1 then π else 0

/-- The number of curves of the first family passed at `(φ, t)`. -/
def turnsPlus (q : ℝ × ℝ) : ℤ := ⌊(q.1 - deckerPlus q.2) / (2 * π)⌋

/-- The number of curves of the second family passed at `(φ, t)`. -/
def turnsMinus (q : ℝ × ℝ) : ℤ := ⌊(q.1 - deckerMinus q.2) / (2 * π)⌋

/-- The value of the colouring for given numbers of curves passed; the flag says `t < 0`. -/
def shiftOfTurns (left : Bool) (n m : ℤ) : ZMod 3 :=
  if 3 ∣ n - m then 0 else if Even (if left then n else m) then 1 else -1

/-- The standard colouring of the turning trefoil, for the base colour `0` and the step `1`. -/
def colourShift (q : ℝ × ℝ) : ZMod 3 :=
  if q.2 ∈ Ioo (-2) 2 then shiftOfTurns (q.2 < 0) (turnsPlus q) (turnsMinus q) else 0

/-- The closure of the set of points below another one. -/
def lowerSet : Set (ℝ × ℝ) :=
  {q | q.2 ∈ Icc (-2) 2 ∧
    (sin (q.1 - chordAngle (thirdLeft q.2)) = 0 ∧
        0 ≤ (q.2 - thirdRight q.2) * cos (q.1 - chordAngle (thirdLeft q.2)) ∨
      sin (q.1 - chordAngle (thirdRight q.2)) = 0 ∧
        0 ≤ (q.2 - thirdLeft q.2) * cos (q.1 - chordAngle (thirdRight q.2)))}

theorem isClosed_lowerSet : IsClosed lowerSet := by
  have h1 : Continuous fun q : ℝ × ℝ => q.1 - chordAngle (thirdLeft q.2) :=
    continuous_fst.sub (continuous_chordAngle.comp (continuous_thirdLeft.comp continuous_snd))
  have h2 : Continuous fun q : ℝ × ℝ => q.1 - chordAngle (thirdRight q.2) :=
    continuous_fst.sub (continuous_chordAngle.comp (continuous_thirdRight.comp continuous_snd))
  exact (isClosed_Icc.preimage continuous_snd).inter
    (((isClosed_eq (continuous_sin.comp h1) continuous_const).inter
      (isClosed_le continuous_const ((continuous_snd.sub
        (continuous_thirdRight.comp continuous_snd)).mul (continuous_cos.comp h1)))).union
    ((isClosed_eq (continuous_sin.comp h2) continuous_const).inter
      (isClosed_le continuous_const ((continuous_snd.sub
        (continuous_thirdLeft.comp continuous_snd)).mul (continuous_cos.comp h2)))))

theorem sin_eq_zero_and_cos_pos_iff {x : ℝ} :
    sin x = 0 ∧ 0 ≤ cos x ↔ ∃ k : ℤ, x = 2 * π * k := by
  constructor
  · rintro ⟨hs, hc⟩
    rcases sin_eq_zero_iff_cos_eq.1 hs with h | h
    · obtain ⟨k, hk⟩ := (cos_eq_one_iff x).1 h
      exact ⟨k, by linarith⟩
    · linarith
  · rintro ⟨k, rfl⟩
    rw [show 2 * π * (k : ℝ) = k * (2 * π) by ring, cos_int_mul_two_pi]
    exact ⟨sin_eq_zero_iff.2 ⟨2 * k, by push_cast; ring⟩, zero_le_one⟩

theorem sin_eq_zero_and_cos_neg_iff {x : ℝ} :
    sin x = 0 ∧ cos x ≤ 0 ↔ ∃ k : ℤ, x = π + 2 * π * k := by
  have := sin_eq_zero_and_cos_pos_iff (x := x - π)
  rw [sin_sub_pi, cos_sub_pi, neg_eq_zero, neg_nonneg] at this
  simp only [this, sub_eq_iff_eq_add']

theorem mul_nonneg_left_iff {a b : ℝ} (ha : a < 0) : 0 ≤ a * b ↔ b ≤ 0 :=
  ⟨fun h => by nlinarith, fun h => mul_nonneg_of_nonpos_of_nonpos ha.le h⟩

theorem mem_plus_iff {φ t : ℝ} (ht : t ∈ Icc (-2) 2) (h1 : t ≠ 1) :
    sin (φ - chordAngle (thirdLeft t)) = 0 ∧
        0 ≤ (t - thirdRight t) * cos (φ - chordAngle (thirdLeft t)) ↔
      ∃ k : ℤ, φ - deckerPlus t = 2 * π * k := by
  rcases lt_or_gt_of_ne h1 with h | h
  · rw [mul_nonneg_left_iff (sub_neg.2 (lt_thirdRight ⟨ht.1, h⟩)), sin_eq_zero_and_cos_neg_iff,
      deckerPlus, if_pos h]
    exact exists_congr fun k => ⟨fun e => by linarith, fun e => by linarith⟩
  · rw [mul_nonneg_iff_of_pos_left (sub_pos.2 (thirdRight_lt ⟨h, ht.2⟩)),
      sin_eq_zero_and_cos_pos_iff, deckerPlus, if_neg (not_lt.2 h.le), add_zero]

theorem mem_minus_iff {φ t : ℝ} (ht : t ∈ Icc (-2) 2) (h1 : t ≠ -1) :
    sin (φ - chordAngle (thirdRight t)) = 0 ∧
        0 ≤ (t - thirdLeft t) * cos (φ - chordAngle (thirdRight t)) ↔
      ∃ k : ℤ, φ - deckerMinus t = 2 * π * k := by
  rcases lt_or_gt_of_ne h1 with h | h
  · rw [mul_nonneg_left_iff (sub_neg.2 (lt_thirdLeft ⟨ht.1, h⟩)), sin_eq_zero_and_cos_neg_iff,
      deckerMinus, if_pos h]
    exact exists_congr fun k => ⟨fun e => by linarith, fun e => by linarith⟩
  · rw [mul_nonneg_iff_of_pos_left (sub_pos.2 (thirdLeft_lt ⟨h, ht.2⟩)),
      sin_eq_zero_and_cos_pos_iff, deckerMinus, if_neg (not_lt.2 h.le), add_zero]

theorem floor_div_eventually_eq {X : Type*} [TopologicalSpace X] {x : X} {f : X → ℝ}
    (hf : ContinuousAt f x) (h : ∀ k : ℤ, f x ≠ 2 * π * k) :
    ∀ᶠ y in 𝓝 x, ⌊f y / (2 * π)⌋ = ⌊f x / (2 * π)⌋ := by
  set n := ⌊f x / (2 * π)⌋
  have h2 : (0 : ℝ) < 2 * π := by positivity
  have hlo : (n : ℝ) < f x / (2 * π) := lt_of_le_of_ne (Int.floor_le _) fun e =>
    h n (by rw [e]; field_simp)
  have hhi : f x / (2 * π) < n + 1 := Int.lt_floor_add_one _
  filter_upwards [(hf.div_const (2 * π)).eventually (Ioo_mem_nhds hlo hhi)] with y hy
  exact Int.floor_eq_iff.2 ⟨hy.1.le, hy.2⟩

theorem continuousAt_deckerPlus {t : ℝ} (h : t ≠ 1) : ContinuousAt deckerPlus t := by
  refine (continuous_chordAngle.comp continuous_thirdLeft).continuousAt.add ?_
  rcases lt_or_gt_of_ne h with h | h
  · exact (continuousAt_const (y := π)).congr
      ((eventually_lt_nhds h).mono fun s hs => (if_pos hs).symm)
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      ((eventually_gt_nhds h).mono fun s hs => (if_neg (not_lt.2 (le_of_lt hs))).symm)

theorem continuousAt_deckerMinus {t : ℝ} (h : t ≠ -1) : ContinuousAt deckerMinus t := by
  refine (continuous_chordAngle.comp continuous_thirdRight).continuousAt.add ?_
  rcases lt_or_gt_of_ne h with h | h
  · exact (continuousAt_const (y := π)).congr
      ((eventually_lt_nhds h).mono fun s hs => (if_pos hs).symm)
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      ((eventually_gt_nhds h).mono fun s hs => (if_neg (not_lt.2 (le_of_lt hs))).symm)

theorem eventually_turnsPlus_eq {q : ℝ × ℝ} (h1 : q.2 ≠ 1)
    (h : ∀ k : ℤ, q.1 - deckerPlus q.2 ≠ 2 * π * k) :
    ∀ᶠ q' in 𝓝 q, turnsPlus q' = turnsPlus q :=
  floor_div_eventually_eq
    (continuous_fst.continuousAt.sub
      ((continuousAt_deckerPlus h1).comp continuous_snd.continuousAt))
    h

theorem eventually_turnsMinus_eq {q : ℝ × ℝ} (h1 : q.2 ≠ -1)
    (h : ∀ k : ℤ, q.1 - deckerMinus q.2 ≠ 2 * π * k) :
    ∀ᶠ q' in 𝓝 q, turnsMinus q' = turnsMinus q :=
  floor_div_eventually_eq
    (continuous_fst.continuousAt.sub
      ((continuousAt_deckerMinus h1).comp continuous_snd.continuousAt)) h

/-- The two angles of a parameter differ by `chordGap`, plus a half turn between `-1` and `1`. -/
theorem deckerPlus_sub_deckerMinus (t : ℝ) :
    deckerPlus t - deckerMinus t = chordGap t + if t ∈ Ico (-1) 1 then π else 0 := by
  simp only [deckerPlus, deckerMinus, chordGap, mem_Ico]
  split_ifs with a b c <;> first | ring1 | (exfalso; linarith [c.1]) | (exfalso; grind)

theorem turns_sub (φ t : ℝ) {k : ℤ}
    (h : deckerPlus t - deckerMinus t ∈ Ioo (2 * π * k) (2 * π * (k + 1))) :
    turnsPlus (φ, t) - turnsMinus (φ, t) = -k - 1 ∨
      turnsPlus (φ, t) - turnsMinus (φ, t) = -k := by
  simp only [turnsPlus, turnsMinus]
  have h2 : (0 : ℝ) < 2 * π := by positivity
  set a := (φ - deckerMinus t) / (2 * π)
  set b := (φ - deckerPlus t) / (2 * π)
  have hab : a - b = (deckerPlus t - deckerMinus t) / (2 * π) := by
    simp only [a, b]; ring
  have l : (k : ℝ) < a - b := by rw [hab, lt_div_iff₀ h2]; linarith [h.1]
  have u : a - b < k + 1 := by rw [hab, div_lt_iff₀ h2]; linarith [h.2]
  have h3 := Int.floor_le a
  have h4 := Int.lt_floor_add_one a
  have h5 := Int.floor_le b
  have h6 := Int.lt_floor_add_one b
  have r1 : ((⌊b⌋ - ⌊a⌋ : ℤ) : ℝ) < ((-k + 1 : ℤ) : ℝ) := by push_cast; linarith
  have r2 : ((-k - 2 : ℤ) : ℝ) < ((⌊b⌋ - ⌊a⌋ : ℤ) : ℝ) := by push_cast; linarith
  have r1' : ⌊b⌋ - ⌊a⌋ < -k + 1 := by exact_mod_cast r1
  have r2' : -k - 2 < ⌊b⌋ - ⌊a⌋ := by exact_mod_cast r2
  omega

theorem decker_gap_near_neg_one :
    ∀ᶠ t in 𝓝 (-1 : ℝ),
      deckerPlus t - deckerMinus t ∈ Ioo (2 * π * (1 : ℤ)) (2 * π * ((1 : ℤ) + 1)) := by
  have h4 := cubicRoot_four_mem
  have hc := one_lt_cubicRoot_two
  filter_upwards [Ioo_mem_nhds (neg_lt_neg hc) (neg_lt_neg h4.2)] with t ht
  have := chordGap_mem_two (t := t) (by
    rw [abs_of_neg (by linarith [ht.2, h4.1])]; constructor <;> linarith [ht.1, ht.2])
  rw [deckerPlus_sub_deckerMinus]
  split_ifs <;> push_cast <;> constructor <;> linarith [this.1, this.2, pi_pos]

theorem decker_gap_near_one :
    ∀ᶠ t in 𝓝 (1 : ℝ),
      deckerPlus t - deckerMinus t ∈ Ioo (2 * π * (1 : ℤ)) (2 * π * ((1 : ℤ) + 1)) := by
  filter_upwards [Ioo_mem_nhds cubicRoot_four_mem.2 one_lt_cubicRoot_two] with t ht
  have := chordGap_mem_two (t := t)
    (by rw [abs_of_pos (cubicRoot_four_mem.1.trans ht.1)]; exact ht)
  rw [deckerPlus_sub_deckerMinus]
  split_ifs <;> push_cast <;> constructor <;> linarith [this.1, this.2, pi_pos]

theorem shiftOfTurns_of_sub {n m : ℤ} (left : Bool) (h : n - m = -2 ∨ n - m = -1) :
    shiftOfTurns left n m = if Even (if left then n else m) then 1 else -1 := by
  rw [shiftOfTurns, if_neg (by rcases h with h | h <;> rw [h] <;> decide)]

theorem eventually_colourShift_neg_one {φ : ℝ}
    (h : ∀ k : ℤ, φ - deckerPlus (-1) ≠ 2 * π * k) :
    ∀ᶠ q in 𝓝 ((φ, -1) : ℝ × ℝ), colourShift q = colourShift (φ, -1) := by
  have e : ∀ᶠ q in 𝓝 ((φ, -1) : ℝ × ℝ),
      colourShift q = if Even (turnsPlus (φ, -1)) then 1 else -1 := by
    filter_upwards [eventually_turnsPlus_eq (q := (φ, -1)) (by norm_num) h,
      (continuous_snd.tendsto ((φ, -1) : ℝ × ℝ)).eventually
        (decker_gap_near_neg_one.and (Ioo_mem_nhds (show (-2 : ℝ) < -1 by norm_num)
          (show (-1 : ℝ) < 0 by norm_num)))] with q hn ⟨hg, hq⟩
    rw [colourShift, if_pos (show q.2 ∈ Ioo (-2 : ℝ) 2 from ⟨hq.1, by linarith [hq.2]⟩),
      show decide (q.2 < 0) = true by simpa using hq.2,
      shiftOfTurns_of_sub _ (by simpa using turns_sub q.1 q.2 hg), if_pos rfl, hn]
  filter_upwards [e] with q hq
  rw [hq, e.self_of_nhds]

theorem eventually_colourShift_one {φ : ℝ} (h : ∀ k : ℤ, φ - deckerMinus 1 ≠ 2 * π * k) :
    ∀ᶠ q in 𝓝 ((φ, 1) : ℝ × ℝ), colourShift q = colourShift (φ, 1) := by
  have e : ∀ᶠ q in 𝓝 ((φ, 1) : ℝ × ℝ),
      colourShift q = if Even (turnsMinus (φ, 1)) then 1 else -1 := by
    filter_upwards [eventually_turnsMinus_eq (q := (φ, 1)) (by norm_num) h,
      (continuous_snd.tendsto ((φ, 1) : ℝ × ℝ)).eventually
        (decker_gap_near_one.and (Ioo_mem_nhds (show (0 : ℝ) < 1 by norm_num)
          (show (1 : ℝ) < 2 by norm_num)))] with q hn ⟨hg, hq⟩
    rw [colourShift, if_pos (show q.2 ∈ Ioo (-2 : ℝ) 2 from ⟨by linarith [hq.1], hq.2⟩),
      show decide (q.2 < 0) = false by simpa using hq.1.le,
      shiftOfTurns_of_sub _ (by simpa using turns_sub q.1 q.2 hg)]
    simp only [Bool.false_eq_true, if_false, hn]
  filter_upwards [e] with q hq
  rw [hq, e.self_of_nhds]

theorem eventually_colourShift_two {φ t : ℝ} (ht : t = 2 ∨ t = -2)
    (h : ∀ k : ℤ, φ - deckerPlus t ≠ 2 * π * k) :
    ∀ᶠ q in 𝓝 ((φ, t) : ℝ × ℝ), colourShift q = colourShift (φ, t) := by
  have h0 : colourShift (φ, t) = 0 := by
    rw [colourShift, if_neg]
    rcases ht with rfl | rfl <;> simp
  have he : deckerMinus t = deckerPlus t := by
    have : √(12 - 3 * t ^ 2) = 0 := by rcases ht with rfl | rfl <;> norm_num
    rcases ht with rfl | rfl <;>
      simp [deckerPlus, deckerMinus, thirdLeft, thirdRight, this] <;> norm_num
  have h1 : t ≠ 1 ∧ t ≠ -1 := by rcases ht with rfl | rfl <;> norm_num
  filter_upwards [eventually_turnsPlus_eq (q := (φ, t)) h1.1 h,
    eventually_turnsMinus_eq (q := (φ, t)) h1.2 (by simpa [he] using h)] with q hn hm
  have : turnsMinus (φ, t) = turnsPlus (φ, t) := by simp [turnsMinus, turnsPlus, he]
  rw [h0, colourShift]
  split_ifs
  · simp [shiftOfTurns, hn, hm, this]
  · rfl

theorem eventually_colourShift_zero {φ : ℝ} (hp : ∀ k : ℤ, φ - deckerPlus 0 ≠ 2 * π * k)
    (hm : ∀ k : ℤ, φ - deckerMinus 0 ≠ 2 * π * k) :
    ∀ᶠ q in 𝓝 ((φ, 0) : ℝ × ℝ), colourShift q = colourShift (φ, 0) := by
  have hd : turnsPlus (φ, 0) - turnsMinus (φ, 0) = -3 ∨
      turnsPlus (φ, 0) - turnsMinus (φ, 0) = -2 := by
    have hg : deckerPlus 0 - deckerMinus 0 = 13 * π / 3 := by
      rw [deckerPlus_sub_deckerMinus, chordGap_zero, if_pos (by norm_num)]; ring
    have := turns_sub φ 0 (k := 2) (by rw [hg]; push_cast; constructor <;> linarith [pi_pos])
    simpa using this
  have key : ∀ b, shiftOfTurns b (turnsPlus (φ, 0)) (turnsMinus (φ, 0)) =
      shiftOfTurns false (turnsPlus (φ, 0)) (turnsMinus (φ, 0)) := by
    intro b
    rcases hd with h | h
    · simp [shiftOfTurns, h]
    · cases b
      · rfl
      · rw [shiftOfTurns_of_sub _ (Or.inl h), shiftOfTurns_of_sub _ (Or.inl h),
          show turnsMinus (φ, 0) = turnsPlus (φ, 0) + 2 by omega]
        simp
  filter_upwards [eventually_turnsPlus_eq (q := (φ, 0)) (by norm_num) hp,
    eventually_turnsMinus_eq (q := (φ, 0)) (by norm_num) hm,
    (continuous_snd.tendsto ((φ, 0) : ℝ × ℝ)).eventually
      (Ioo_mem_nhds (show (-2 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 2 by norm_num))]
    with q hn hn' hq
  rw [colourShift, if_pos (show q.2 ∈ Ioo (-2 : ℝ) 2 from hq), colourShift, if_pos (by norm_num),
    hn, hn', key, key (decide _)]

/-- The colouring is locally constant off the closed lower decker set. -/
theorem eventually_colourShift_eq {q : ℝ × ℝ} (h : q ∉ lowerSet) :
    ∀ᶠ q' in 𝓝 q, colourShift q' = colourShift q := by
  obtain ⟨φ, t⟩ := q
  by_cases ht : t ∈ Icc (-2 : ℝ) 2
  swap
  · filter_upwards [(continuous_snd.tendsto ((φ, t) : ℝ × ℝ)).eventually
      (isClosed_Icc.isOpen_compl.mem_nhds ht)] with q hq
    rw [colourShift, if_neg fun h => hq (Ioo_subset_Icc_self h), colourShift,
      if_neg fun h => ht (Ioo_subset_Icc_self h)]
  have hnp : t ≠ 1 → ∀ k : ℤ, φ - deckerPlus t ≠ 2 * π * k := fun h1 k e =>
    h ⟨ht, Or.inl ((mem_plus_iff ht h1).2 ⟨k, e⟩)⟩
  have hnm : t ≠ -1 → ∀ k : ℤ, φ - deckerMinus t ≠ 2 * π * k := fun h1 k e =>
    h ⟨ht, Or.inr ((mem_minus_iff ht h1).2 ⟨k, e⟩)⟩
  by_cases h1 : t = 1
  · subst h1; exact eventually_colourShift_one (hnm (by norm_num))
  by_cases h2 : t = -1
  · subst h2; exact eventually_colourShift_neg_one (hnp (by norm_num))
  by_cases h3 : t = 2 ∨ t = -2
  · exact eventually_colourShift_two h3 (hnp h1)
  by_cases h0 : t = 0
  · subst h0; exact eventually_colourShift_zero (hnp h1) (hnm h2)
  push Not at h3
  have ht' : t ∈ Ioo (-2 : ℝ) 2 := ⟨lt_of_le_of_ne ht.1 (Ne.symm h3.2), lt_of_le_of_ne ht.2 h3.1⟩
  have hsgn : ∀ᶠ s in 𝓝 t, (s < 0 ↔ t < 0) := by
    rcases lt_or_gt_of_ne h0 with h | h
    · exact (eventually_lt_nhds h).mono fun s hs => iff_of_true hs h
    · exact (eventually_gt_nhds h).mono fun s hs => iff_of_false (not_lt.2 (le_of_lt hs)) h.not_gt
  filter_upwards [eventually_turnsPlus_eq (q := (φ, t)) h1 (hnp h1),
    eventually_turnsMinus_eq (q := (φ, t)) h2 (hnm h2),
    (continuous_snd.tendsto ((φ, t) : ℝ × ℝ)).eventually
      ((show ∀ᶠ s in 𝓝 t, s ∈ Ioo (-2 : ℝ) 2 from Ioo_mem_nhds ht'.1 ht'.2).and hsgn)]
    with q hn hm ⟨hq, hs⟩
  rw [colourShift, if_pos hq, colourShift, if_pos ht', hn, hm, decide_eq_decide.2 hs]

end SurfaceKnot.TwistSpun

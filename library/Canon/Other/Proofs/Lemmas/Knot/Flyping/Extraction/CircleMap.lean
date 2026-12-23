import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.GermAngles
import Mathlib.NumberTheory.Real.Irrational

/-!
# Changes of parameter through given rational points

An increasing map of the line that commutes with whole shifts is made linear between given
points, with one irrational bend between two neighbouring ones. Its slopes lie between positive
bounds, and it sends no rational time to a rational time except the given ones, so that the nodes
of every rational mesh keep away from rational times of a schedule.

## Main results

* `Canon.Flyping.exists_circleMap`, `Canon.Flyping.exists_circleMap_through`
-/

noncomputable section

open Set Real Finset

namespace Canon.Flyping

theorem monotone_ramp {a b : ℝ} (h : a < b) : Monotone (ramp a b) := fun x y hxy =>
  max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) (by linarith)))

/-- Linear between the values `q i` at the times `p i`, on `[p 0, p n]`. -/
def interpolate (n : ℕ) (p q : ℕ → ℝ) (x : ℝ) : ℝ :=
  q 0 + ∑ i ∈ range n, (q (i + 1) - q i) * ramp (p i) (p (i + 1)) x

section interpolate

variable {n : ℕ} {p q : ℕ → ℝ}

theorem continuous_interpolate : Continuous (interpolate n p q) :=
  continuous_const.add (continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_ramp _ _))

theorem interpolate_of_mem (hp : ∀ i < n, p i < p (i + 1)) {i : ℕ} (hi : i < n) {x : ℝ}
    (hx : x ∈ Icc (p i) (p (i + 1))) :
    interpolate n p q x = q i + (q (i + 1) - q i) * ((x - p i) / (p (i + 1) - p i)) := by
  have hle : ∀ a b, a ≤ b → b ≤ n → p a ≤ p b := fun a b hab hb => by
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ b _ ih => exact (ih (by omega)).trans (hp b (by omega)).le
  rw [interpolate, ← sum_subset (range_subset_range.2 (show i + 1 ≤ n from hi)) fun k hk hk' => ?_,
    sum_range_succ, ramp_of_mem (hp i hi) hx,
    sum_congr rfl (fun k hk => show (q (k + 1) - q k) * ramp (p k) (p (k + 1)) x =
      q (k + 1) - q k by
      have hk' : k < i := Finset.mem_range.1 hk
      rw [ramp_of_ge (hp k (by omega)) ((hle _ _ hk' hi.le).trans hx.1), mul_one]),
    sum_range_sub]
  · ring
  · simp only [Finset.mem_range] at hk hk'
    rw [ramp_of_le (hp k hk) (hx.2.trans (hle _ _ (by omega) hk.le)), mul_zero]

theorem exists_piece (hn : 0 < n) {x : ℝ} (hx : x ∈ Icc (p 0) (p n)) :
    ∃ i < n, x ∈ Icc (p i) (p (i + 1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases le_or_gt x (p n) with h | h
    · rcases n.eq_zero_or_pos with rfl | h0
      · exact ⟨0, Nat.one_pos, hx⟩
      · obtain ⟨i, hi, hxi⟩ := ih h0 ⟨hx.1, h⟩
        exact ⟨i, by omega, hxi⟩
    · exact ⟨n, by omega, h.le, hx.2⟩

theorem strictMonoOn_interpolate (hn : 0 < n) (hp : ∀ i < n, p i < p (i + 1))
    (hq : ∀ i < n, q i < q (i + 1)) : StrictMonoOn (interpolate n p q) (Icc (p 0) (p n)) := by
  intro x hx y _ hxy
  have hterm : ∀ i ∈ range n, (q (i + 1) - q i) * ramp (p i) (p (i + 1)) x ≤
      (q (i + 1) - q i) * ramp (p i) (p (i + 1)) y := fun i hi =>
    mul_le_mul_of_nonneg_left (monotone_ramp (hp i (Finset.mem_range.1 hi)) hxy.le)
      (sub_pos.2 (hq i (Finset.mem_range.1 hi))).le
  obtain ⟨i, hi, h1, h2⟩ := exists_piece hn hx
  rcases h2.eq_or_lt with e | h2'
  · rcases Nat.lt_or_ge (i + 1) n with h3 | h3
    · refine (add_lt_add_iff_left (q 0)).2 (sum_lt_sum hterm
        ⟨i + 1, Finset.mem_range.2 h3, mul_lt_mul_of_pos_left ?_ (sub_pos.2 (hq _ h3))⟩)
      rw [ramp_of_le (hp _ h3) e.le, ramp]
      exact lt_max_of_lt_right (lt_min one_pos (div_pos (by linarith) (sub_pos.2 (hp _ h3))))
    · obtain rfl : n = i + 1 := by omega
      have hy : y ∈ Icc (p 0) (p (i + 1)) := by assumption
      linarith [hy.2]
  · refine (add_lt_add_iff_left (q 0)).2 (sum_lt_sum hterm
      ⟨i, Finset.mem_range.2 hi, mul_lt_mul_of_pos_left ?_ (sub_pos.2 (hq _ hi))⟩)
    rw [ramp_of_mem (hp i hi) ⟨h1, h2⟩]
    rcases le_or_gt y (p (i + 1)) with h3 | h3
    · rw [ramp_of_mem (hp i hi) ⟨h1.trans hxy.le, h3⟩]
      exact div_lt_div_of_pos_right (by linarith) (sub_pos.2 (hp i hi))
    · rw [ramp_of_ge (hp i hi) h3.le, div_lt_one (sub_pos.2 (hp i hi))]
      linarith

/-- Interpolating the identity gives it back. -/
theorem interpolate_self (hn : 0 < n) (hp : ∀ i < n, p i < p (i + 1)) {x : ℝ}
    (hx : x ∈ Icc (p 0) (p n)) : interpolate n p p x = x := by
  obtain ⟨i, hi, hxi⟩ := exists_piece hn hx
  rw [interpolate_of_mem hp hi hxi, mul_div_cancel₀ _ (sub_pos.2 (hp i hi)).ne']
  ring

/-- The slopes of an increasing interpolation lie between positive bounds. -/
theorem exists_slope_interpolate (hn : 0 < n) (hp : ∀ i < n, p i < p (i + 1))
    (hq : ∀ i < n, q i < q (i + 1)) :
    ∃ ε > 0, ∃ C, ∀ x ∈ Icc (p 0) (p n), ∀ y ∈ Icc (p 0) (p n), x ≤ y →
      ε * (y - x) ≤ interpolate n p q y - interpolate n p q x ∧
        interpolate n p q y - interpolate n p q x ≤ C * (y - x) := by
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image (range n)
    (fun i => (q (i + 1) - q i) / (p (i + 1) - p i)) (Finset.nonempty_range_iff.2 hn.ne')
  obtain ⟨i₁, -, hmax⟩ := Finset.exists_max_image (range n)
    (fun i => (q (i + 1) - q i) / (p (i + 1) - p i)) (Finset.nonempty_range_iff.2 hn.ne')
  set ε := (q (i₀ + 1) - q i₀) / (p (i₀ + 1) - p i₀)
  set C := (q (i₁ + 1) - q i₁) / (p (i₁ + 1) - p i₁)
  refine ⟨ε, div_pos (sub_pos.2 (hq i₀ (Finset.mem_range.1 hi₀)))
    (sub_pos.2 (hp i₀ (Finset.mem_range.1 hi₀))), C, fun x hx y hy hxy => ?_⟩
  have hid : y - x =
      ∑ i ∈ range n, (p (i + 1) - p i) * (ramp (p i) (p (i + 1)) y - ramp (p i) (p (i + 1)) x) := by
    conv_lhs => rw [← interpolate_self hn hp hy, ← interpolate_self hn hp hx]
    simp only [interpolate, mul_sub, sum_sub_distrib]
    ring
  have hdiff : interpolate n p q y - interpolate n p q x =
      ∑ i ∈ range n, (q (i + 1) - q i) * (ramp (p i) (p (i + 1)) y - ramp (p i) (p (i + 1)) x) := by
    simp only [interpolate, mul_sub, sum_sub_distrib]
    ring
  rw [hdiff, hid, mul_sum, mul_sum]
  constructor <;> refine sum_le_sum fun i hi => ?_ <;> rw [← mul_assoc] <;>
    refine mul_le_mul_of_nonneg_right ?_
      (sub_nonneg.2 (monotone_ramp (hp i (Finset.mem_range.1 hi)) hxy))
  · exact (le_div_iff₀ (sub_pos.2 (hp i (Finset.mem_range.1 hi)))).1 (hmin i hi)
  · exact (div_le_iff₀ (sub_pos.2 (hp i (Finset.mem_range.1 hi)))).1 (hmax i hi)

end interpolate

/-- Monotone functions on a period glue to monotone functions of the line. -/
theorem monotone_shiftExtend {f : ℝ → ℝ} {c : ℝ} (hf : MonotoneOn f (Icc 0 1))
    (h : f 1 = f 0 + c) : Monotone (shiftExtend c f) := by
  have h01 : f 0 ≤ f 1 := hf (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  intro x y hxy
  have hfx : Int.fract x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hfy : Int.fract y ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩
  simp only [shiftExtend]
  rcases (Int.floor_mono hxy).eq_or_lt with e | e
  · rw [e]
    have : Int.fract x ≤ Int.fract y := by simp only [Int.fract, e]; linarith
    linarith [hf hfx hfy this]
  · have h1 := hf hfx (right_mem_Icc.2 zero_le_one) (Int.fract_lt_one x).le
    have h2 := hf (left_mem_Icc.2 zero_le_one) hfy (Int.fract_nonneg y)
    have h3 : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast e
    nlinarith

/-- Slope bounds on a period hold on the line. -/
theorem exists_slope_shiftExtend {f : ℝ → ℝ} {c ε C : ℝ} (h : f 1 = f 0 + c)
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ≤ y →
      ε * (y - x) ≤ f y - f x ∧ f y - f x ≤ C * (y - x)) {x y : ℝ} (hxy : x ≤ y) :
    ε * (y - x) ≤ shiftExtend c f y - shiftExtend c f x ∧
      shiftExtend c f y - shiftExtend c f x ≤ C * (y - x) := by
  have e : ∀ t, shiftExtend c f t - ε * t = shiftExtend (c - ε) (fun u => f u - ε * u) t ∧
      C * t - shiftExtend c f t = shiftExtend (C - c) (fun u => C * u - f u) t := fun t => by
    simp only [shiftExtend]
    constructor
    · linear_combination ε * Int.fract_add_floor t
    · linear_combination (-C) * Int.fract_add_floor t
  have h1 := monotone_shiftExtend (f := fun u => f u - ε * u) (c := c - ε)
    (fun a ha b hb hab => by linarith [(hf a ha b hb hab).1]) (by linarith) hxy
  have h2 := monotone_shiftExtend (f := fun u => C * u - f u) (c := C - c)
    (fun a ha b hb hab => by linarith [(hf a ha b hb hab).2]) (by linarith) hxy
  rw [← (e x).1, ← (e y).1] at h1
  rw [← (e x).2, ← (e y).2] at h2
  constructor <;> linarith

/-- Increasing maps on a period glue to increasing maps of the line. -/
theorem strictMono_shiftExtend {f : ℝ → ℝ} {c : ℝ} (hf : StrictMonoOn f (Icc 0 1))
    (h : f 1 = f 0 + c) : StrictMono (shiftExtend c f) := by
  have h01 : f 0 < f 1 := hf (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos
  intro x y hxy
  have hfx : Int.fract x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hfy : Int.fract y ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩
  simp only [shiftExtend]
  rcases (Int.floor_mono hxy.le).eq_or_lt with e | e
  · rw [e]
    have : Int.fract x < Int.fract y := by simp only [Int.fract, e]; linarith
    linarith [hf hfx hfy this]
  · have h1 := hf hfx (right_mem_Icc.2 zero_le_one) (Int.fract_lt_one x)
    have h2 := hf.monotoneOn (left_mem_Icc.2 zero_le_one) hfy (Int.fract_nonneg y)
    have h3 : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast e
    nlinarith

/-- **A change of parameter through rational points.** It is increasing, commutes with whole
shifts, passes the given points and sends other rational times only to irrational ones. -/
theorem exists_circleMap {K : ℕ} (hK : 0 < K) (X Y : ℕ → ℚ) (hX0 : X 0 = 0) (hX1 : X K = 1)
    (hY1 : Y K = Y 0 + 1) (hX : ∀ i < K, X i < X (i + 1)) (hY : ∀ i < K, Y i < Y (i + 1)) :
    ∃ χ : ℝ → ℝ, Continuous χ ∧ StrictMono χ ∧ (∀ x, χ (x + 1) = χ x + 1) ∧
      (∃ ε > 0, ∃ C, ∀ x y, x ≤ y → ε * (y - x) ≤ χ y - χ x ∧ χ y - χ x ≤ C * (y - x)) ∧
      (∀ i ≤ K, χ (X i) = Y i) ∧
      ∀ a b : ℚ, χ a = b → ∃ i < K, ∃ n : ℤ, a = X i + n := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = √2 / 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc1 : c < 1 := by
    rw [hc, div_lt_one (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num
  have hcirr : Irrational c := by
    rw [show c = √2 * ((1 / 2 : ℚ) : ℝ) by rw [hc]; push_cast; ring, irrational_mul_ratCast_iff]
    exact ⟨by norm_num, irrational_sqrt_two⟩
  -- the points with a bend in each gap
  let p : ℕ → ℝ := fun j => if j % 2 = 0 then X (j / 2) else
    (1 - c) * X (j / 2) + c * X (j / 2 + 1)
  let q : ℕ → ℝ := fun j => if j % 2 = 0 then Y (j / 2) else
    ((Y (j / 2) : ℝ) + Y (j / 2 + 1)) / 2
  have hpe : ∀ i, p (2 * i) = X i := fun i => by simp [p]
  have hqe : ∀ i, q (2 * i) = Y i := fun i => by simp [q]
  have hpo : ∀ i, p (2 * i + 1) = (1 - c) * X i + c * X (i + 1) := fun i => by
    simp [p, show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1) / 2 = i by omega]
  have hqo : ∀ i, q (2 * i + 1) = ((Y i : ℝ) + Y (i + 1)) / 2 := fun i => by
    simp [q, show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1) / 2 = i by omega]
  have hXr : ∀ i < K, (X i : ℝ) < X (i + 1) := fun i hi => by exact_mod_cast hX i hi
  have hYr : ∀ i < K, (Y i : ℝ) < Y (i + 1) := fun i hi => by exact_mod_cast hY i hi
  have hgap : ∀ j < 2 * K, p j < p (j + 1) ∧ q j < q (j + 1) := fun j hj => by
    obtain ⟨i, rfl | rfl⟩ : ∃ i, j = 2 * i ∨ j = 2 * i + 1 := ⟨j / 2, by omega⟩
    · rw [hpe, hpo, hqe, hqo]
      have := hXr i (by omega); have := hYr i (by omega)
      constructor <;> nlinarith
    · rw [show 2 * i + 1 + 1 = 2 * (i + 1) by ring, hpe, hpo, hqe, hqo]
      have := hXr i (by omega); have := hYr i (by omega)
      constructor <;> nlinarith
  have hp := fun j hj => (hgap j hj).1
  have hq := fun j hj => (hgap j hj).2
  set f := interpolate (2 * K) p q
  have hval : ∀ i ≤ K, f (X i) = Y i := fun i hi => by
    rcases hi.eq_or_lt with rfl | hi'
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hK
      simp only [f]
      rw [← hpe, interpolate_of_mem hp (i := 2 * j + 1) (by omega)
        ⟨by rw [show 2 * (1 + j) = 2 * j + 1 + 1 by ring]; exact (hp _ (by omega)).le,
          by rw [show 2 * (1 + j) = 2 * j + 1 + 1 by ring]⟩,
        show 2 * j + 1 + 1 = 2 * (1 + j) by ring, hqe,
        div_self (sub_pos.2 (by
          have := hp (2 * j + 1) (by omega)
          rwa [show 2 * j + 1 + 1 = 2 * (1 + j) by ring] at this)).ne']
      ring
    · simp only [f]
      rw [← hpe, interpolate_of_mem hp (i := 2 * i) (by omega)
        ⟨le_rfl, (hp _ (by omega)).le⟩, hqe]
      simp
  have h0 : f 0 = Y 0 := by simpa [hX0] using hval 0 K.zero_le
  have h1 : f 1 = f 0 + 1 := by
    rw [h0]; simpa [hX1, hY1] using hval K le_rfl
  have hp0 : p 0 = 0 := by simpa [hX0] using hpe 0
  have hpK : p (2 * K) = 1 := by simpa [hX1] using hpe K
  have hmono : StrictMonoOn f (Icc 0 1) := by
    have := strictMonoOn_interpolate (q := q) (show 0 < 2 * K by omega) hp hq
    rwa [hp0, hpK] at this
  obtain ⟨ε, hε, C, hslope⟩ := exists_slope_interpolate (show 0 < 2 * K by omega) hp hq
  rw [hp0, hpK] at hslope
  refine ⟨shiftExtend 1 f, continuous_shiftExtend continuous_interpolate h1,
    strictMono_shiftExtend hmono h1, shiftExtend_add_one,
    ⟨ε, hε, C, fun x y => exists_slope_shiftExtend h1 hslope⟩, fun i hi => ?_, fun a b hab => ?_⟩
  · have hX01 : (X i : ℝ) ∈ Icc (0 : ℝ) 1 := by
      have key : ∀ a b, a ≤ b → b ≤ K → (X a : ℝ) ≤ X b := fun a b hab hb => by
        induction b, hab using Nat.le_induction with
        | base => rfl
        | succ b _ ih => exact (ih (by omega)).trans (hXr b (by omega)).le
      have ha := key 0 i i.zero_le hi
      have hb := key i K hi le_rfl
      rw [hX0, Rat.cast_zero] at ha
      rw [hX1, Rat.cast_one] at hb
      exact ⟨ha, hb⟩
    rw [shiftExtend_of_mem h1 hX01, hval i hi]
  · set a' : ℚ := a - ⌊(a : ℝ)⌋ with ha'
    have hfr : (a' : ℝ) = Int.fract (a : ℝ) := by rw [ha']; push_cast; rfl
    have hfa : f a' = ((b - ⌊(a : ℝ)⌋ : ℚ) : ℝ) := by
      simp only [shiftExtend, one_mul] at hab
      rw [hfr]; push_cast; linarith
    have hmem : (a' : ℝ) ∈ Icc (p 0) (p (2 * K)) := by
      rw [hp0, hpK, hfr]; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    obtain ⟨j, hj, hxj⟩ := exists_piece (show 0 < 2 * K by omega) hmem
    simp only [f] at hfa
    rw [interpolate_of_mem hp hj hxj] at hfa
    obtain ⟨i, rfl | rfl⟩ : ∃ i, j = 2 * i ∨ j = 2 * i + 1 := ⟨j / 2, by omega⟩
    · refine ⟨i, by omega, ⌊(a : ℝ)⌋, ?_⟩
      have hi := hXr i (by omega)
      have hY' := hYr i (by omega)
      rw [hpe, hpo, hqe, hqo] at hfa
      by_contra hne
      have hne' : a' ≠ X i := fun e => hne (by rw [← e, ha']; ring)
      -- the bend would be rational
      have hb : ((b - ⌊(a : ℝ)⌋ - Y i : ℚ) : ℝ) ≠ 0 := by
        intro h0
        have hz : ((a' : ℝ) - X i) = 0 := by
          push_cast at h0 hfa
          have hd : (0 : ℝ) < (1 - c) * X i + c * X (i + 1) - X i := by nlinarith
          have := hfa
          rw [mul_div_assoc', eq_comm, ← sub_eq_iff_eq_add'] at this
          rw [h0, eq_comm, div_eq_zero_iff] at this
          exact (mul_eq_zero.1 (this.resolve_right hd.ne')).resolve_left (by linarith)
        exact hne' (by exact_mod_cast sub_eq_zero.1 hz)
      refine hcirr ⟨(a' - X i) * (Y (i + 1) - Y i) /
        (2 * (b - ⌊(a : ℝ)⌋ - Y i) * (X (i + 1) - X i)), ?_⟩
      have hd : (0 : ℝ) < (1 - c) * X i + c * X (i + 1) - X i := by nlinarith
      push_cast at hfa hb ⊢
      rw [div_eq_iff (by
        exact mul_ne_zero (mul_ne_zero two_ne_zero hb) (sub_pos.2 hi).ne')]
      rw [eq_comm, ← sub_eq_iff_eq_add', mul_div_assoc', eq_div_iff hd.ne'] at hfa
      linear_combination (-2 : ℝ) * hfa
    · have hi := hXr i (by omega)
      have hY' := hYr i (by omega)
      rw [hpo, show 2 * i + 1 + 1 = 2 * (i + 1) by ring, hpe, hqo, hqe] at hfa
      by_cases he : a' = X (i + 1)
      · rcases Nat.lt_or_ge (i + 1) K with h2 | h2
        · exact ⟨i + 1, h2, ⌊(a : ℝ)⌋, by rw [← he, ha']; ring⟩
        · refine ⟨0, hK, ⌊(a : ℝ)⌋ + 1, ?_⟩
          rw [show i + 1 = K by omega, hX1] at he
          rw [hX0]
          push_cast
          linarith [ha' ▸ he]
      exfalso
      set R : ℝ := ((Y (i + 1) - (b - ⌊(a : ℝ)⌋) : ℚ) : ℝ) with hR
      have hd : (0 : ℝ) < X (i + 1) - ((1 - c) * X i + c * X (i + 1)) := by nlinarith
      have e : 2 * R * ((1 - c) * (X (i + 1) - X i)) =
          (Y (i + 1) - Y i) * (X (i + 1) - a') := by
        rw [hR]
        push_cast at hfa ⊢
        rw [eq_comm, ← sub_eq_iff_eq_add', mul_div_assoc', eq_div_iff hd.ne'] at hfa
        linear_combination (-2 : ℝ) * hfa
      have hR0 : R ≠ 0 := fun h0 => by
        rw [h0, mul_zero, zero_mul, eq_comm, mul_eq_zero] at e
        exact he (by exact_mod_cast (sub_eq_zero.1 (e.resolve_left (by linarith))).symm)
      refine hcirr ⟨1 - (Y (i + 1) - Y i) * (X (i + 1) - a') /
        (2 * (Y (i + 1) - (b - ⌊(a : ℝ)⌋)) * (X (i + 1) - X i)), ?_⟩
      have hne : (2 : ℝ) * R * (X (i + 1) - X i) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero hR0) (sub_pos.2 hi).ne'
      rw [hR] at hne e
      push_cast at hne e ⊢
      rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', eq_div_iff hne]
      linear_combination e

/-- **A change of parameter through given times.** Increasing rational times `z'` go to `z`, every
value in `R` is taken at a rational time, and no rational time goes to a value of `A`, up to
whole shifts, unless it is in `R` or among the `z`. -/
theorem exists_circleMap_through {n : ℕ} (z' z : ℕ → ℚ) (hz' : ∀ i ≤ n, z' i ∈ Ioo (0 : ℚ) 1)
    (hmono' : ∀ i < n, z' i < z' (i + 1)) (hmono : ∀ i < n, z i < z (i + 1))
    (hspan : z n < z 0 + 1) (R A : Finset ℚ)
    (hA : ∀ y ∈ A, ∀ m : ℤ, y + m ∉ R ∧ ∀ i ≤ n, y + m ≠ z i) :
    ∃ χ : ℝ → ℝ, Continuous χ ∧ StrictMono χ ∧ (∀ x, χ (x + 1) = χ x + 1) ∧
      (∃ ε > 0, ∃ C, ∀ x y, x ≤ y → ε * (y - x) ≤ χ y - χ x ∧ χ y - χ x ≤ C * (y - x)) ∧
      (∀ i ≤ n, χ (z' i) = z i) ∧ (∀ r ∈ R, ∃ a : ℚ, χ a = r) ∧
      ∀ a : ℚ, ∀ y ∈ A, ∀ m : ℤ, χ a ≠ y + m := by
  classical
  -- the value at zero
  have hfin : {y : ℚ | z n - 1 < y ∧ y < z 0 ∧ ∃ x ∈ A, ∃ m : ℤ, y = x + m}.Finite := by
    refine ((A.finite_toSet).biUnion fun x _ =>
      (Set.finite_Icc ⌊z n - 1 - x⌋ ⌈z 0 - x⌉).image fun m : ℤ => x + m).subset ?_
    rintro y ⟨h1, h2, x, hx, m, rfl⟩
    refine Set.mem_biUnion hx ⟨m, ⟨?_, ?_⟩, rfl⟩
    · exact Int.le_of_lt_add_one (by exact_mod_cast
        (Int.floor_le (z n - 1 - x)).trans_lt (show z n - 1 - x < ((m + 1 : ℤ) : ℚ) by
          push_cast; linarith))
    · exact Int.le_of_lt_add_one (by exact_mod_cast
        (show (m : ℚ) < z 0 - x by linarith).trans_le ((Int.le_ceil (z 0 - x)).trans
          (by push_cast; linarith : ((⌈z 0 - x⌉ : ℤ) : ℚ) ≤ ((⌈z 0 - x⌉ + 1 : ℤ) : ℚ))))
  obtain ⟨Y₀, hY₀, hY₀A⟩ := ((Set.Ioo_infinite (show z n - 1 < z 0 by linarith)).sdiff
    hfin).nonempty
  have hle : ∀ (f : ℕ → ℚ), (∀ i < n, f i < f (i + 1)) → ∀ a b, a ≤ b → b ≤ n → f a ≤ f b :=
    fun f hf a b hab hb => by
      induction b, hab using Nat.le_induction with
      | base => rfl
      | succ b _ ih => exact (ih (by omega)).trans (hf b (by omega)).le
  -- the times of the wanted values
  let shiftIn : ℚ → ℚ := fun r => r - ⌊r - Y₀⌋
  have hshift : ∀ r, Y₀ ≤ shiftIn r ∧ shiftIn r < Y₀ + 1 := fun r => by
    have h1 := Int.floor_le (r - Y₀)
    have h2 := Int.lt_floor_add_one (r - Y₀)
    constructor <;> simp only [shiftIn] <;> linarith
  set S : Finset ℚ := insert Y₀ (R.image shiftIn ∪ (Finset.range (n + 1)).image z)
  have hS : ∀ y ∈ S, Y₀ ≤ y ∧ y < Y₀ + 1 := fun y hy => by
    simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hy
    rcases hy with rfl | ⟨r, -, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨le_rfl, by linarith⟩
    · exact hshift r
    · exact ⟨by linarith [hY₀.2, hle z hmono 0 i i.zero_le (by omega)],
        by linarith [hY₀.1, hle z hmono i n (by omega) le_rfl]⟩
  let Y : ℕ → ℚ := fun i => if h : i < S.card then S.orderEmbOfFin rfl ⟨i, h⟩ else Y₀ + 1
  have hYmem : ∀ i, i < S.card → Y i ∈ S := fun i hi => by
    simp only [Y, dif_pos hi]; exact S.orderEmbOfFin_mem rfl _
  have hcard : 0 < S.card := Finset.card_pos.2 ⟨Y₀, Finset.mem_insert_self _ _⟩
  have hYlt : ∀ i < S.card, Y i < Y (i + 1) := fun i hi => by
    rcases Nat.lt_or_ge (i + 1) S.card with h | h
    · simp only [Y, dif_pos hi, dif_pos h]
      exact (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self i))
    · have := (hS _ (hYmem i hi)).2
      rwa [show Y (i + 1) = Y₀ + 1 by simp [Y, not_lt.2 h]]
  have hYsur : ∀ y ∈ S, ∃ i < S.card, Y i = y := fun y hy => by
    have : y ∈ Set.range (S.orderEmbOfFin rfl) := by rwa [S.range_orderEmbOfFin rfl]
    obtain ⟨⟨i, hi⟩, rfl⟩ := this
    exact ⟨i, hi, by simp [Y, hi]⟩
  have hY0 : Y 0 = Y₀ := by
    obtain ⟨i, hi, e⟩ := hYsur Y₀ (Finset.mem_insert_self _ _)
    rcases i.eq_zero_or_pos with rfl | h
    · exact e
    · have h1 := (hS _ (hYmem 0 hcard)).1
      have h2 : ∀ j, 0 < j → j < S.card → Y 0 < Y j := fun j hj hjc => by
        induction j, hj using Nat.le_induction with
        | base => exact hYlt 0 hcard
        | succ j _ ih => exact (ih (by omega)).trans (hYlt j (by omega))
      linarith [h2 i h hi]
  -- the times sent to them, linear between the given ones
  let p : ℕ → ℝ := fun i =>
    if i = 0 then (Y₀ : ℝ) else if i ≤ n + 1 then (z (i - 1) : ℝ) else Y₀ + 1
  let q : ℕ → ℝ := fun i => if i = 0 then 0 else if i ≤ n + 1 then (z' (i - 1) : ℝ) else 1
  have hpq : ∀ i < n + 2, p i < p (i + 1) ∧ q i < q (i + 1) := fun i hi => by
    rcases i.eq_zero_or_pos with rfl | h0
    · simp only [p, q, zero_add, if_true, one_ne_zero, if_false, show 1 ≤ n + 1 by omega,
        Nat.sub_self]
      exact ⟨by exact_mod_cast hY₀.2, by exact_mod_cast (hz' 0 n.zero_le).1⟩
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rcases Nat.lt_or_ge j n with hj | hj
      · simp only [p, q, Nat.succ_ne_zero, if_false, show j + 1 ≤ n + 1 by omega,
          show j + 1 + 1 ≤ n + 1 by omega, if_true, Nat.add_sub_cancel]
        exact ⟨by exact_mod_cast hmono j hj, by exact_mod_cast hmono' j hj⟩
      · obtain rfl : j = n := by omega
        simp only [p, q, Nat.succ_ne_zero, if_false, le_refl, if_true, Nat.add_sub_cancel,
          show ¬ j + 1 + 1 ≤ j + 1 by omega]
        refine ⟨?_, by exact_mod_cast (hz' j le_rfl).2⟩
        have := hY₀.1
        have h' : z j < Y₀ + 1 := by linarith
        exact_mod_cast h'
  have hp := fun i hi => (hpq i hi).1
  have hq := fun i hi => (hpq i hi).2
  set φ := interpolate (n + 2) p q
  have hrat : ∀ y : ℚ, ∃ x : ℚ, (x : ℝ) = φ y := fun y => by
    have hterm : ∀ i, ∃ x : ℚ, (x : ℝ) = p i := fun i =>
      ⟨if i = 0 then Y₀ else if i ≤ n + 1 then z (i - 1) else Y₀ + 1, by
        simp only [p]; split_ifs <;> push_cast <;> rfl⟩
    have hterm' : ∀ i, ∃ x : ℚ, (x : ℝ) = q i := fun i =>
      ⟨if i = 0 then 0 else if i ≤ n + 1 then z' (i - 1) else 1, by
        simp only [q]; split_ifs <;> push_cast <;> rfl⟩
    choose a ha using hterm
    choose b hb using hterm'
    exact ⟨b 0 + ∑ i ∈ range (n + 2), (b (i + 1) - b i) *
      max 0 (min 1 ((y - a i) / (a (i + 1) - a i))), by simp [φ, interpolate, ramp, ha, hb]⟩
  choose x hx using hrat
  have hp0 : p 0 = (Y₀ : ℝ) := by simp [p]
  have hpn : p (n + 2) = (Y₀ : ℝ) + 1 := by simp [p]
  have hφ : ∀ i ≤ n + 2, φ (p i) = q i := fun i hi => by
    rcases hi.eq_or_lt with rfl | hi'
    · simp only [φ]
      rw [interpolate_of_mem hp (i := n + 1) (by omega) ⟨(hp _ (by omega)).le, le_rfl⟩,
        div_self (sub_pos.2 (hp _ (by omega))).ne']
      ring
    · simp only [φ]
      rw [interpolate_of_mem hp hi' ⟨le_rfl, (hp i hi').le⟩]
      simp
  have hYbox : ∀ i ≤ S.card, (Y i : ℝ) ∈ Icc (p 0) (p (n + 2)) := fun i hi => by
    rw [hp0, hpn]
    rcases hi.eq_or_lt with rfl | h
    · simp [Y]
    · obtain ⟨h1, h2⟩ := hS _ (hYmem i h)
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2.le⟩
  obtain ⟨χ, hc, hm, hone, hslope, hval, hratval⟩ := exists_circleMap hcard (fun i => x (Y i)) Y
    (by exact_mod_cast (show ((x (Y 0) : ℚ) : ℝ) = ((0 : ℚ) : ℝ) by
      rw [hx, hY0, ← hp0, hφ 0 (Nat.zero_le _)]; simp [q]))
    (by exact_mod_cast (show ((x (Y S.card) : ℚ) : ℝ) = ((1 : ℚ) : ℝ) by
      rw [hx, show ((Y S.card : ℚ) : ℝ) = p (n + 2) by simp [Y, hpn], hφ _ le_rfl]; simp [q]))
    (by simp [hY0, Y])
    (fun i hi => by
      have := strictMonoOn_interpolate (q := q) (by omega) hp hq (hYbox i hi.le) (hYbox (i + 1) hi)
        (by exact_mod_cast hYlt i hi)
      change φ _ < φ _ at this
      rw [← hx, ← hx] at this
      exact_mod_cast this)
    hYlt
  refine ⟨χ, hc, hm, hone, hslope, fun i hi => ?_, fun r hr => ?_, fun a y hy m e => ?_⟩
  · obtain ⟨j, hj, e⟩ := hYsur (z i) (by
      simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      exact .inr (.inr ⟨i, by omega, rfl⟩))
    have h1 : ((x (Y j) : ℚ) : ℝ) = z' i := by
      rw [hx, e]
      have := hφ (i + 1) (by omega)
      simpa [p, q, show i + 1 ≤ n + 1 by omega] using this
    rw [← h1, hval j hj.le, e]
  · obtain ⟨j, hj, e⟩ := hYsur (shiftIn r) (by
      simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      exact .inr (.inl ⟨r, hr, rfl⟩))
    refine ⟨x (Y j) + ⌊r - Y₀⌋, ?_⟩
    push_cast
    rw [add_intCast_of_add_one hone, mul_one, hval j hj.le, e]
    simp [shiftIn]
  · obtain ⟨i, hi, k, rfl⟩ := hratval a (y + m) (by rw [e]; push_cast; rfl)
    push_cast at e
    rw [add_intCast_of_add_one hone, mul_one, hval i hi.le] at e
    have e' : Y i = y + ((m - k : ℤ) : ℚ) := by
      have : ((Y i : ℚ) : ℝ) = ((y + ((m - k : ℤ) : ℚ) : ℚ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have := hYmem i hi
    rw [e'] at this
    simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range] at this
    rcases this with h | ⟨r, hr, h⟩ | ⟨l, hl, h⟩
    · exact hY₀A ⟨hY₀.1, hY₀.2, y, hy, m - k, h.symm⟩
    · refine (hA y hy (m - k + ⌊r - Y₀⌋)).1 ?_
      simp only [shiftIn] at h
      convert hr using 1
      push_cast at h ⊢
      linarith
    · exact (hA y hy (m - k)).2 l (by omega) h.symm

end Canon.Flyping

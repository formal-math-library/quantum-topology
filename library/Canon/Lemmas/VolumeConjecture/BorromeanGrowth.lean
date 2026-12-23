/-
The growth of the squared coloured Jones values of the Borromean rings.
-/
import Canon.Lemmas.VolumeConjecture.BorromeanSum
import Canon.Lemmas.VolumeConjecture.OddRootSine

/-!
# The squares of the coloured Jones values of the Borromean rings at `e^{4πi/r}`

Let `r = 2m + 1` and `h = 2π/r`.  A summand of Habiro's sum is a ratio of quantum factorials, so
its logarithm follows values of the Lobachevsky function; by concavity these combine to at most
`8 Λ(π/4)` times `r/(2π)`.  At the dimensions `(m, m, m)` all summands are nonnegative and the
one near `j = 3m/4` attains the bound.

## Main results

* `VolumeConjecture.borromean_phase_le`: the bound on the combination of Lobachevsky values.
* `VolumeConjecture.tendsto_log_sum_sq_borromeanSum`: the sum of the squares over the dimensions
  `1 ≤ n_i ≤ m` grows like `exp (16 Λ(π/4) r/(2π))`.
-/

open Real Filter Topology Finset

noncomputable section

namespace VolumeConjecture

open Hyperbolic

/-- A symmetric pair of values of `Λ` is at most twice the middle one, as far as a quarter turn on
either side. -/
theorem lobachevsky_add_sub_pair_le {a s : ℝ} (ha : 0 ≤ a) (ha' : a ≤ π / 2) (hs : -a ≤ s)
    (hs' : s ≤ π / 2) :
    lobachevsky (a + s) + lobachevsky (a - s) ≤ 2 * lobachevsky a := by
  rcases le_or_gt s a with h | h
  · have := lobachevsky_add_le_two_mul_midpoint (x := a + s) (y := a - s) (by linarith)
      (by linarith) (by linarith)
    rwa [show (a + s + (a - s)) / 2 = a by ring] at this
  · have h1 := lobachevsky_add_le (x := s - a) (y := 2 * a) (by linarith) (by linarith)
      (by linarith)
    have h2 := lobachevsky_add_le ha ha (by linarith)
    rw [show a + a = 2 * a by ring] at h2
    rw [show s - a + 2 * a = a + s by ring] at h1
    rw [show a - s = -(s - a) by ring, lobachevsky_neg]
    linarith

/-- **The phase of Habiro's sum for the Borromean rings is at most `8 Λ(π/4)`.** -/
theorem borromean_phase_le {x : ℝ} {y : Fin 3 → ℝ} (hx : 0 ≤ x) (hxy : ∀ i, x ≤ y i)
    (hy : ∀ i, y i ≤ π) :
    ∑ i, (lobachevsky (y i - x) - lobachevsky (y i + x)) +
      2 * (lobachevsky (2 * x) - lobachevsky x) ≤ 8 * lobachevsky (π / 4) := by
  have hpi := pi_pos
  have h4 : 0 ≤ lobachevsky (π / 4) := lobachevsky_nonneg (by linarith) (by linarith)
  have hmid : ∀ z, 0 ≤ z → z ≤ π / 2 →
      lobachevsky z + lobachevsky (π / 2 - z) ≤ 2 * lobachevsky (π / 4) := fun z h0 h1 => by
    have := lobachevsky_add_le_two_mul_midpoint (x := z) (y := π / 2 - z) h0 (by linarith)
      (by linarith)
    rwa [show (z + (π / 2 - z)) / 2 = π / 4 by ring] at this
  have hxπ : x ≤ π := (hxy 0).trans (hy 0)
  rcases le_or_gt x (π / 2) with hx2 | hx2
  · have key : ∀ i, lobachevsky (y i - x) - lobachevsky (y i + x) ≤
        2 * lobachevsky (π / 2 - x) := fun i => by
      have h := lobachevsky_add_sub_pair_le (a := π / 2 - x) (s := y i - π / 2) (by linarith)
        (by linarith) (by linarith [hxy i]) (by linarith [hy i])
      rw [show π / 2 - x + (y i - π / 2) = y i - x by ring,
        show π / 2 - x - (y i - π / 2) = π - (y i + x) by ring, lobachevsky_pi_sub] at h
      linarith
    have hd := two_mul_lobachevsky_sub_two_mul x
    have hs := sum_le_sum fun i (_ : i ∈ univ) => key i
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hs
    linarith [hmid x hx hx2]
  · set a := π - x with ha
    have key : ∀ i, lobachevsky (y i - x) - lobachevsky (y i + x) ≤ 2 * lobachevsky a :=
      fun i => by
      have h := lobachevsky_add_sub_pair_le (a := a) (s := π - y i) (by linarith) (by linarith)
        (by linarith [hy i]) (by linarith [hxy i])
      rw [show a - (π - y i) = y i - x by rw [ha]; ring,
        show a + (π - y i) = π - (y i + x) + π by rw [ha]; ring, lobachevsky_add_pi,
        lobachevsky_pi_sub] at h
      linarith
    have hd := two_mul_lobachevsky_sub_two_mul a
    have e1 : lobachevsky (2 * x) = -lobachevsky (2 * a) := by
      rw [show 2 * x = -(2 * a) + π + π by rw [ha]; ring, lobachevsky_add_pi, lobachevsky_add_pi,
        lobachevsky_neg]
    have e2 : lobachevsky x = -lobachevsky a := by
      rw [show x = π - a by rw [ha]; ring, lobachevsky_pi_sub]
    have hs := sum_le_sum fun i (_ : i ∈ univ) => key i
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hs
    linarith [hmid a (by linarith) (by linarith)]

/-- A sum of logarithms of sines over an interval as a difference of logarithms of factorials. -/
theorem sum_Icc_log_abs_two_mul_sin {r a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b + 1) :
    ∑ l ∈ Icc a b, log |2 * sin ((l : ℝ) * (2 * π / r))| =
      oddRootLogFactorial r b - oddRootLogFactorial r (a - 1) := by
  rw [oddRootLogFactorial, oddRootLogFactorial, ← sum_Ico_eq_sub _ (show a - 1 ≤ b by omega),
    ← Finset.Ico_add_one_right_eq_Icc]
  conv_lhs => rw [show a = a - 1 + 1 by omega,
    ← sum_Ico_add' (fun l : ℕ => log |2 * sin ((l : ℝ) * (2 * π / r))|)]
  push_cast
  rfl

/-- The product of sines over an interval, in logarithms of factorials. -/
theorem log_abs_prod_sin {r a b : ℕ} (hr : Odd r) (ha : 1 ≤ a) (hab : a ≤ b + 1) (hb : b < r) :
    ∏ l ∈ Icc a b, sin ((l : ℝ) * (2 * π / r)) ≠ 0 ∧
      log |∏ l ∈ Icc a b, sin ((l : ℝ) * (2 * π / r))| =
        oddRootLogFactorial r b - oddRootLogFactorial r (a - 1) -
          ((b + 1 - a : ℕ) : ℝ) * log 2 := by
  have hne : ∀ l ∈ Icc a b, sin ((l : ℝ) * (2 * π / r)) ≠ 0 := fun l hl =>
    sin_natCast_mul_two_pi_div_ne_zero hr (by simp only [mem_Icc] at hl; omega)
      (by simp only [mem_Icc] at hl; omega)
  refine ⟨prod_ne_zero_iff.2 hne, ?_⟩
  rw [abs_prod, log_prod fun l hl => abs_ne_zero.2 (hne l hl),
    ← sum_Icc_log_abs_two_mul_sin ha hab, eq_sub_iff_add_eq, ← Nat.card_Icc, ← nsmul_eq_mul,
    ← sum_const, ← sum_add_distrib]
  refine sum_congr rfl fun l hl => ?_
  rw [abs_mul, abs_two, log_mul two_ne_zero (abs_ne_zero.2 (hne l hl)), add_comm]

/-- A summand of Habiro's sum as a ratio of quantum factorials. -/
theorem borromeanTerm_ne_zero_and_log_abs {r j : ℕ} {n : Fin 3 → ℕ} (hr : Odd r)
    (hn : ∀ i, j < n i ∧ 2 * n i < r) :
    borromeanTerm r n j ≠ 0 ∧ log |borromeanTerm r n j| =
      ∑ i, (oddRootLogFactorial r (n i + j) - oddRootLogFactorial r (n i - j - 1)) -
        2 * (oddRootLogFactorial r (2 * j + 1) - oddRootLogFactorial r j) -
        oddRootLogFactorial r 1 := by
  have hj : 2 * j + 1 < r := by have := hn 0; omega
  have hN : ∀ i, ∏ l ∈ Icc (n i - j) (n i + j), sin ((l : ℝ) * (2 * π / r)) ≠ 0 ∧
      log |∏ l ∈ Icc (n i - j) (n i + j), sin ((l : ℝ) * (2 * π / r))| =
        oddRootLogFactorial r (n i + j) - oddRootLogFactorial r (n i - j - 1) -
          (2 * (j : ℝ) + 1) * log 2 := fun i => by
    have := hn i
    have h := log_abs_prod_sin (r := r) (a := n i - j) (b := n i + j) hr (by omega) (by omega)
      (by omega)
    rw [show n i + j + 1 - (n i - j) = 2 * j + 1 by omega] at h
    push_cast at h
    exact h
  obtain ⟨hD, hDlog⟩ := log_abs_prod_sin (r := r) (a := j + 1) (b := 2 * j + 1) hr (by omega)
    (by omega) hj
  rw [show 2 * j + 1 + 1 - (j + 1) = j + 1 by omega, Nat.add_sub_cancel] at hDlog
  push_cast at hDlog
  have hs : sin (2 * π / (r : ℝ)) ≠ 0 := by
    simpa using sin_natCast_mul_two_pi_div_ne_zero hr (j := 1) one_pos (by omega)
  have h1 : oddRootLogFactorial r 1 = log 2 + log |sin (2 * π / (r : ℝ))| := by
    simp [oddRootLogFactorial, abs_mul, log_mul two_ne_zero (abs_ne_zero.2 hs)]
  have hP : ∏ i, ∏ l ∈ Icc (n i - j) (n i + j), sin ((l : ℝ) * (2 * π / r)) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => (hN i).1
  have h16 : ((-16 : ℝ)) ^ j ≠ 0 := by positivity
  have hden := mul_ne_zero (pow_ne_zero 2 hD) hs
  refine ⟨div_ne_zero (mul_ne_zero h16 hP) hden, ?_⟩
  have e16 : log |(-16 : ℝ) ^ j| = 4 * j * log 2 := by
    rw [abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 16), log_pow,
      show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]
    push_cast
    ring
  rw [borromeanTerm, abs_div, log_div (abs_ne_zero.2 (mul_ne_zero h16 hP)) (abs_ne_zero.2 hden),
    abs_mul, log_mul (abs_ne_zero.2 h16) (abs_ne_zero.2 hP), e16, abs_prod,
    log_prod fun i _ => abs_ne_zero.2 (hN i).1, abs_mul, abs_pow,
    log_mul (pow_ne_zero 2 (abs_ne_zero.2 hD)) (abs_ne_zero.2 hs), log_pow, hDlog, h1]
  simp only [Fin.sum_univ_three, (hN _).2]
  push_cast
  ring

/-- The combination of values of `Λ` that a summand follows. -/
def borromeanPhase (r : ℕ) (n : Fin 3 → ℕ) (j : ℕ) : ℝ :=
  ∑ i, (lobachevsky (((n i - j - 1 : ℕ) : ℝ) * (2 * π / r)) -
      lobachevsky (((n i + j : ℕ) : ℝ) * (2 * π / r))) +
    2 * (lobachevsky (((2 * j + 1 : ℕ) : ℝ) * (2 * π / r)) -
      lobachevsky ((j : ℝ) * (2 * π / r)))

/-- The logarithm of a summand follows the phase, up to `340 log r`. -/
theorem abs_log_abs_borromeanTerm_sub_le {r j : ℕ} {n : Fin 3 → ℕ} (hr : Odd r) (hr3 : 3 ≤ r)
    (hn : ∀ i, j < n i ∧ 2 * n i < r) :
    |log |borromeanTerm r n j| - r / (2 * π) * borromeanPhase r n j| ≤ 340 * log r := by
  have hj : 2 * j + 1 < r := by have := hn 0; omega
  rw [(borromeanTerm_ne_zero_and_log_abs hr hn).2]
  have hb : ∀ k, k < r → _ := fun k hk => abs_le.1
    (abs_oddRootLogFactorial_add_le hr hr3 (n := k) hk)
  have h1 : |oddRootLogFactorial r 1| ≤ log r := by
    have := abs_log_abs_two_mul_sin_odd_le hr (k := 1) one_pos (by omega)
    simpa [oddRootLogFactorial] using this
  have hlog : 0 ≤ log (r : ℝ) := log_natCast_nonneg r
  have a0 := hb (n 0 + j) (by have := hn 0; omega)
  have a1 := hb (n 1 + j) (by have := hn 1; omega)
  have a2 := hb (n 2 + j) (by have := hn 2; omega)
  have b0 := hb (n 0 - j - 1) (by have := hn 0; omega)
  have b1 := hb (n 1 - j - 1) (by have := hn 1; omega)
  have b2 := hb (n 2 - j - 1) (by have := hn 2; omega)
  have c0 := hb (2 * j + 1) hj
  have c1 := hb j (by omega)
  obtain ⟨d0, d1⟩ := abs_le.1 h1
  simp only [borromeanPhase, Fin.sum_univ_three, mul_add, mul_sub]
  rw [abs_le]
  constructor <;> linarith [a0.1, a0.2, a1.1, a1.2, a2.1, a2.2, b0.1, b0.2, b1.1, b1.2, b2.1, b2.2,
    c0.1, c0.2, c1.1, c1.2]

/-- Every summand of Habiro's sum, at dimensions at most `(r - 1)/2`, is at most
`exp (4 r Λ(π/4)/π + 353 log r)`. -/
theorem abs_borromeanTerm_le {r j : ℕ} {n : Fin 3 → ℕ} (hr : Odd r) (hr3 : 3 ≤ r)
    (hn : ∀ i, 2 * n i < r) :
    |borromeanTerm r n j| ≤ exp (4 * r / π * lobachevsky (π / 4) + 353 * log r) := by
  by_cases hex : ∃ i, n i ≤ j
  · obtain ⟨i, hi⟩ := hex
    rw [borromeanTerm_eq_zero hi, abs_zero]
    exact (exp_pos _).le
  push Not at hex
  have hn' : ∀ i, j < n i ∧ 2 * n i < r := fun i => ⟨hex i, hn i⟩
  rw [← log_le_iff_le_exp (abs_pos.2 (borromeanTerm_ne_zero_and_log_abs hr hn').1)]
  have hest := (abs_le.1 (abs_log_abs_borromeanTerm_sub_le hr hr3 hn')).2
  have hpi := pi_pos
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr3
  set h : ℝ := 2 * π / r with hh
  have hh0 : 0 < h := by positivity
  have hrh : (r : ℝ) * h = 2 * π := by rw [hh]; field_simp
  have hjr : ((2 * j + 1 : ℕ) : ℝ) < r := by
    exact_mod_cast (show 2 * j + 1 < r by have := hn' 0; omega)
  push_cast at hjr
  set x : ℝ := ((j : ℝ) + 1 / 2) * h with hx
  have hyle : ∀ i, x ≤ ((n i : ℝ) - 1 / 2) * h ∧ ((n i : ℝ) - 1 / 2) * h ≤ π := fun i => by
    have e1 : ((j + 1 : ℕ) : ℝ) ≤ n i := by exact_mod_cast hex i
    have e2 : ((2 * n i + 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast hn i
    push_cast at e1 e2
    exact ⟨mul_le_mul_of_nonneg_right (by linarith) hh0.le, by nlinarith⟩
  have hF := borromean_phase_le (x := x) (y := fun i => ((n i : ℝ) - 1 / 2) * h) (by positivity)
    (fun i => (hyle i).1) fun i => (hyle i).2
  have hstep := lobachevsky_add_sub_le (show 0 ≤ (j : ℝ) * h by positivity)
    (show (j : ℝ) * h < 2 * π by nlinarith) (show 0 ≤ h / 2 by positivity)
    fun z hz => lobachevsky_le_log_div hr3 (y := z)
      ⟨hz.1, hz.2.trans (by rw [← hh]; linarith)⟩
  rw [show (j : ℝ) * h + h / 2 = x by rw [hx]; ring] at hstep
  have hphase : borromeanPhase r n j ≤ 8 * lobachevsky (π / 4) + 4 * (19 * log r / r) := by
    have e : ∀ i, ((n i - j - 1 : ℕ) : ℝ) * h = ((n i : ℝ) - 1 / 2) * h - x ∧
        ((n i + j : ℕ) : ℝ) * h = ((n i : ℝ) - 1 / 2) * h + x := fun i => by
      rw [Nat.sub_sub, Nat.cast_sub (show j + 1 ≤ n i from hex i)]
      push_cast
      exact ⟨by ring, by ring⟩
    have e' : ((2 * j + 1 : ℕ) : ℝ) * h = 2 * x := by push_cast; rw [hx]; ring
    simp only [borromeanPhase, ← hh, (e _).1, (e _).2, e']
    linarith
  have hmul : r / (2 * π) * borromeanPhase r n j ≤
      r / (2 * π) * (8 * lobachevsky (π / 4) + 4 * (19 * log r / r)) :=
    mul_le_mul_of_nonneg_left hphase (by positivity)
  have e : r / (2 * π) * (8 * lobachevsky (π / 4) + 4 * (19 * log r / r)) =
      4 * r / π * lobachevsky (π / 4) + 38 / π * log r := by field_simp; ring
  have h38 : 38 / π * log r ≤ 13 * log r := mul_le_mul_of_nonneg_right
    (by rw [div_le_iff₀ hpi]; linarith [pi_gt_three]) (log_natCast_nonneg r)
  linarith

/-- At the dimensions `(m, m, m)` the product of sines of each factor has the sign `(-1)^j`. -/
theorem neg_one_pow_mul_prod_sin_pos {m : ℕ} : ∀ j, j < m →
    0 < (-1 : ℝ) ^ j * ∏ l ∈ Icc (m - j) (m + j), sin ((l : ℝ) * (2 * π / (2 * m + 1 : ℕ)))
  | 0, h => by
    simp only [pow_zero, Nat.sub_zero, Nat.add_zero, Icc_self, prod_singleton, one_mul]
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast h
    refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
    push_cast
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [pi_pos]
  | j + 1, h => by
    have ih := neg_one_pow_mul_prod_sin_pos (m := m) j (by omega)
    have hsplit : Icc (m - (j + 1)) (m + (j + 1)) =
        insert (m - (j + 1)) (insert (m + (j + 1)) (Icc (m - j) (m + j))) := by
      ext l; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, prod_insert (by simp only [mem_insert, mem_Icc]; omega),
      prod_insert (by simp only [mem_Icc]; omega)]
    have hm : ((j + 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast h
    push_cast at hm
    set θ : ℝ := 2 * π / ((2 * m + 1 : ℕ) : ℝ) with hθ
    have hθ0 : 0 < θ := by positivity
    have hmθ : (2 * (m : ℝ) + 1) * θ = 2 * π := by rw [hθ]; push_cast; field_simp
    have h1 : 0 < sin (((m - (j + 1) : ℕ) : ℝ) * θ) := by
      rw [Nat.cast_sub (by omega)]; push_cast
      refine sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) hθ0) ?_
      nlinarith
    have h2 : sin (((m + (j + 1) : ℕ) : ℝ) * θ) < 0 := by
      push_cast
      have := sin_pos_of_pos_of_lt_pi (x := ((m : ℝ) + (j + 1)) * θ - π) (by nlinarith)
        (by nlinarith)
      rw [sin_sub_pi] at this
      linarith
    rw [pow_succ]
    nlinarith [mul_pos (mul_pos ih h1) (neg_pos.2 h2)]

/-- At the dimensions `(m, m, m)` all summands are nonnegative. -/
theorem borromeanTerm_middle_nonneg (m j : ℕ) :
    0 ≤ borromeanTerm (2 * m + 1) (fun _ => m) j := by
  rcases le_or_gt m j with h | h
  · rw [borromeanTerm_eq_zero (n := fun _ : Fin 3 => m) (i := 0) h]
  have hP := neg_one_pow_mul_prod_sin_pos j h
  have hs : 0 < sin (2 * π / ((2 * m + 1 : ℕ) : ℝ)) := by
    refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
    have : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    rw [div_lt_iff₀ (by positivity)]
    push_cast
    nlinarith [pi_pos]
  rw [borromeanTerm, prod_const, card_univ, Fintype.card_fin]
  generalize ∏ l ∈ Icc (m - j) (m + j), sin ((l : ℝ) * (2 * π / ((2 * m + 1 : ℕ) : ℝ))) = P at hP ⊢
  refine div_nonneg ?_ (mul_nonneg (sq_nonneg _) hs.le)
  rw [show (-16 : ℝ) ^ j * P ^ 3 = 16 ^ j * ((-1 : ℝ) ^ j * P) * P ^ 2 by
    rw [neg_pow (16 : ℝ) j]; ring]
  exact mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) j) hP.le) (sq_nonneg P)

/-- The phase of the summand `j = 3m/4` at `(m, m, m)` tends to `8 Λ(π/4)`. -/
theorem tendsto_borromeanPhase_middle :
    Tendsto (fun m : ℕ => borromeanPhase (2 * m + 1) (fun _ => m) (3 * m / 4)) atTop
      (𝓝 (8 * lobachevsky (π / 4))) := by
  set h : ℕ → ℝ := fun m => 2 * π / ((2 * m + 1 : ℕ) : ℝ) with hh
  have hh0 : Tendsto h atTop (𝓝 0) := (tendsto_const_div_atTop_nhds_zero_nat (2 * π)).comp
    (tendsto_atTop_mono (fun m => show m ≤ 2 * m + 1 by omega) tendsto_id)
  have hpos : ∀ m, 0 ≤ h m := fun m => by positivity
  have hm : Tendsto (fun m : ℕ => (m : ℝ) * h m) atTop (𝓝 π) := by
    have : Tendsto (fun m => π - h m / 2) atTop (𝓝 π) := by
      simpa using (hh0.div_const 2).const_sub π
    refine this.congr fun m => ?_
    simp only [hh]; field_simp; push_cast; ring
  have hj : Tendsto (fun m : ℕ => ((3 * m / 4 : ℕ) : ℝ) * h m) atTop (𝓝 (3 * π / 4)) := by
    have hup : Tendsto (fun m : ℕ => 3 / 4 * ((m : ℝ) * h m)) atTop (𝓝 (3 * π / 4)) := by
      rw [show 3 * π / 4 = 3 / 4 * π by ring]
      exact hm.const_mul _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun m : ℕ => 3 / 4 * ((m : ℝ) * h m) - h m) atTop _ by
        simpa using hup.sub hh0) hup (fun m => ?_) fun m => ?_
    · have : ((3 * m : ℕ) : ℝ) ≤ ((4 * (3 * m / 4) + 4 : ℕ) : ℝ) := by
        exact_mod_cast (show 3 * m ≤ 4 * (3 * m / 4) + 4 by omega)
      push_cast at this
      nlinarith [hpos m]
    · have : ((4 * (3 * m / 4) : ℕ) : ℝ) ≤ ((3 * m : ℕ) : ℝ) := by
        exact_mod_cast (show 4 * (3 * m / 4) ≤ 3 * m by omega)
      push_cast at this
      nlinarith [hpos m]
  have hΛ := lobachevsky_continuous
  have t1 : Tendsto (fun m => lobachevsky (((m - 3 * m / 4 - 1 : ℕ) : ℝ) * h m)) atTop
      (𝓝 (lobachevsky (π - 3 * π / 4 - 0))) := by
    refine ((hΛ.tendsto _).comp ((hm.sub hj).sub hh0)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm1
    simp only [Function.comp_apply]
    rw [Nat.cast_sub (show 1 ≤ m - 3 * m / 4 by omega),
      Nat.cast_sub (show 3 * m / 4 ≤ m by omega)]
    push_cast
    ring_nf
  have t2 : Tendsto (fun m => lobachevsky (((m + 3 * m / 4 : ℕ) : ℝ) * h m)) atTop
      (𝓝 (lobachevsky (π + 3 * π / 4))) := by
    refine ((hΛ.tendsto _).comp (hm.add hj)).congr fun m => ?_
    simp [add_mul]
  have t3 : Tendsto (fun m => lobachevsky (((2 * (3 * m / 4) + 1 : ℕ) : ℝ) * h m)) atTop
      (𝓝 (lobachevsky (2 * (3 * π / 4) + 0))) := by
    refine ((hΛ.tendsto _).comp ((hj.const_mul 2).add hh0)).congr fun m => ?_
    simp only [Function.comp_apply]
    push_cast
    ring_nf
  have t4 := (hΛ.tendsto (3 * π / 4)).comp hj
  have := ((t1.sub t2).const_mul 3).add ((t3.sub t4).const_mul 2)
  rw [show π - 3 * π / 4 - 0 = π / 4 by ring, show π + 3 * π / 4 = π - π / 4 + π by ring,
    lobachevsky_add_pi, lobachevsky_pi_sub, show 2 * (3 * π / 4) + 0 = π / 2 + π by ring,
    lobachevsky_add_pi, lobachevsky_pi_div_two, show 3 * π / 4 = π - π / 4 by ring,
    lobachevsky_pi_sub] at this
  rw [show 3 * (lobachevsky (π / 4) - -lobachevsky (π / 4)) +
    2 * (0 - -lobachevsky (π / 4)) = 8 * lobachevsky (π / 4) by ring] at this
  refine this.congr fun m => ?_
  simp only [borromeanPhase, Function.comp_apply, hh, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-- **The growth of the squared coloured Jones values of the Borromean rings.**  With
`r = 2m + 1`, `(2π/r) log ∑ J(n)²` over the dimensions `1 ≤ n_i ≤ m` tends to `16 Λ(π/4)`, twice
the volume of the regular ideal octahedron, `J = borromeanSum r` being the values at
`q = e^{4πi/r}`. -/
theorem tendsto_log_sum_sq_borromeanSum :
    Tendsto (fun m : ℕ => 2 * π / ((2 * m + 1 : ℕ) : ℝ) *
      log (∑ n ∈ Fintype.piFinset fun _ : Fin 3 => Icc 1 m, borromeanSum (2 * m + 1) n ^ 2))
      atTop (𝓝 (16 * lobachevsky (π / 4))) := by
  have hpi := pi_pos
  set R : ℕ → ℝ := fun m => ((2 * m + 1 : ℕ) : ℝ) with hR
  have hcmp : ∀ᶠ m : ℕ in atTop,
      2 * borromeanPhase (2 * m + 1) (fun _ => m) (3 * m / 4) -
          4 * π * 340 * (log (R m) / R m) ≤
        2 * π / R m * log (∑ n ∈ Fintype.piFinset fun _ : Fin 3 => Icc 1 m,
          borromeanSum (2 * m + 1) n ^ 2) ∧
      2 * π / R m * log (∑ n ∈ Fintype.piFinset fun _ : Fin 3 => Icc 1 m,
          borromeanSum (2 * m + 1) n ^ 2) ≤
        16 * lobachevsky (π / 4) + 2 * π * 711 * (log (R m) / R m) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    set r := 2 * m + 1 with hr
    have hRr : R m = (r : ℝ) := rfl
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    have hlog : 0 ≤ log (r : ℝ) := log_nonneg hr1
    set S := ∑ n ∈ Fintype.piFinset fun _ : Fin 3 => Icc 1 m, borromeanSum r n ^ 2 with hS
    set E := exp (4 * r / π * lobachevsky (π / 4) + 353 * log r) with hE
    set j := 3 * m / 4 with hj
    have hn : ∀ i : Fin 3, j < (fun _ : Fin 3 => m) i ∧ 2 * (fun _ : Fin 3 => m) i < r :=
      fun _ => ⟨by show 3 * m / 4 < m; omega, by show 2 * m < r; omega⟩
    set T := borromeanTerm r (fun _ => m) j with hT
    have hlow : T ^ 2 ≤ S := by
      refine le_trans ?_ (single_le_sum (fun n _ => sq_nonneg _)
        (Fintype.mem_piFinset.2 fun _ => mem_Icc.2 ⟨hm, le_rfl⟩ :
          (fun _ : Fin 3 => m) ∈ Fintype.piFinset fun _ : Fin 3 => Icc 1 m))
      refine pow_le_pow_left₀ (borromeanTerm_middle_nonneg m j) ?_ 2
      exact single_le_sum (fun k _ => borromeanTerm_middle_nonneg m k)
        (mem_range.2 (show j < m by omega))
    have hup : S ≤ (r : ℝ) ^ 3 * ((r : ℝ) * E) ^ 2 := by
      refine (sum_le_card_nsmul _ _ (((r : ℝ) * E) ^ 2) fun n hn => ?_).trans ?_
      · rw [← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs _ _).trans
          ((sum_le_card_nsmul _ _ E fun k _ => abs_borromeanTerm_le ⟨m, rfl⟩ (by omega)
            fun i => ?_).trans ?_)) 2
        · have := (mem_Icc.1 (Fintype.mem_piFinset.1 hn i)).2
          omega
        · rw [card_range, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
          have := (mem_Icc.1 (Fintype.mem_piFinset.1 hn 0)).2
          exact_mod_cast (show n 0 ≤ r by omega)
      · rw [Fintype.card_piFinset, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        simp only [Nat.card_Icc, prod_const, card_univ, Fintype.card_fin]
        push_cast
        refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 3
        exact_mod_cast (show m + 1 - 1 ≤ r by omega)
    have hT0 := (borromeanTerm_ne_zero_and_log_abs (r := r) ⟨m, rfl⟩ hn).1
    have hT2 : 0 < T ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hT0).symm
    have hest := (abs_le.1 (abs_log_abs_borromeanTerm_sub_le (r := r) ⟨m, rfl⟩
      (by omega) hn)).1
    have hr0 : 0 < (r : ℝ) := by linarith
    have hmul : 0 ≤ 2 * π / (r : ℝ) := by positivity
    constructor
    · have h1 := log_le_log hT2 hlow
      rw [← sq_abs, log_pow] at h1
      push_cast at h1
      have h2 : 2 * ((r : ℝ) / (2 * π) * borromeanPhase r (fun _ => m) j - 340 * log r) ≤
          log S := by
        rw [hT] at h1
        linarith
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h2 hmul)
      rw [hRr]
      field_simp
      ring
    · have h1 := log_le_log (hT2.trans_le hlow) hup
      rw [log_mul (by positivity) (by positivity), log_pow, log_pow,
        log_mul hr0.ne' (exp_pos _).ne', log_exp] at h1
      push_cast at h1
      refine (mul_le_mul_of_nonneg_left h1 hmul).trans (le_of_eq ?_)
      rw [hRr]
      field_simp
      ring
  have hz := tendsto_log_two_mul_add_one_div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun m => 2 * borromeanPhase (2 * m + 1) (fun _ => m) (3 * m / 4) -
      4 * π * 340 * (log (R m) / R m))
    (h := fun m => 16 * lobachevsky (π / 4) + 2 * π * 711 * (log (R m) / R m))
    ?_ ?_ (hcmp.mono fun m hm => hm.1) (hcmp.mono fun m hm => hm.2)
  · have := (tendsto_borromeanPhase_middle.const_mul 2).sub (hz.const_mul (4 * π * 340))
    rwa [mul_zero, sub_zero, show (2 : ℝ) * (8 * lobachevsky (π / 4)) =
      16 * lobachevsky (π / 4) by ring] at this
  · have := (hz.const_mul (2 * π * 711)).const_add (16 * lobachevsky (π / 4))
    rwa [mul_zero, add_zero] at this

end VolumeConjecture

end

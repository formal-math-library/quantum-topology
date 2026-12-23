import Canon.Lemmas.ModularInvariant.SlTwo.SineKernel
import Mathlib.Data.ZMod.Units
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Nat.Log

/-!
# Numbers with the sign pattern of one

For a modular invariant of affine `sl₂` at level `n - 2`, a non-zero entry `Z (1, b)` forces
`b² ≡ 1 (mod 4n)` and `sin (π h / n)`, `sin (π h b / n)` to have one sign for every `h` prime to
`2n`. Such `b` is `1`, or `n - 1` for `n ≡ 2 (mod 4)`, or one of `b = 7` at `n = 12` and
`b = 11, 19` at `n = 30`.

## Main results

* `ModularInvariant.SlTwo.eq_of_sameSign`: the list of such numbers.
-/

namespace ModularInvariant.SlTwo

variable {n : ℕ}

/-- The numbers `b` whose multiples by units have the signs of the units. -/
def SameSign (n b : ℕ) : Prop :=
  ∀ h : ℕ, h.Coprime (2 * n) → sgn n h = sgn n (h * b)

/-- Sign one on the first half of a period. -/
theorem sgn_eq_one {x : ℤ} (t : ℤ) (h₀ : 2 * n * t < x) (h₁ : x < 2 * n * t + n) :
    sgn n x = 1 := by
  have hr : x % (2 * n) = x - 2 * n * t := by
    rw [show x = (x - 2 * n * t) + 2 * n * t by ring, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by omega) (by omega)]
    ring
  unfold sgn; rw [hr]; split_ifs <;> omega

/-- Sign minus one on the second half of a period. -/
theorem sgn_eq_neg_one {x : ℤ} (t : ℤ) (h₀ : 2 * n * t + n < x) (h₁ : x < 2 * n * t + 2 * n) :
    sgn n x = -1 := by
  have hr : x % (2 * n) = x - 2 * n * t := by
    rw [show x = (x - 2 * n * t) + 2 * n * t by ring, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by omega) (by omega)]
    ring
  unfold sgn; rw [hr]; split_ifs <;> omega

/-- The sign has period `2n`. -/
theorem sgn_add_mul (x t : ℤ) : sgn n (x + 2 * n * t) = sgn n x := by
  simp [sgn, Int.add_mul_emod_self_left]

/-- An argument of sign one lies in the first half of some period. -/
theorem exists_window_of_sgn_eq_one {x : ℤ} (h : sgn n x = 1) :
    ∃ t : ℤ, 2 * n * t < x ∧ x < 2 * n * t + n := by
  have hx := Int.emod_add_mul_ediv x (2 * n)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso; unfold sgn at h; split_ifs at h <;> omega
  have := Int.emod_nonneg x (show (2 * n : ℤ) ≠ 0 by omega)
  have := Int.emod_lt_of_pos x (show (0 : ℤ) < 2 * n by omega)
  unfold sgn at h
  refine ⟨x / (2 * n), ?_⟩
  split_ifs at h <;> omega

/-- A number with square one modulo `4n` is odd and prime to `n`. -/
theorem odd_and_coprime_of_sq_modEq_one {b : ℕ} (hb : b * b ≡ 1 [MOD 4 * n]) :
    b % 2 = 1 ∧ b.Coprime (2 * n) := by
  have h2 : b * b ≡ 1 [MOD 2] := hb.of_dvd (dvd_mul_of_dvd_left (by norm_num) n)
  have hodd : b % 2 = 1 := by
    rw [Nat.ModEq, Nat.mul_mod] at h2
    rcases Nat.mod_two_eq_zero_or_one b with h | h <;> simp_all
  refine ⟨hodd, Nat.coprime_of_mul_modEq_one b (hb.of_dvd ?_)⟩
  exact ⟨2, by ring⟩

/-- The odd case: only `b = 1`. -/
theorem eq_one_of_sameSign_odd {b : ℕ} (hn : n % 2 = 1) (hb₀ : 0 < b) (hbn : b < n)
    (hb2 : b % 2 = 1) (hs : SameSign n b) : b = 1 := by
  have key : ∀ i : ℕ, 2 ^ i < n → 2 ^ i * b < n := by
    intro i
    induction i with
    | zero => intro _; simpa using hbn
    | succ i ih =>
      intro hi
      have hlt := ih (lt_of_le_of_lt (Nat.pow_le_pow_right two_pos i.le_succ) hi)
      obtain ⟨X, hX⟩ : ∃ X, 2 ^ i = X := ⟨_, rfl⟩
      have hpow : 2 ^ (i + 1) = 2 * X := by rw [pow_succ, hX]; ring
      rw [hX] at hlt; rw [hpow] at hi ⊢
      by_contra hge
      have hX0 : 0 < X := hX ▸ Nat.two_pow_pos i
      have hne : 2 * X * b ≠ n := fun h => by
        rw [← h, Nat.mul_mod, Nat.mul_mod_right] at hn; simp at hn
      have hcop : (n - 2 * X).Coprime (2 * n) := by
        refine Nat.Coprime.mul_right ?_ ?_
        · rw [Nat.coprime_two_right, Nat.odd_iff]; omega
        · rw [Nat.coprime_self_sub_left (by omega), ← hpow]
          exact Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 (Nat.odd_iff.2 hn))
      have h1 : sgn n ((n - 2 * X : ℕ) : ℤ) = 1 := sgn_eq_one 0 (by omega) (by omega)
      have h2 : sgn n (((n - 2 * X : ℕ) : ℤ) * b) = -1 := by
        obtain ⟨k, hk⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
        have hlt' : ((2 * X * b : ℕ) : ℤ) < 2 * n := by
          exact_mod_cast (show 2 * X * b < 2 * n by rw [mul_assoc]; omega)
        have hgt : (n : ℤ) < (2 * X * b : ℕ) := by
          exact_mod_cast (show n < 2 * X * b by omega)
        refine sgn_eq_neg_one (n := n) ((k : ℤ) - 1) ?_ ?_ <;>
          · rw [Nat.cast_sub (by omega)]
            push_cast [hk] at hlt' hgt ⊢
            nlinarith
      have h3 := hs _ hcop
      rw [h1, h2] at h3; norm_num at h3
  have hex : ∃ i, 2 ^ i < n ∧ n ≤ 2 ^ (i + 1) := by
    refine ⟨Nat.log 2 (n - 1), ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos (n - 1) with h | h
      · omega
      · have := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.1 h); omega
    · have := Nat.lt_pow_succ_log_self one_lt_two (n - 1); omega
  obtain ⟨i, hi, hi'⟩ := hex
  have h := key i hi
  rw [pow_succ] at hi'
  by_contra hne
  have : 2 ^ i * 2 ≤ 2 ^ i * b := Nat.mul_le_mul_left _ (by omega)
  omega

section Double

variable {m b : ℕ}

/-- The units `m + 2 ^ i` give a window for `2 ^ i * b`. -/
theorem exists_window_pow (hm : m % 2 = 1) (hs : SameSign (2 * m) b) {i : ℕ} (hi₀ : i ≠ 0)
    (hi : 2 ^ i < m) :
    ∃ t : ℤ, 4 * m * t < (m + 2 ^ i : ℤ) * b ∧ (m + 2 ^ i : ℤ) * b < 4 * m * t + 2 * m := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hcop : (m + 2 ^ (j + 1)).Coprime (2 * (2 * m)) := by
    have h2 : (m + 2 ^ (j + 1)).Coprime 2 := by
      rw [Nat.coprime_two_right, Nat.odd_iff, pow_succ]; omega
    refine h2.mul_right (h2.mul_right ?_)
    rw [Nat.coprime_self_add_left]
    exact Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 (Nat.odd_iff.2 hm))
  have h1 : sgn (2 * m) ((m + 2 ^ (j + 1) : ℕ) : ℤ) = 1 := by
    refine sgn_eq_one 0 ?_ ?_ <;> push_cast
    · have : (0 : ℤ) < 2 ^ (j + 1) := pow_pos two_pos _
      omega
    · have : (2 : ℤ) ^ (j + 1) < m := by exact_mod_cast hi
      omega
  obtain ⟨t, ht⟩ := exists_window_of_sgn_eq_one ((hs _ hcop).symm.trans h1)
  push_cast at ht
  exact ⟨t, by linear_combination ht.1, by linear_combination ht.2⟩

/-- The case `n = 2m`, `m` odd and `b ≡ 1 (mod 4)`: only `1` and `n - 1`. -/
theorem eq_of_sameSign_two_mul_odd_one (hm : m % 2 = 1) (hm₁ : 1 < m) (hbn : b < 2 * m)
    (hb4 : b % 4 = 1) (hs : SameSign (2 * m) b) : b = 1 ∨ b + 1 = 2 * m := by
  obtain ⟨q, hq⟩ : ∃ q : ℤ, (b : ℤ) = 4 * q + 1 := ⟨(b / 4 : ℕ), by omega⟩
  have win : ∀ i, i ≠ 0 → 2 ^ i < m →
      ∃ t : ℤ, 4 * m * t - m < 2 ^ i * b ∧ (2 : ℤ) ^ i * b < 4 * m * t + m := by
    intro i h₀ h
    obtain ⟨t, h1, h2⟩ := exists_window_pow hm hs h₀ h
    refine ⟨t - q, ?_, ?_⟩ <;> rw [hq] at h1 h2 ⊢ <;> linarith
  obtain ⟨y, hy, hy', hyq⟩ : ∃ y : ℤ, (y = b ∨ y = b - 2 * m) ∧ (-m < 2 * y ∧ 2 * y < m) ∧
      (4 * (m : ℤ)) ∣ 2 * (b - y) := by
    have h3 : 2 < m := by omega
    obtain ⟨t, h1, h2⟩ := win 1 one_ne_zero (by simpa using h3)
    have ht0 : -1 < t := by nlinarith
    have ht1 : t < 2 := by nlinarith
    interval_cases t
    · exact ⟨b, .inl rfl, by omega, by simp⟩
    · exact ⟨b - 2 * m, .inr rfl, by omega, ⟨1, by ring⟩⟩
  obtain ⟨d, hd⟩ := hyq
  have key : ∀ i, 2 ^ (i + 1) < m → -m < (2 : ℤ) ^ (i + 1) * y ∧ (2 : ℤ) ^ (i + 1) * y < m := by
    intro i
    induction i with
    | zero => intro _; simpa using hy'
    | succ i ih =>
      intro hi
      obtain ⟨hlo, hhi⟩ := ih (lt_of_le_of_lt (Nat.pow_le_pow_right two_pos (by omega)) hi)
      obtain ⟨t, h1, h2⟩ := win (i + 1 + 1) (by omega) hi
      have hcast : (2 : ℤ) ^ (i + 1 + 1) * b = 2 ^ (i + 1 + 1) * y + 4 * m * (2 ^ (i + 1) * d) := by
        rw [pow_succ (2 : ℤ) (i + 1)]; linear_combination (2 : ℤ) ^ (i + 1) * hd
      rw [hcast] at h1 h2
      rw [pow_succ (2 : ℤ) (i + 1)] at h1 h2 ⊢
      generalize (2 : ℤ) ^ (i + 1) * d = D at h1 h2
      rw [show (2 : ℤ) ^ (i + 1) * 2 * y = 2 * (2 ^ (i + 1) * y) by ring] at h1 h2 ⊢
      generalize (2 : ℤ) ^ (i + 1) * y = A at *
      have : -1 < t - D := by nlinarith
      have : t - D < 1 := by nlinarith
      obtain rfl : t = D := by omega
      omega
  obtain ⟨i, hi, hi'⟩ : ∃ i, 2 ^ (i + 1) < m ∧ m ≤ 2 ^ (i + 2) := by
    obtain ⟨j, hj⟩ : ∃ j, Nat.log 2 (m - 1) = j + 1 :=
      ⟨Nat.log 2 (m - 1) - 1, by
        have := Nat.log_pos one_lt_two (show 2 ≤ m - 1 by omega); omega⟩
    refine ⟨j, ?_, ?_⟩
    · have := Nat.pow_log_le_self 2 (show m - 1 ≠ 0 by omega); rw [hj] at this; omega
    · have := Nat.lt_pow_succ_log_self one_lt_two (m - 1); rw [hj] at this
      exact Nat.le_of_pred_lt (by simpa using this)
  obtain ⟨hlo, hhi⟩ := key i hi
  have hi'' : (m : ℤ) ≤ 2 * 2 ^ (i + 1) := by
    rw [← pow_succ']; exact_mod_cast hi'
  have hp : (0 : ℤ) < 2 ^ (i + 1) := pow_pos two_pos _
  have hy2 : -2 < y ∧ y < 2 := ⟨by nlinarith, by nlinarith⟩
  omega

/-- The case `n = 2m`, `m` odd, `b ≡ 3 (mod 4)` and `b < m`: only `b = 11` at `n = 30`. -/
theorem eq_of_sameSign_two_mul_odd_three (hm : m % 2 = 1) (hbm : b < m) (hb4 : b % 4 = 3)
    (hb : b * b ≡ 1 [MOD 8 * m]) (hs : SameSign (2 * m) b) : m = 15 ∧ b = 11 := by
  obtain ⟨q, hq⟩ : ∃ q : ℤ, (b : ℤ) = 4 * q + 3 := ⟨(b / 4 : ℕ), by omega⟩
  obtain ⟨y, hy⟩ : ∃ y : ℤ, y = 3 * (b : ℤ) - 2 * m := ⟨_, rfl⟩
  have win : ∀ i, i ≠ 0 → 2 ^ i < m → ∃ t : ℤ, 12 * m * t + 3 * m < 2 ^ i * (2 * m) + 2 ^ i * y ∧
      2 ^ i * (2 * (m : ℤ)) + 2 ^ i * y < 12 * m * t + 9 * m := by
    intro i h₀ h
    obtain ⟨t, h1, h2⟩ := exists_window_pow hm hs h₀ h
    refine ⟨t - q - 1, ?_, ?_⟩ <;> rw [hy, hq] <;> rw [hq] at h1 h2 <;> linarith
  have key : ∀ i, 2 ^ (i + 1) < m →
      (2 ^ (i + 2) % 12 = 4 ∧ -m < (2 : ℤ) ^ (i + 1) * y ∧ (2 : ℤ) ^ (i + 1) * y < 2 * m) ∨
        (2 ^ (i + 2) % 12 = 8 ∧ -(2 * m : ℤ) < 2 ^ (i + 1) * y ∧ (2 : ℤ) ^ (i + 1) * y < m) := by
    intro i
    induction i with
    | zero =>
      intro hi
      obtain ⟨t, h1, h2⟩ := win 1 one_ne_zero hi
      norm_num at h1 h2 ⊢
      have : -1 < t := by nlinarith
      have : t < 1 := by nlinarith
      obtain rfl : t = 0 := by omega
      omega
    | succ i ih =>
      intro hi
      have ih := ih (lt_of_le_of_lt (Nat.pow_le_pow_right two_pos (by omega)) hi)
      obtain ⟨t, h1, h2⟩ := win (i + 1 + 1) (by omega) hi
      have hc : (2 : ℤ) ^ (i + 1 + 1) = ((2 ^ (i + 2) : ℕ) : ℤ) := by push_cast; rfl
      have hA : (2 : ℤ) ^ (i + 1 + 1) * y = 2 * (2 ^ (i + 1) * y) := by ring
      have hm2 : (2 : ℤ) ^ (i + 1 + 1) * (2 * m) = 2 * m * ((2 ^ (i + 2) : ℕ) : ℤ) := by
        rw [hc]; ring
      rw [hA, hm2] at h1 h2
      rw [show i + 1 + 2 = i + 2 + 1 by omega, pow_succ 2 (i + 2),
        show (2 : ℤ) ^ (i + 1 + 1) * y = 2 * (2 ^ (i + 1) * y) from hA]
      generalize (2 : ℤ) ^ (i + 1) * y = A at *
      obtain ⟨k, hk⟩ : ∃ k, (2 : ℕ) ^ (i + 2) = 12 * k + 4 ∨ 2 ^ (i + 2) = 12 * k + 8 :=
        ⟨2 ^ (i + 2) / 12, by omega⟩
      rcases hk with hk | hk <;> rw [hk] at h1 h2 <;> push_cast at h1 h2
      · obtain ⟨hlo, hhi⟩ : -(m : ℤ) < A ∧ A < 2 * m := by omega
        have : -1 < t - 2 * k := by nlinarith
        have : t - 2 * (k : ℤ) < 1 := by nlinarith
        obtain rfl : t = 2 * k := by omega
        rw [hk]; right; refine ⟨by omega, ?_, ?_⟩ <;> linarith
      · obtain ⟨hlo, hhi⟩ : -(2 * m : ℤ) < A ∧ A < m := by omega
        have : 0 < t - 2 * k := by nlinarith
        have : t - 2 * (k : ℤ) < 2 := by nlinarith
        obtain rfl : t = 2 * k + 1 := by omega
        rw [hk]; left; refine ⟨by omega, ?_, ?_⟩ <;> linarith
  have h3 : 3 < m := by omega
  obtain ⟨i, hi, hi'⟩ : ∃ i, 2 ^ (i + 1) < m ∧ m ≤ 2 ^ (i + 2) := by
    obtain ⟨j, hj⟩ : ∃ j, Nat.log 2 (m - 1) = j + 1 :=
      ⟨Nat.log 2 (m - 1) - 1, by
        have := Nat.log_pos one_lt_two (show 2 ≤ m - 1 by omega); omega⟩
    refine ⟨j, ?_, ?_⟩
    · have := Nat.pow_log_le_self 2 (show m - 1 ≠ 0 by omega); rw [hj] at this; omega
    · have := Nat.lt_pow_succ_log_self one_lt_two (m - 1); rw [hj] at this
      exact Nat.le_of_pred_lt (by simpa using this)
  have hi'' : (m : ℤ) ≤ 2 * 2 ^ (i + 1) := by
    rw [← pow_succ']; exact_mod_cast hi'
  have hp : (0 : ℤ) < 2 ^ (i + 1) := pow_pos two_pos _
  have hy4 : -4 < y ∧ y < 4 := by
    rcases key i hi with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;>
      exact ⟨by nlinarith, by nlinarith⟩
  have hdvd : (8 * m : ℤ) ∣ (b : ℤ) * b - 1 := by
    obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd.1 hb.symm)
    exact ⟨c, by push_cast at hc; linarith⟩
  obtain ⟨c, hc⟩ := hdvd
  have hy2 : y % 2 = 1 := by omega
  obtain rfl | rfl | rfl | rfl : y = -3 ∨ y = -1 ∨ y = 1 ∨ y = 3 := by omega
  · exfalso; omega
  · exfalso
    obtain ⟨M, hM⟩ : ∃ M : ℤ, (m : ℤ) * (m - 1) = 2 * M := by
      obtain ⟨M, hM⟩ := Int.even_mul_pred_self (m : ℤ)
      exact ⟨M, by linarith⟩
    have hd : (m : ℤ) * (9 * c) + 1 = M := by
      have h9 : 9 * ((b : ℤ) * b) = (2 * m - 1) * (2 * m - 1) := by
        rw [show (2 * (m : ℤ) - 1) = 3 * b by linarith]; ring
      nlinarith
    have hd' : (m : ℤ) ∣ 1 * 2 := ⟨(m : ℤ) - 1 - 18 * c, by linarith⟩
    have := Int.le_of_dvd (by norm_num) hd'
    omega
  · exfalso
    obtain ⟨M, hM⟩ : ∃ M : ℤ, (m : ℤ) * (m + 1) = 2 * M := by
      obtain ⟨M, hM⟩ := Int.even_mul_succ_self (m : ℤ)
      exact ⟨M, by linarith⟩
    have hd : (m : ℤ) * (9 * c) + 1 = M := by
      have h9 : 9 * ((b : ℤ) * b) = (2 * m + 1) * (2 * m + 1) := by
        rw [show (2 * (m : ℤ) + 1) = 3 * b by linarith]; ring
      nlinarith
    have hd' : (m : ℤ) ∣ 1 * 2 := ⟨(m : ℤ) + 1 - 18 * c, by linarith⟩
    have := Int.le_of_dvd (by norm_num) hd'
    omega
  · obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, m = 3 * Q := ⟨m / 3, by omega⟩
    have hbQ : b = 2 * Q + 1 := by omega
    subst hbQ hQ
    have h6 : (Q + 1) % 6 = 0 := by
      have : (Q : ℤ) * (Q + 1) = Q * (6 * c) := by
        push_cast at hc; linarith
      have := mul_left_cancel₀ (show (Q : ℤ) ≠ 0 by omega) this
      omega
    by_cases hQ5 : Q = 5
    · omega
    exfalso
    obtain ⟨s, rfl⟩ : ∃ s, Q = 6 * s + 5 := ⟨Q / 6, by omega⟩
    have hs0 : 0 < s := by omega
    have hcop : (5 * (6 * s + 5) + 6).Coprime (2 * (2 * (3 * (6 * s + 5)))) := by
      have h2 : (5 * (6 * s + 5) + 6).Coprime 2 := by
        rw [Nat.coprime_two_right, Nat.odd_iff]; omega
      refine h2.mul_right (h2.mul_right (Nat.Coprime.mul_right ?_ ?_))
      · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]; omega
      · rw [Nat.coprime_mul_right_add_left 6 (6 * s + 5) 5]
        have h2' : Nat.Coprime 2 (6 * s + 5) := by
          rw [Nat.coprime_two_left, Nat.odd_iff]; omega
        have h3' : Nat.Coprime 3 (6 * s + 5) := by
          rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]; omega
        exact h2'.mul_left h3'
    have h1 : sgn (2 * (3 * (6 * s + 5))) ((5 * (6 * s + 5) + 6 : ℕ) : ℤ) = 1 := by
      refine sgn_eq_one 0 ?_ ?_ <;> push_cast <;> omega
    have h2 : sgn (2 * (3 * (6 * s + 5)))
        (((5 * (6 * s + 5) + 6 : ℕ) : ℤ) * ((2 * (6 * s + 5) + 1 : ℕ) : ℤ)) = -1 := by
      refine sgn_eq_neg_one (5 * (s : ℤ) + 5) ?_ ?_ <;> push_cast <;> nlinarith
    have h3 := hs _ hcop
    rw [h1] at h3; rw [h2] at h3; norm_num at h3

/-- The case `n = 2m`, `m` even, `b ≡ 1 (mod 4)`, `b² ≡ 1 (mod 2n)`. -/
theorem eq_of_sameSign_two_mul_even_one (hm : m % 2 = 0) (hm₀ : m ≠ 0) (hbn : b < 2 * m)
    (hb4 : b % 4 = 1) (hb : b * b ≡ 1 [MOD 4 * m]) (hs : SameSign (2 * m) b) :
    b = 1 ∨ (m = 6 ∧ b = 5) := by
  obtain ⟨q, hq⟩ : ∃ q : ℤ, (b : ℤ) = 4 * q + 1 := ⟨(b / 4 : ℕ), by omega⟩
  have hshift : ∀ h : ℕ, h.Coprime (2 * (2 * m)) → (h + m).Coprime (2 * (2 * m)) := by
    intro h hh
    have hodd : h.Coprime 2 := hh.coprime_mul_right_right
    have hm' : h.Coprime m := (hh.coprime_mul_left_right).coprime_mul_left_right
    have h2 : (h + m).Coprime 2 := by
      rw [Nat.coprime_two_right, Nat.odd_iff] at hodd ⊢; omega
    exact h2.mul_right (h2.mul_right (by rwa [Nat.coprime_add_self_left]))
  have hbm : b < m := by
    have h1 := hs (m + 1) (by
      have := hshift 1 (Nat.coprime_one_left _); rwa [add_comm] at this)
    have h2 : sgn (2 * m) ((m + 1 : ℕ) : ℤ) = 1 := by
      refine sgn_eq_one 0 ?_ ?_ <;> push_cast <;> omega
    rw [h2] at h1
    by_contra hge
    have hmb : (m : ℤ) < b := by omega
    have hbn' : (b : ℤ) < 2 * m := by omega
    have h3 : sgn (2 * m) (((m + 1 : ℕ) : ℤ) * b) = -1 := by
      refine sgn_eq_neg_one q ?_ ?_ <;> push_cast <;> rw [hq] at hmb hbn' ⊢ <;> linarith
    omega
  by_cases hb1 : b = 1
  · exact .inl hb1
  right
  obtain ⟨g, hg⟩ : ∃ g, Nat.gcd (b - 1) (4 * m) = g := ⟨_, rfl⟩
  have hg0 : 0 < g := hg ▸ Nat.gcd_pos_of_pos_right _ (by omega)
  obtain ⟨c, N, hcop, hc, hN⟩ := Nat.exists_coprime (b - 1) (4 * m)
  rw [hg] at hc hN
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN; omega
  -- every unit residue modulo `N` occurs as a shift
  have main : ∀ u : ℕ, u.Coprime N → 4 * u < N ∨ 3 * N < 4 * u ∨ N ≤ u := by
    intro u hu
    by_contra hcon
    have : NeZero N := ⟨hN0⟩
    have : NeZero (4 * m) := ⟨by omega⟩
    obtain ⟨H, hH⟩ := ZMod.unitsMap_surjective (show N ∣ 4 * m from ⟨g, hN⟩)
      (ZMod.unitOfCoprime u hu * (ZMod.unitOfCoprime c hcop)⁻¹)
    obtain ⟨h, hh, hlt, hval⟩ : ∃ h : ℕ, h.Coprime (4 * m) ∧ h < 4 * m ∧ (h : ZMod N) * c = u := by
      refine ⟨(H : ZMod (4 * m)).val, ZMod.val_coe_unit_coprime H, ZMod.val_lt _, ?_⟩
      have := congrArg (fun x : (ZMod N)ˣ => (x : ZMod N) * c) hH
      simp only [ZMod.unitsMap_val, ZMod.cast_eq_val, Units.val_mul,
        ZMod.coe_unitOfCoprime] at this
      rw [this, mul_assoc]
      rw [show (c : ZMod N) = ((ZMod.unitOfCoprime c hcop : (ZMod N)ˣ) : ZMod N) from rfl,
        Units.inv_mul, mul_one]
    have hmod : h * c ≡ u [MOD N] := by
      rw [← ZMod.natCast_eq_natCast_iff]; push_cast; exact hval
    obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.1 hmod.symm
    -- `h * b` is `h + D` modulo `4m`, with `D` at least a quarter period away from `0`
    obtain ⟨D, hDlo, hDhi, s, hs'⟩ : ∃ D : ℤ, (m : ℤ) ≤ D ∧ D ≤ 3 * m ∧
        ∃ s : ℤ, (h : ℤ) * b = h + D + 4 * m * s := by
      refine ⟨(u : ℤ) * g, ?_, ?_, t, ?_⟩
      · have : N * g ≤ 4 * u * g := Nat.mul_le_mul_right g (by omega)
        have h1 : ((N * g : ℕ) : ℤ) ≤ ((4 * u * g : ℕ) : ℤ) := by exact_mod_cast this
        rw [← hN] at h1; push_cast at h1; linarith
      · have : 4 * u * g ≤ 3 * N * g := Nat.mul_le_mul_right g (by omega)
        have h1 : ((4 * u * g : ℕ) : ℤ) ≤ ((3 * (N * g) : ℕ) : ℤ) := by
          rw [← mul_assoc]; exact_mod_cast this
        rw [← hN] at h1; push_cast at h1; linarith
      · have hc' : (b : ℤ) = (c : ℤ) * g + 1 := by
          have : b = c * g + 1 := by omega
          exact_mod_cast this
        have hN' : (4 * m : ℤ) = (N : ℤ) * g := by exact_mod_cast hN
        push_cast at ht
        rw [hc', hN']; linear_combination (g : ℤ) * ht
    have hh' : h.Coprime (2 * (2 * m)) := by rwa [← mul_assoc]
    have e1 := hs h hh'
    have e2 := hs (h + m) (hshift h hh')
    obtain ⟨r, hr, hr0, hr1⟩ : ∃ r : ℤ, r = h ∧ 0 ≤ r ∧ r < 4 * m := ⟨h, rfl, by omega, by omega⟩
    have hodd : r % 2 = 1 := by
      have : h.Coprime 2 := hh.coprime_dvd_right ⟨2 * m, by ring⟩
      rw [Nat.coprime_two_right, Nat.odd_iff] at this; omega
    have hDodd : (r + D) % 2 = 1 := by
      have h1 : ((h : ℤ) * b) % 2 = 1 := by
        rw [Int.mul_emod, ← hr, hodd, show (b : ℤ) % 2 = 1 by omega]; rfl
      rw [hs', ← hr, show (r + D + 4 * m * s) = r + D + 2 * (2 * m * s) by ring,
        Int.add_mul_emod_self_left] at h1
      exact h1
    have e1' : sgn (2 * m) r = sgn (2 * m) (r + D) := by
      rw [hr, e1, hs', show (4 : ℤ) * m * s = 2 * ((2 * m : ℕ) : ℤ) * s by push_cast; ring,
        sgn_add_mul]
    have e2' : sgn (2 * m) (r + m) = sgn (2 * m) (r + m + D) := by
      have : (((h + m : ℕ) : ℤ)) * b = r + m + D + 4 * m * (s + q) := by
        push_cast; rw [hr, add_mul, hs', hq]; ring
      rw [this] at e2; push_cast at e2; rw [← hr] at e2
      rw [e2, show (4 : ℤ) * m * (s + q) = 2 * ((2 * m : ℕ) : ℤ) * (s + q) by push_cast; ring,
        sgn_add_mul]
    have P : ∀ {x : ℤ} (t : ℤ), 4 * m * t < x → x < 4 * m * t + 2 * m → sgn (2 * m) x = 1 :=
      fun t h1 h2 => sgn_eq_one t (by push_cast; linarith) (by push_cast; linarith)
    have Q : ∀ {x : ℤ} (t : ℤ), 4 * m * t + 2 * m < x → x < 4 * m * t + 4 * m →
        sgn (2 * m) x = -1 :=
      fun t h1 h2 => sgn_eq_neg_one t (by push_cast; linarith) (by push_cast; linarith)
    have hne : ∀ k : ℤ, r + D ≠ k * m ∧ r ≠ k * m := by
      intro k; constructor <;> intro hk
      · rw [hk, Int.mul_emod, show (m : ℤ) % 2 = 0 by omega] at hDodd; simp at hDodd
      · rw [hk, Int.mul_emod, show (m : ℤ) % 2 = 0 by omega] at hodd; simp at hodd
    have := (hne 1).1; have := (hne 2).1; have := (hne 3).1; have := (hne 4).1
    have := (hne 5).1; have := (hne 6).1; have := (hne 7).1; have := (hne 1).2
    have := (hne 2).2; have := (hne 3).2; have := (hne 0).2
    -- compare the signs quarter by quarter
    have eps : ∀ x : ℤ, 0 < x → x < 8 * m → x ≠ 2 * m → x ≠ 4 * m → x ≠ 6 * m →
        sgn (2 * m) x = if x < 2 * m ∨ (4 * m < x ∧ x < 6 * m) then 1 else -1 := by
      intro x h0 h8 h2 h4 h6
      split_ifs with hx
      · rcases hx with hx | hx
        · exact P 0 (by omega) (by omega)
        · exact P 1 (by omega) (by omega)
      · rcases lt_or_ge x (4 * m : ℤ) with hx' | hx'
        · exact Q 0 (by omega) (by omega)
        · exact Q 1 (by omega) (by omega)
    rw [eps r (by omega) (by omega) (by omega) (by omega) (by omega),
      eps (r + D) (by omega) (by omega) (by omega) (by omega) (by omega)] at e1'
    rw [eps (r + m) (by omega) (by omega) (by omega) (by omega) (by omega),
      eps (r + m + D) (by omega) (by omega) (by omega) (by omega) (by omega)] at e2'
    split_ifs at e1' e2' <;> omega
  have hN6 : N = 1 ∨ N = 6 := by
    by_contra hcon
    rcases Nat.mod_two_eq_zero_or_one N with hpar | hpar
    · rcases Nat.lt_or_ge N 3 with hlt | hge
      · have := main 1 (Nat.coprime_one_left _); omega
      · rcases (show N % 4 = 0 ∨ N % 4 = 2 by omega) with h4 | h4
        · have hu : (N / 2 - 1).Coprime N := by
            have h2 : (N / 2 - 1).Coprime 2 := by
              rw [Nat.coprime_two_right, Nat.odd_iff]; omega
            have h' : (N / 2 - 1).Coprime (N / 2) := Nat.coprime_self_sub_left (by omega) |>.2
              (Nat.coprime_one_left _)
            have := h2.mul_right h'
            rwa [show 2 * (N / 2) = N by omega] at this
          have := main _ hu; omega
        · have hu : (N / 2 - 2).Coprime N := by
            have h2 : (N / 2 - 2).Coprime 2 := by
              rw [Nat.coprime_two_right, Nat.odd_iff]; omega
            have h' : (N / 2 - 2).Coprime (N / 2) := Nat.coprime_self_sub_left (by omega) |>.2
              (by rw [Nat.coprime_two_left, Nat.odd_iff]; omega)
            have := h2.mul_right h'
            rwa [show 2 * (N / 2) = N by omega] at this
          have := main _ hu; omega
    · have hu : ((N - 1) / 2).Coprime N := by
        obtain ⟨k, rfl⟩ : ∃ k, N = 2 * k + 1 := ⟨N / 2, by omega⟩
        simp
      have := main _ hu; omega
  rcases hN6 with rfl | rfl
  · exfalso
    have : c * g < 4 * m := by omega
    have : g ≤ c * g := Nat.le_mul_of_pos_left _ (by
      rcases Nat.eq_zero_or_pos c with rfl | hc0
      · simp at hc; omega
      · exact hc0)
    omega
  · obtain ⟨M, hM, hgM⟩ : ∃ M, m = 3 * M ∧ g = 2 * M := ⟨g / 2, by omega, by omega⟩
    subst hgM; subst hM
    have hc1 : c = 1 := by
      rcases c with _ | _ | c
      · simp at hc; omega
      · rfl
      · exfalso
        have : 2 * (2 * M) ≤ (c + 1 + 1) * (2 * M) := Nat.mul_le_mul_right _ (by omega)
        omega
    subst hc1
    obtain rfl : b = 2 * M + 1 := by omega
    have hM3 : M % 6 = 2 := by
      obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.1 hb.symm
      push_cast at hk
      have : (M : ℤ) * (M + 1) = M * (3 * k) := by linarith
      have := mul_left_cancel₀ (show (M : ℤ) ≠ 0 by omega) this
      omega
    by_cases hM2 : M = 2
    · omega
    exfalso
    obtain ⟨s, rfl⟩ : ∃ s, M = 6 * s + 2 := ⟨M / 6, by omega⟩
    have hcop : (7 * (6 * s + 2) + 3).Coprime (2 * (2 * (3 * (6 * s + 2)))) := by
      have h2 : (7 * (6 * s + 2) + 3).Coprime 2 := by
        rw [Nat.coprime_two_right, Nat.odd_iff]; omega
      refine h2.mul_right (h2.mul_right (Nat.Coprime.mul_right ?_ ?_))
      · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]; omega
      · rw [Nat.coprime_mul_right_add_left 3 (6 * s + 2) 7,
          Nat.Prime.coprime_iff_not_dvd Nat.prime_three]; omega
    have hs0 : (0 : ℤ) < s := by omega
    have h1 : sgn (2 * (3 * (6 * s + 2))) ((7 * (6 * s + 2) + 3 : ℕ) : ℤ) = -1 := by
      refine sgn_eq_neg_one 0 ?_ ?_ <;> push_cast <;> omega
    have h2 : sgn (2 * (3 * (6 * s + 2)))
        (((7 * (6 * s + 2) + 3 : ℕ) : ℤ) * ((2 * (6 * s + 2) + 1 : ℕ) : ℤ)) = 1 := by
      refine sgn_eq_one (7 * (s : ℤ) + 3) ?_ ?_ <;> push_cast <;> nlinarith
    have h3 := hs _ hcop
    rw [h1] at h3; rw [h2] at h3; norm_num at h3

/-- Replacing `b` by `2m - b` keeps the sign pattern. -/
theorem sameSign_two_mul_sub (hbn : b < 2 * m) (hb2 : b % 2 = 1) (hs : SameSign (2 * m) b) :
    SameSign (2 * m) (2 * m - b) := by
  intro h hh
  have hhodd : h % 2 = 1 := by
    have : h.Coprime 2 := hh.coprime_mul_right_right
    rwa [Nat.coprime_two_right, Nat.odd_iff] at this
  obtain ⟨k, hk⟩ : ∃ k, h = 2 * k + 1 := ⟨h / 2, by omega⟩
  rw [hs h hh, Nat.cast_sub hbn.le]
  obtain ⟨x, hx⟩ : ∃ x : ℤ, (h : ℤ) * b = x := ⟨_, rfl⟩
  have hx2 : x % 2 = 1 := by
    rw [← hx, Int.mul_emod, show (h : ℤ) % 2 = 1 by omega, show (b : ℤ) % 2 = 1 by omega]; rfl
  rw [show (h : ℤ) * ((2 * m : ℕ) - (b : ℤ)) = 2 * m - x + 4 * m * k by
    rw [← hx, hk]; push_cast; ring, hx]
  obtain ⟨r, t, hr₀, hr₁, rfl⟩ : ∃ r t : ℤ, 0 ≤ r ∧ r < 4 * m ∧ x = r + 4 * m * t :=
    ⟨x % (4 * m), x / (4 * m), Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega),
      (Int.emod_add_mul_ediv _ _).symm⟩
  have hne : r ≠ 0 ∧ r ≠ 2 * m := by
    rw [show r + 4 * (m : ℤ) * t = r + 2 * (2 * m * t) by ring,
      Int.add_mul_emod_self_left] at hx2
    omega
  rcases lt_or_ge r (2 * m : ℤ) with h' | h'
  · rw [sgn_eq_one (n := 2 * m) t (by push_cast; linarith [show 0 < r by omega])
        (by push_cast; linarith),
      sgn_eq_one (n := 2 * m) (k - t) (by push_cast; linarith)
        (by push_cast; linarith [show 0 < r by omega])]
  · have : 2 * (m : ℤ) < r := by omega
    rw [sgn_eq_neg_one (n := 2 * m) t (by push_cast; linarith) (by push_cast; linarith),
      sgn_eq_neg_one (n := 2 * m) (k - t - 1) (by push_cast; linarith)
        (by push_cast; linarith)]

end Double

/-- The numbers `0 < b < n` with `b² ≡ 1 (mod 4n)` and the sign pattern of `1`. -/
theorem eq_of_sameSign {b : ℕ} (hb₀ : 0 < b) (hbn : b < n) (hb : b * b ≡ 1 [MOD 4 * n])
    (hs : SameSign n b) :
    b = 1 ∨ (n % 4 = 2 ∧ b + 1 = n) ∨ (n = 12 ∧ b = 7) ∨ (n = 30 ∧ (b = 11 ∨ b = 19)) := by
  have hn : n ≠ 0 := by omega
  obtain ⟨hodd, -⟩ := odd_and_coprime_of_sq_modEq_one hb
  rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
  swap
  · exact .inl (eq_one_of_sameSign_odd hpar hb₀ hbn hodd hs)
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have hb8 : b * b ≡ 1 [MOD 8 * m] := by rwa [show 8 * m = 4 * (2 * m) by ring]
  have hb' : (2 * m - b) * (2 * m - b) ≡ 1 [MOD 4 * m] := by
    refine (Nat.modEq_iff_dvd.2 ?_)
    obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.1 (hb8.of_dvd ⟨2, by ring⟩ : b * b ≡ 1 [MOD 4 * m])
    refine ⟨k - m + b, ?_⟩
    push_cast [Nat.cast_sub hbn.le] at hk ⊢; linear_combination hk
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · rcases (show b % 4 = 1 ∨ b % 4 = 3 by omega) with h4 | h4
    · rcases eq_of_sameSign_two_mul_even_one hm (by omega) hbn h4
        (hb8.of_dvd ⟨2, by ring⟩) hs with h | ⟨rfl, rfl⟩
      · exact .inl h
      · exact absurd hb8 (by decide)
    · rcases eq_of_sameSign_two_mul_even_one hm (by omega) (show 2 * m - b < 2 * m by omega)
        (by omega) hb' (sameSign_two_mul_sub hbn hodd hs) with h | ⟨rfl, h⟩
      · exfalso
        obtain rfl : b = 2 * m - 1 := by omega
        obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.1 hb8
        push_cast [Nat.cast_sub (show 1 ≤ 2 * m by omega)] at hk
        have : (m : ℤ) * (1 - m) = m * (2 * k) := by linarith
        have := mul_left_cancel₀ (show (m : ℤ) ≠ 0 by omega) this
        omega
      · exact .inr (.inr (.inl (by omega)))
  · rcases (show b % 4 = 1 ∨ b % 4 = 3 by omega) with h4 | h4
    · by_cases hm1 : m = 1
      · omega
      rcases eq_of_sameSign_two_mul_odd_one hm (by omega) hbn h4 hs with h | h
      · exact .inl h
      · exact .inr (.inl (by omega))
    · rcases lt_trichotomy b m with h | rfl | h
      · obtain ⟨rfl, rfl⟩ := eq_of_sameSign_two_mul_odd_three hm h h4 hb8 hs
        exact .inr (.inr (.inr (by omega)))
      · exfalso
        obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.1 hb8
        push_cast at hk
        have hd : (b : ℤ) ∣ 1 := ⟨8 * k + b, by linear_combination hk⟩
        have := Int.le_of_dvd one_pos hd
        omega
      · have hb'' : (2 * m - b) * (2 * m - b) ≡ 1 [MOD 8 * m] := by
          refine Nat.modEq_iff_dvd.2 ?_
          obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.1 hb8
          obtain ⟨j, hj⟩ : ∃ j : ℤ, (b : ℤ) - m = 2 * j := ⟨((b : ℤ) - m) / 2, by omega⟩
          refine ⟨k + j, ?_⟩
          push_cast [Nat.cast_sub hbn.le] at hk ⊢
          linear_combination hk + 4 * (m : ℤ) * hj
        obtain ⟨rfl, hb11⟩ := eq_of_sameSign_two_mul_odd_three hm (by omega) (by omega) hb''
          (sameSign_two_mul_sub hbn hodd hs)
        exact .inr (.inr (.inr (by omega)))

end ModularInvariant.SlTwo

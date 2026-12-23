import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Squarefree

/-!
# The first Fourier weight dominates

For odd `b` the weights `cos x / (2 sin² x)`, `x = π κ / (2 b)`, at the odd numbers `κ < b` fall off
like `κ⁻²`. So the first exceeds twice the sum of the others, and, when `D ∣ b ∣ D²`, it exceeds
the sum of `κ` times the weight over those `κ ≠ 1` with `κ² ≡ 1` modulo `D`.

## Main results

* `Canon.AlternatingGaussSum.two_mul_sum_weight_lt`
* `Canon.AlternatingGaussSum.sum_mul_weight_lt`
-/

noncomputable section

open Finset Real

namespace Canon.AlternatingGaussSum

/-- The modulus of the Fourier coefficient at `κ / 2`. -/
def weight (b κ : ℕ) : ℝ := cos (π * κ / (2 * b)) / (2 * sin (π * κ / (2 * b)) ^ 2)

/-- The odd numbers below `b`. -/
def oddBelow (b : ℕ) : Finset ℕ := (range b).filter fun κ => Odd κ

theorem mem_oddBelow {b κ : ℕ} : κ ∈ oddBelow b ↔ κ < b ∧ Odd κ := by simp [oddBelow]

theorem one_mem_oddBelow {b : ℕ} (hb : 1 < b) : 1 ∈ oddBelow b := mem_oddBelow.2 ⟨hb, odd_one⟩

theorem three_le_of_mem_erase {b κ : ℕ} (h : κ ∈ (oddBelow b).erase 1) :
    3 ≤ κ ∧ κ < b ∧ Odd κ := by
  obtain ⟨hne, hκ⟩ := mem_erase.1 h
  obtain ⟨hκb, hodd⟩ := mem_oddBelow.1 hκ
  obtain ⟨j, rfl⟩ := hodd
  exact ⟨by omega, hκb, j, rfl⟩

theorem sq_mul_cos_le_sin_sq {y : ℝ} (h0 : 0 < y) (h1 : y ≤ π / 2) :
    y ^ 2 * cos y ≤ sin y ^ 2 := by
  have h4 : y ^ 2 ≤ 4 := by nlinarith [pi_le_four]
  have hs : sin y ^ 2 = 4 * sin (y / 2) ^ 2 * (1 - sin (y / 2) ^ 2) := by
    rw [← cos_sq', show y = 2 * (y / 2) by ring, sin_two_mul]
    ring_nf
  have hc : cos y = 1 - 2 * sin (y / 2) ^ 2 := by
    have h : cos (2 * (y / 2)) = 1 - 2 * sin (y / 2) ^ 2 := by
      rw [cos_two_mul, cos_sq']; ring
    rwa [show 2 * (y / 2) = y by ring] at h
  set s := sin (y / 2) with hsdef
  have hlo : y / 2 * (1 - y ^ 2 / 24) ≤ s := by
    have := sin_gt_sub_cube (half_pos h0)
    rw [hsdef]
    linarith
  have hhi : s ≤ y / 2 := sin_le (half_pos h0).le
  have hs0 : 0 ≤ y / 2 * (1 - y ^ 2 / 24) := mul_nonneg (by linarith) (by linarith)
  have hu0 : y ^ 2 / 4 * (1 - y ^ 2 / 12) ≤ s ^ 2 := by
    have h := pow_le_pow_left₀ hs0 hlo 2
    nlinarith [sq_nonneg (y ^ 2)]
  have hu1 : s ^ 2 ≤ y ^ 2 / 4 := by nlinarith [pow_le_pow_left₀ (hs0.trans hlo) hhi 2]
  rw [hs, hc]
  have hy2 := sq_nonneg y
  nlinarith [mul_le_mul_of_nonneg_left hu0 (show (0 : ℝ) ≤ 4 + 2 * y ^ 2 by positivity),
    mul_le_mul_of_nonneg_left hu1 (sq_nonneg s), mul_le_mul_of_nonneg_left hu1 hy2,
    mul_nonneg (pow_nonneg hy2 2) (sub_nonneg.2 h4)]

variable {b κ : ℕ}

theorem weight_nonneg (hκ : κ < b) : 0 ≤ weight b κ := by
  have hb : (0 : ℝ) < b := Nat.cast_pos.2 (by omega)
  refine div_nonneg (cos_nonneg_of_mem_Icc ⟨?_, ?_⟩) (by positivity)
  · linarith [show (0 : ℝ) ≤ π * κ / (2 * b) by positivity, pi_pos]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [pi_pos, (Nat.cast_le (α := ℝ)).2 hκ.le]

theorem weight_le (hb : 5 ≤ b) (h0 : 0 < κ) (hκ : κ < b) :
    weight b κ ≤ weight b 1 / (0.95 * (κ : ℝ) ^ 2) := by
  have hb' : (5 : ℝ) ≤ b := Nat.ofNat_le_cast.2 hb
  have hκ' : (1 : ℝ) ≤ κ := Nat.one_le_cast.2 h0
  set x := π / (2 * b) with hx
  have hx0 : 0 < x := by positivity
  have e1 : π * (κ : ℕ) / (2 * b) = κ * x := by rw [hx]; ring
  have hy : (κ : ℝ) * x ≤ π / 2 := by
    rw [← e1, div_le_iff₀ (by positivity)]
    nlinarith [pi_pos, (Nat.cast_le (α := ℝ)).2 hκ.le]
  have hy0 : 0 < (κ : ℝ) * x := by positivity
  have hx1 : x ≤ 0.315 := by
    rw [hx, div_le_iff₀ (by positivity)]
    nlinarith [pi_lt_d2]
  have hsin : 0 < sin ((κ : ℝ) * x) := sin_pos_of_pos_of_lt_pi hy0 (by linarith [pi_pos])
  have hsin1 : 0 < sin x := sin_pos_of_pos_of_lt_pi hx0 (by linarith [pi_gt_three])
  have h1 : cos ((κ : ℝ) * x) / (2 * sin ((κ : ℝ) * x) ^ 2) ≤ 1 / (2 * ((κ : ℝ) * x) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_mul_cos_le_sin_sq hy0 hy]
  have h2 : 0.95 / (2 * x ^ 2) ≤ cos x / (2 * sin x ^ 2) := by
    have hc : 0.95 ≤ cos x := by nlinarith [one_sub_sq_div_two_le_cos (x := x)]
    exact div_le_div₀ (by linarith) hc (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hsin1.le (sin_le hx0.le) 2) two_pos.le)
  rw [weight, weight, e1, Nat.cast_one, mul_one, ← hx]
  refine h1.trans ?_
  rw [le_div_iff₀ (by positivity)]
  refine le_of_eq_of_le ?_ h2
  field_simp

theorem weight_one_pos (hb : 3 ≤ b) : 0 < weight b 1 := by
  have hb' : (3 : ℝ) ≤ b := Nat.ofNat_le_cast.2 hb
  have hx : π * (1 : ℕ) / (2 * b) < π / 2 := by
    rw [Nat.cast_one, mul_one, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [pi_pos]
  have h0 : 0 < π * (1 : ℕ) / (2 * b) := by rw [Nat.cast_one]; positivity
  exact div_pos (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hx⟩)
    (mul_pos two_pos (pow_pos (sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])) 2))

theorem sum_inv_sq_le : ∀ n : ℕ,
    ∑ j ∈ range n, (1 : ℝ) / (2 * (j : ℝ) + 3) ^ 2 ≤ 1 / 4 - 1 / (4 * ((n : ℝ) + 1))
  | 0 => by simp
  | n + 1 => by
    rw [sum_range_succ]
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have : (1 : ℝ) / (2 * (n : ℝ) + 3) ^ 2 ≤
        1 / (4 * ((n : ℝ) + 1)) - 1 / (4 * ((n : ℝ) + 1 + 1)) := by
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast
    linarith [sum_inv_sq_le n]

/-- The first weight exceeds twice the sum of the others. -/
theorem two_mul_sum_weight_lt (hb : 3 ≤ b) (hodd : Odd b) :
    2 * ∑ κ ∈ (oddBelow b).erase 1, weight b κ < weight b 1 := by
  rcases (show b = 3 ∨ 5 ≤ b by obtain ⟨j, rfl⟩ := hodd; omega) with rfl | hb5
  · rw [show (oddBelow 3).erase 1 = ∅ by decide, sum_empty, mul_zero]
    exact weight_one_pos le_rfl
  have hsum : ∑ κ ∈ (oddBelow b).erase 1, (1 : ℝ) / (κ : ℝ) ^ 2 ≤ 1 / 4 := by
    refine (sum_le_sum_of_subset_of_nonneg (t := (range b).image fun j => 2 * j + 3)
      (fun κ hκ => ?_) fun _ _ _ => by positivity).trans ?_
    · obtain ⟨h3, hκb, j, rfl⟩ := three_le_of_mem_erase hκ
      exact mem_image.2 ⟨j - 1, mem_range.2 (by omega), by omega⟩
    · rw [sum_image fun i _ j _ h => by simpa using h]
      push_cast
      linarith [sum_inv_sq_le b, show (0 : ℝ) ≤ 1 / (4 * ((b : ℝ) + 1)) by positivity]
  have hw := weight_one_pos hb
  calc 2 * ∑ κ ∈ (oddBelow b).erase 1, weight b κ
      ≤ 2 * ∑ κ ∈ (oddBelow b).erase 1, weight b 1 / 0.95 * (1 / (κ : ℝ) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun κ hκ => ?_) two_pos.le
        obtain ⟨h3, hκb, -⟩ := three_le_of_mem_erase hκ
        exact (weight_le hb5 (by omega) hκb).trans_eq (by field_simp)
    _ ≤ 2 * (weight b 1 / 0.95 * (1 / 4)) := by
        rw [← mul_sum]
        gcongr
    _ < weight b 1 := by
        rw [show (0.95 : ℝ) = 19 / 20 by norm_num]
        linarith

theorem three_mul_four_pow_le {D : ℕ} (hD : Odd D) :
    3 * 4 ^ D.primeFactors.card ≤ 4 * D := by
  have hp : ∀ p ∈ D.primeFactors, p ≠ 3 → 4 ≤ p := fun p hp h3 => by
    have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
    have h := hD.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    rcases h with ⟨j, rfl⟩
    omega
  refine le_trans ?_ (Nat.mul_le_mul_left 4
    (Nat.le_of_dvd hD.pos (Nat.prod_primeFactors_dvd D)))
  by_cases h : 3 ∈ D.primeFactors
  · have hle := prod_le_prod' (s := D.primeFactors.erase 3) (f := fun _ => 4) (g := id)
      fun p hp' => hp p (mem_of_mem_erase hp') (ne_of_mem_erase hp')
    rw [prod_const] at hle
    rw [← Nat.succ_pred_eq_of_pos (card_pos.2 ⟨3, h⟩), Nat.pred_eq_sub_one, ← card_erase_of_mem h,
      pow_succ, ← mul_prod_erase _ _ h]
    calc 3 * (4 ^ (D.primeFactors.erase 3).card * 4)
        = 4 * (3 * 4 ^ (D.primeFactors.erase 3).card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 3 hle)
  · have hle := prod_le_prod' (s := D.primeFactors) (f := fun _ => 4) (g := id)
      fun p hp' => hp p hp' fun e => h (e ▸ hp')
    rw [prod_const] at hle
    exact le_trans (Nat.mul_le_mul (show 3 ≤ 4 by norm_num) le_rfl) (Nat.mul_le_mul_left 4 hle)

/-- Square roots of one modulo an odd number are determined by the primes dividing `x - 1`. -/
theorem dvd_sub_of_dvd_sq_sub_one {D : ℕ} (hD : Odd D) {x y : ℤ} (hx : (D : ℤ) ∣ x ^ 2 - 1)
    (hy : (D : ℤ) ∣ y ^ 2 - 1)
    (h : ∀ p ∈ D.primeFactors, ((p : ℤ) ∣ x - 1 ↔ (p : ℤ) ∣ y - 1)) : (D : ℤ) ∣ x - y := by
  have hcop : IsCoprime (D : ℤ) (x + y) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
    have hpi : (p : ℤ) ∣ (Int.gcd (D : ℤ) (x + y) : ℤ) := Int.natCast_dvd_natCast.2 hpdvd
    have hpD : (p : ℤ) ∣ D := hpi.trans (Int.gcd_dvd_left _ _)
    have hpxy : (p : ℤ) ∣ x + y := hpi.trans (Int.gcd_dvd_right _ _)
    have hiff := h p (Nat.mem_primeFactors.2 ⟨hp, Int.natCast_dvd_natCast.1 hpD, hD.pos.ne'⟩)
    have h2 : ¬(p : ℤ) ∣ 2 := fun hd => by
      have := Nat.le_of_dvd two_pos (Int.natCast_dvd_natCast.1 hd)
      have := hp.two_le
      obtain ⟨j, hj⟩ := hD.of_dvd_nat (Int.natCast_dvd_natCast.1 hpD)
      omega
    by_cases hx1 : (p : ℤ) ∣ x - 1
    · have h3 := dvd_sub (dvd_sub hpxy hx1) (hiff.1 hx1)
      rw [show x + y - (x - 1) - (y - 1) = 2 by ring] at h3
      exact h2 h3
    · have hx' : (p : ℤ) ∣ (x - 1) * (x + 1) := by
        rw [show (x - 1) * (x + 1) = x ^ 2 - 1 by ring]
        exact hpD.trans hx
      have hx2 : (p : ℤ) ∣ x + 1 := (hp'.dvd_or_dvd hx').resolve_left hx1
      refine hx1 (hiff.2 ?_)
      rw [show y - 1 = x + y - (x + 1) by ring]
      exact dvd_sub hpxy hx2
  exact hcop.dvd_of_dvd_mul_right (by
    rw [show (x - y) * (x + y) = x ^ 2 - 1 - (y ^ 2 - 1) by ring]; exact dvd_sub hx hy)

theorem sum_inv_le {D : ℕ} (hb : 3 ≤ b) (hodd : Odd b) (hD : D ∣ b) (hbD : b ∣ D ^ 2) :
    ∑ κ ∈ ((oddBelow b).erase 1).filter (fun κ => D ∣ κ ^ 2 - 1), (1 : ℝ) / κ ≤ 0.91 := by
  classical
  have hDodd : Odd D := hodd.of_dvd_nat hD
  have hD3 : 3 ≤ D := by
    rcases hDodd with ⟨j, rfl⟩
    rcases j.eq_zero_or_pos with rfl | hj
    · have := Nat.le_of_dvd one_pos (by simpa using hbD)
      omega
    · omega
  set K := ((oddBelow b).erase 1).filter (fun κ => D ∣ κ ^ 2 - 1)
  have hmem : ∀ κ ∈ K, 3 ≤ κ ∧ κ < b ∧ Odd κ ∧ (D : ℤ) ∣ (κ : ℤ) ^ 2 - 1 := fun κ hκ => by
    obtain ⟨hκ, hd⟩ := mem_filter.1 hκ
    obtain ⟨h1, h2, h3⟩ := three_le_of_mem_erase hκ
    refine ⟨h1, h2, h3, ?_⟩
    have := Int.natCast_dvd_natCast.2 hd
    rwa [Nat.cast_sub (Nat.one_le_pow 2 κ (by omega)), Nat.cast_pow, Nat.cast_one] at this
  set n := D.primeFactors.card
  have hfib : ∀ l : ℕ, (K.filter fun κ => κ / (2 * D) = l).card ≤ 2 ^ n := by
    intro l
    rw [← card_powerset]
    refine card_le_card_of_injOn (fun κ => D.primeFactors.filter fun p => (p : ℤ) ∣ (κ : ℤ) - 1)
      (fun κ _ => mem_powerset.2 (filter_subset _ _)) fun κ hκ κ' hκ' he => ?_
    obtain ⟨hκ, hl⟩ := mem_filter.1 hκ
    obtain ⟨hκ', hl'⟩ := mem_filter.1 hκ'
    obtain ⟨-, -, ho, hd⟩ := hmem κ hκ
    obtain ⟨-, -, ho', hd'⟩ := hmem κ' hκ'
    have hdiff := dvd_sub_of_dvd_sq_sub_one hDodd hd hd' fun p hp => by
      simpa [hp] using Finset.ext_iff.1 he p
    have h2 : (2 : ℤ) ∣ (κ : ℤ) - κ' := by
      obtain ⟨i, rfl⟩ := ho
      obtain ⟨i', rfl⟩ := ho'
      exact ⟨(i : ℤ) - i', by push_cast; ring⟩
    have hcop : IsCoprime (2 : ℤ) D := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      exact (Nat.coprime_two_left.2 hDodd)
    obtain ⟨k, hk⟩ := hcop.mul_dvd h2 hdiff
    have hlo := Nat.div_add_mod κ (2 * D)
    have hlo' := Nat.div_add_mod κ' (2 * D)
    rw [hl] at hlo
    rw [hl'] at hlo'
    have hm := Nat.mod_lt κ (show 2 * D > 0 by omega)
    have hm' := Nat.mod_lt κ' (show 2 * D > 0 by omega)
    have hk1 : k < 1 := by
      by_contra hc
      have := mul_le_mul_of_nonneg_left (not_lt.1 hc) (show (0 : ℤ) ≤ 2 * D by positivity)
      omega
    have hk2 : -1 < k := by
      by_contra hc
      have := mul_le_mul_of_nonneg_left (not_lt.1 hc) (show (0 : ℤ) ≤ 2 * D by positivity)
      omega
    obtain rfl : k = 0 := by omega
    omega
  set g : ℕ → ℝ := fun l => if l = 0 then 1 / √(8 * D) else 1 / (2 * D * l) with hg
  have hD' : (3 : ℝ) ≤ D := Nat.ofNat_le_cast.2 hD3
  have hterm : ∀ κ ∈ K, (1 : ℝ) / κ ≤ g (κ / (2 * D)) ∧ κ / (2 * D) < D / 2 + 1 := by
    intro κ hκ
    obtain ⟨h3, hκb, ho, hd⟩ := hmem κ hκ
    have hκ0 : (0 : ℝ) < κ := Nat.cast_pos.2 (by omega)
    have hbD2 : b ≤ D ^ 2 := Nat.le_of_dvd (by positivity) hbD
    refine ⟨?_, Nat.lt_succ_of_le ?_⟩
    · simp only [hg]
      split_ifs with h
      · refine one_div_le_one_div_of_le (by positivity) (sqrt_le_iff.2 ⟨hκ0.le, ?_⟩)
        have h8 : (8 : ℤ) ∣ (κ : ℤ) ^ 2 - 1 := by
          obtain ⟨i, rfl⟩ := ho
          obtain ⟨t, ht⟩ := Int.even_mul_succ_self (i : ℤ)
          exact ⟨t, by push_cast; linear_combination 4 * ht⟩
        have hcop : IsCoprime (8 : ℤ) D := by
          rw [Int.isCoprime_iff_gcd_eq_one]
          exact (Nat.coprime_two_left.2 hDodd).pow_left 3
        have hpos : (0 : ℤ) < (κ : ℤ) ^ 2 - 1 := by
          have : (3 : ℤ) ≤ κ := mod_cast h3
          nlinarith
        have hle := Int.le_of_dvd hpos (hcop.mul_dvd h8 hd)
        have : (8 : ℝ) * D ≤ (κ : ℝ) ^ 2 - 1 := mod_cast hle
        linarith
      · have hl0 : (0 : ℝ) < (κ / (2 * D) : ℕ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero h)
        refine one_div_le_one_div_of_le (by positivity) ?_
        exact_mod_cast Nat.mul_div_le κ (2 * D)
    · rw [Nat.le_div_iff_mul_le two_pos]
      refine Nat.le_of_mul_le_mul_left ?_ (show 0 < D by omega)
      calc D * (κ / (2 * D) * 2) = 2 * D * (κ / (2 * D)) := by ring
        _ ≤ κ := Nat.mul_div_le κ (2 * D)
        _ ≤ D * D := by rw [← sq]; omega
  have hsum : ∑ κ ∈ K, (1 : ℝ) / κ ≤ ∑ l ∈ range (D / 2 + 1), (2 : ℝ) ^ n * g l := by
    refine (sum_le_sum fun κ hκ => (hterm κ hκ).1).trans ?_
    rw [← sum_fiberwise_of_maps_to (g := fun κ => κ / (2 * D))
      fun κ hκ => mem_range.2 (hterm κ hκ).2]
    refine sum_le_sum fun l _ => ?_
    rw [sum_congr rfl fun κ hκ => by rw [(mem_filter.1 hκ).2], sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by simp only [hg]; split_ifs <;> positivity)
    exact_mod_cast hfib l
  have hharm : ∑ l ∈ range (D / 2), (1 : ℝ) / ((l : ℝ) + 1) ≤ 1 + log (D / 2) := by
    have h := harmonic_le_one_add_log (D / 2)
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Rat.cast_add, Rat.cast_one,
      Nat.cast_add, Nat.cast_one] at h
    simp only [one_div]
    refine h.trans (add_le_add le_rfl (log_le_log (Nat.cast_pos.2 (by omega)) ?_))
    exact Nat.cast_div_le
  set s := √(D : ℝ) with hs
  have hs0 : 0 < s := sqrt_pos.2 (by linarith)
  have hss : s * s = D := mul_self_sqrt (by linarith)
  have hlog : 1 + log ((D : ℝ) / 2) ≤ 2 * s / √5.4 := by
    set E := exp 1 with hE
    have hE0 : 0 < E := exp_pos 1
    have hr : 0 < √(2 * E) := sqrt_pos.2 (by linarith)
    have e : (D : ℝ) / 2 = E * (s / √(2 * E)) ^ 2 := by
      rw [div_pow, hs, sq_sqrt (show (0 : ℝ) ≤ D by linarith),
        sq_sqrt (show 0 ≤ 2 * E by linarith)]
      field_simp
    have h1 := log_le_sub_one_of_pos (div_pos hs0 hr)
    rw [e, log_mul hE0.ne' (by positivity), hE, log_exp, log_pow, ← hE]
    push_cast
    calc 1 + (1 + 2 * log (s / √(2 * E))) ≤ 2 * (s / √(2 * E)) := by linarith
      _ ≤ 2 * s / √5.4 := by
        rw [mul_div_assoc]
        gcongr
        linarith [exp_one_gt_d9]
  have hpow : (2 : ℝ) ^ n ≤ 1.155 * s := by
    have h : (3 : ℝ) * ((2 : ℝ) ^ n) ^ 2 ≤ 4 * (D : ℝ) := by
      rw [← pow_mul, mul_comm n, pow_mul]
      exact_mod_cast three_mul_four_pow_le hDodd
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, sq s, hss]
    linarith
  refine hsum.trans ?_
  have hg0 : g 0 = 1 / (√8 * s) := by simp [hg, hs, sqrt_mul]
  have hg1 : ∀ l : ℕ, g (l + 1) = 1 / (2 * D) * (1 / ((l : ℝ) + 1)) := fun l => by
    simp [hg, mul_comm]
  rw [← mul_sum, sum_range_succ', hg0]
  simp only [hg1, ← mul_sum]
  calc (2 : ℝ) ^ n * (1 / (2 * D) * ∑ l ∈ range (D / 2), 1 / ((l : ℝ) + 1) + 1 / (√8 * s))
      ≤ 1.155 * s * (1 / (2 * D) * (2 * s / √5.4) + 1 / (√8 * s)) := by
        gcongr
        exact hharm.trans hlog
    _ = 1.155 * (1 / √5.4 + 1 / √8) := by
        rw [← hss]
        field_simp
    _ ≤ 1.155 * (1 / 2.32 + 1 / 2.82) := by
        gcongr <;> exact le_sqrt_of_sq_le (by norm_num)
    _ ≤ 0.91 := by norm_num

/-- The first weight exceeds the sum of the others multiplied by their indices, over the square
roots of one. -/
theorem sum_mul_weight_lt {D : ℕ} (hb : 3 ≤ b) (hodd : Odd b) (hD : D ∣ b) (hbD : b ∣ D ^ 2) :
    ∑ κ ∈ ((oddBelow b).erase 1).filter (fun κ => D ∣ κ ^ 2 - 1), (κ : ℝ) * weight b κ <
      weight b 1 := by
  rcases (show b = 3 ∨ 5 ≤ b by obtain ⟨j, rfl⟩ := hodd; omega) with rfl | hb5
  · rw [show (oddBelow 3).erase 1 = ∅ by decide, filter_empty, sum_empty]
    exact weight_one_pos le_rfl
  have hw := weight_one_pos hb
  have h := sum_inv_le hb hodd hD hbD
  calc _ ≤ ∑ κ ∈ ((oddBelow b).erase 1).filter (fun κ => D ∣ κ ^ 2 - 1),
        weight b 1 / 0.95 * (1 / (κ : ℝ)) := by
        refine sum_le_sum fun κ hκ => ?_
        obtain ⟨h3, hκb, -⟩ := three_le_of_mem_erase (mem_filter.1 hκ).1
        refine (mul_le_mul_of_nonneg_left (weight_le hb5 (by omega) hκb)
          κ.cast_nonneg).trans_eq ?_
        have : (κ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        field_simp
    _ ≤ weight b 1 / 0.95 * 0.91 := by
        rw [← mul_sum]
        gcongr
    _ < weight b 1 := by
        rw [show (0.95 : ℝ) = 19 / 20 by norm_num, show (0.91 : ℝ) = 91 / 100 by norm_num]
        linarith

end Canon.AlternatingGaussSum

end

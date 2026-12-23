/-
Quadratic exponential sums of polynomials over a box.
-/
import Canon.Lemmas.WRT.OhtsukiCongruence.GaussSum
import Canon.Lemmas.WRT.OhtsukiCongruence.Inverse
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Exponential sums of integer valued polynomials over a box

For a primitive root of unity `ζ` of prime order `p` and a polynomial of degree `k` with values
`p`-integral on `[0, p)^σ`, the sum over the box of its values against a diagonal quadratic
character, over the product of the Gauss sums, is `(ζ - 1) ^ (-⌊k / 2⌋)` times an element of
`ℤ_(p)[ζ]`.

Route: below the order `p - 1` the character is a series whose coefficients are polynomials, and
a power sum of exponent below `p - 1` is divisible by `p`; polynomials are expanded in products of
binomial coefficients, of which those of index at least `p` vanish on the box.

## Main results

* `CyclotomicAdic.exists_inv_gaussSum`
* `CyclotomicAdic.pow_mul_boxSum_mem`
-/

noncomputable section

open Finset OhtsukiGauss OhtsukiLaplace

namespace CyclotomicAdic

variable {p : ℕ} [hp : Fact p.Prime] {ζ : ℂ}

/-- Power sums of exponent below `p - 1` are multiples of `p`. -/
theorem dvd_sum_range_pow {t : ℕ} (ht : t < p - 1) : (p : ℤ) ∣ ∑ x ∈ range p, (x : ℤ) ^ t := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [show ∑ x ∈ range p, (x : ZMod p) ^ t = ∑ x : ZMod p, x ^ t from
    sum_bij' (fun x _ => (x : ZMod p)) (fun x _ => x.val) (fun x _ => mem_univ _)
      (fun x _ => mem_range.2 x.val_lt) (fun x hx => ZMod.val_natCast_of_lt (mem_range.1 hx))
      (fun x _ => ZMod.natCast_zmod_val x) fun _ _ => rfl]
  exact FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) t (by rwa [ZMod.card])

/-- The sum over residues of a polynomial of degree below `p - 1` with `p`-integral coefficients
is a multiple of `p`. -/
theorem exists_sum_range_eval {Q : Polynomial ℚ} (hQ : ∀ i, IsPIntegral p (Q.coeff i))
    (hdeg : Q.natDegree < p - 1) :
    ∃ r : ℚ, IsPIntegral p r ∧ ∑ x ∈ range p, Q.eval (x : ℚ) = p * r := by
  choose! u hu using fun t (ht : t < p - 1) => dvd_sum_range_pow (p := p) ht
  refine ⟨∑ t ∈ range (p - 1), Q.coeff t * (u t : ℚ),
    isPIntegral_sum _ _ fun t _ => (hQ t).mul (isPIntegral_intCast _), ?_⟩
  simp only [Q.eval_eq_sum_range' hdeg]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [← mul_sum]
  have h := congrArg (fun z : ℤ => (z : ℚ)) (hu t (mem_range.1 ht))
  push_cast at h
  rw [h]; ring

/-- Products of polynomials with `p`-integral coefficients have such coefficients. -/
theorem isPIntegral_coeff_mul {P Q : Polynomial ℚ} (hP : ∀ i, IsPIntegral p (P.coeff i))
    (hQ : ∀ i, IsPIntegral p (Q.coeff i)) (i : ℕ) : IsPIntegral p ((P * Q).coeff i) := by
  rw [Polynomial.coeff_mul]
  exact isPIntegral_sum _ _ fun ij _ => (hP _).mul (hQ _)

/-- A binomial coefficient of index below `p` of a polynomial with `p`-integral coefficients has
`p`-integral coefficients. -/
theorem exists_chooseComp {q : Polynomial ℚ} (hq : ∀ i, IsPIntegral p (q.coeff i)) {k : ℕ}
    (hk : k < p) : ∃ Q : Polynomial ℚ, (∀ i, IsPIntegral p (Q.coeff i)) ∧
      Q.natDegree ≤ k * q.natDegree ∧ ∀ t : ℚ, Q.eval t = Ring.choose (q.eval t) k := by
  induction k with
  | zero =>
    refine ⟨1, fun i => ?_, by simp, fun t => by simp⟩
    rw [Polynomial.coeff_one]
    split_ifs
    · simpa using isPIntegral_intCast (p := p) 1
    · exact isPIntegral_zero
  | succ k ih =>
    obtain ⟨Q, hQ, hQd, hQe⟩ := ih (by omega)
    refine ⟨Polynomial.C ((k + 1 : ℕ) : ℚ)⁻¹ * (Q * (q - Polynomial.C (k : ℚ))), fun i => ?_,
      (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans ?_),
      fun t => ?_⟩
    · rw [Polynomial.coeff_C_mul]
      refine (isPIntegral_inv ?_).mul (isPIntegral_coeff_mul hQ (fun j => ?_) i)
      · rw [Rat.num_natCast]
        exact_mod_cast Nat.not_dvd_of_pos_of_lt k.succ_pos hk
      · rw [Polynomial.coeff_sub, Polynomial.coeff_C]
        refine (hq j).sub ?_
        split_ifs
        · exact isPIntegral_natCast k
        · exact isPIntegral_zero
    · rw [Polynomial.natDegree_sub_C, Nat.succ_mul]
      exact Nat.add_le_add_right hQd _
    · have h := Ring.choose_smul_choose (q.eval t) (Nat.le_succ k)
      rw [Nat.choose_succ_self_right, nsmul_eq_mul, show k + 1 - k = 1 by omega,
        Ring.choose_one_right] at h
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_C, hQe, ← h, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- The quadratic exponential sum of a function over the residues. -/
def lineSum (hζ : IsPrimitiveRoot ζ p) (f e : ℤ) (h : ℕ → ℂ) : ℂ :=
  ∑ x ∈ range p, character hζ ((f * (x : ℤ) ^ 2 + e * x : ℤ) : ZMod p) * h x

variable (hζ : IsPrimitiveRoot ζ p)

/-- The exponential sum of a polynomial of degree `k` is a multiple of `(ζ - 1) ^ n` when
`2 n + k ≤ p`. -/
theorem exists_lineSum_eq (f e : ℤ) {Q : Polynomial ℚ} (hQ : ∀ i, IsPIntegral p (Q.coeff i))
    {n : ℕ} (hn : n ≤ p - 1) (hdeg : 0 < n → 2 * n + Q.natDegree ≤ p) :
    ∃ y ∈ localAdjoin p ζ,
      lineSum hζ f e (fun x => ((Q.eval (x : ℚ) : ℚ) : ℂ)) = (ζ - 1) ^ n * y := by
  obtain ⟨u, hu, hpu⟩ := exists_natCast_eq_sub_one_pow_mul hζ
  set q : Polynomial ℚ :=
    Polynomial.C (f : ℚ) * Polynomial.X ^ 2 + Polynomial.C (e : ℚ) * Polynomial.X with hqdef
  have hQe : ∀ x, IsPIntegral p (Q.eval (x : ℕ)) := fun x => by
    rw [Polynomial.eval_eq_sum_range]
    exact isPIntegral_sum _ _ fun i _ => (hQ i).mul (by
      simpa using isPIntegral_natCast (p := p) (x ^ i))
  have hterm : ∀ x ∈ range p, IsCongr p ζ n
      (qPow ((f * (x : ℤ) ^ 2 + e * x : ℤ) : ℚ) * PowerSeries.C (Q.eval (x : ℚ)))
      (character hζ ((f * (x : ℤ) ^ 2 + e * x : ℤ) : ZMod p) *
        ((Q.eval (x : ℚ) : ℚ) : ℂ)) := fun x _ => by
    have h := (isCongr_addChar hζ (r := ((f * (x : ℤ) ^ 2 + e * x : ℤ) : ℚ))
      (isPIntegral_intCast _)).mono hn
    rw [Rat.cast_intCast] at h
    exact h.mul (isCongr_C (hQe x))
  obtain ⟨-, y, hy, hsum⟩ := isCongr_sum (range p) _ _ hterm
  have hq : ∀ i, IsPIntegral p (q.coeff i) := fun i => by
    simp only [hqdef, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X]
    refine IsPIntegral.add ?_ ?_ <;> split_ifs <;> simp only [mul_one, mul_zero] <;>
      exact isPIntegral_intCast _
  have hqd : q.natDegree ≤ 2 := by
    rw [hqdef]
    compute_degree
  have hdiv : ∀ i < n, ∃ r : ℚ, IsPIntegral p r ∧ PowerSeries.coeff i (∑ x ∈ range p,
      qPow ((f * (x : ℤ) ^ 2 + e * x : ℤ) : ℚ) * PowerSeries.C (Q.eval (x : ℚ))) = p * r := by
    intro i hi
    obtain ⟨B, hB, hBd, hBe⟩ := exists_chooseComp hq (k := i) (by omega)
    have hd : (B * Q).natDegree < p - 1 := by
      have h1 := Polynomial.natDegree_mul_le (p := B) (q := Q)
      have h2 := hdeg (by omega)
      have h3 : i * q.natDegree ≤ i * 2 := Nat.mul_le_mul_left _ hqd
      omega
    obtain ⟨r, hr, hre⟩ := exists_sum_range_eval (isPIntegral_coeff_mul hB hQ) hd
    refine ⟨r, hr, Eq.trans ?_ hre⟩
    rw [map_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [PowerSeries.coeff_mul_C, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one,
      Polynomial.eval_mul, hBe]
    simp [hqdef]
  choose! r hr hre using hdiv
  refine ⟨(ζ - 1) ^ (p - 1 - n) * u * (∑ i ∈ range n, (r i : ℂ) * (ζ - 1) ^ i) + y, add_mem
    (mul_mem (mul_mem (pow_mem self_sub_one_mem _) (adjoin_le_localAdjoin hu))
      (sum_mem fun i hi => mul_mem (ratCast_mem (hr i (mem_range.1 hi)))
        (pow_mem self_sub_one_mem _))) hy, ?_⟩
  rw [lineSum, sub_eq_iff_eq_add'.1 hsum, mul_add, ← mul_assoc, ← mul_assoc, ← pow_add,
    Nat.add_sub_cancel' hn, ← hpu, partialSum, mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [hre i (mem_range.1 hi)]
  push_cast
  ring

/-- The quadratic Gauss sum over `(ζ - 1) ^ ((p - 1) / 2)` is a unit of `ℤ_(p)[ζ]`. -/
theorem exists_inv_gaussSum (hp2 : p ≠ 2) {f : ℤ} (hf : (f : ZMod p) ≠ 0) :
    ∃ w ∈ localAdjoin p ζ,
      (∑ x, character hζ ((f : ZMod p) * x ^ 2)) * w = (ζ - 1) ^ ((p - 1) / 2) := by
  set G := ∑ x, character hζ ((f : ZMod p) * x ^ 2) with hG
  have hodd : 2 * ((p - 1) / 2) = p - 1 := by
    obtain ⟨j, hj⟩ := hp.out.odd_of_ne_two hp2; omega
  obtain ⟨g, hg, hgeq⟩ := exists_lineSum_eq hζ f 0 (Q := 1) (n := (p - 1) / 2) (fun i => by
    rw [Polynomial.coeff_one]
    split_ifs
    · simpa using isPIntegral_intCast (p := p) 1
    · exact isPIntegral_zero) (Nat.div_le_self _ _) fun _ => by simp; omega
  have hl : lineSum hζ f 0 (fun x => (((1 : Polynomial ℚ).eval (x : ℚ) : ℚ) : ℂ)) = G := by
    simp only [lineSum, Polynomial.eval_one, Rat.cast_one, mul_one, zero_mul, add_zero, hG]
    exact sum_bij' (fun x _ => (x : ZMod p)) (fun x _ => x.val) (fun x _ => mem_univ _)
      (fun x _ => mem_range.2 x.val_lt) (fun x hx => ZMod.val_natCast_of_lt (mem_range.1 hx))
      (fun x _ => ZMod.natCast_zmod_val x) fun x _ => by push_cast; rfl
  rw [hl] at hgeq
  have hsq : G ^ 2 = (p : ℂ) ∨ G ^ 2 = -(p : ℂ) := by
    have hχ : legendre p ≠ 1 := (MulChar.ringHomComp_ne_one_iff Int.cast_injective).2
      (quadraticChar_ne_one (ringChar_ne_two hp2))
    have h := gaussSum_sq hχ ((quadraticChar_isQuadratic (ZMod p)).comp _)
      (character_isPrimitive hζ)
    rw [hG, sum_addChar_sq hζ hp2 hf, mul_pow, h, ZMod.card]
    rcases quadraticChar_dichotomy hf with h1 | h1 <;>
      rcases quadraticChar_dichotomy (F := ZMod p) (neg_ne_zero.2 one_ne_zero) with h2 | h2 <;>
      simp [h1, h2]
  obtain ⟨u, hu, hpu⟩ := exists_natCast_eq_sub_one_pow_mul hζ
  have hz : ζ - 1 ≠ 0 := sub_ne_zero.2 (hζ.ne_one hp.out.one_lt)
  have hu1 : u = ∏ k ∈ range (p - 1), -∑ i ∈ range (k + 1), ζ ^ i := by
    refine mul_left_cancel₀ (pow_ne_zero (p - 1) hz) ?_
    rw [← hpu]
    conv_rhs => arg 1; rw [← card_range (p - 1), ← prod_const]
    have hζ' : IsPrimitiveRoot ζ (p - 1 + 1) := by rwa [Nat.sub_add_cancel hp.out.one_le]
    rw [← prod_mul_distrib, show (p : ℂ) = ((p - 1 : ℕ) : ℂ) + 1 by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel hp.out.one_le], ← hζ'.prod_one_sub_pow_eq_order]
    refine prod_congr rfl fun k _ => ?_
    rw [mul_neg, mul_geom_sum]
    ring
  have h1 : ∀ i : ℕ, IsCongr p ζ 1 1 (ζ ^ i) := fun i => by
    have h : IsCongr p ζ 1 1 ζ := by
      refine ⟨fun k hk => ?_, 1, one_mem _, by simp [partialSum]⟩
      obtain rfl : k = 0 := by omega
      simpa using isPIntegral_intCast (p := p) 1
    simpa using h.pow i
  have huc : IsCongr p ζ 1
      (∏ k ∈ range (p - 1), -∑ _i ∈ range (k + 1), (1 : PowerSeries ℚ)) u := hu1 ▸
    isCongr_prod _ _ _ fun k _ => (isCongr_sum _ _ _ fun i _ => h1 i).neg
  obtain ⟨-, hui⟩ := huc.inv_of_constantCoeff hζ one_pos (by
    simp only [sum_const, card_range, nsmul_one, map_prod, map_neg, map_natCast]
    rw [show (∏ k ∈ range (p - 1), -((k + 1 : ℕ) : ℚ)) =
      ((∏ k ∈ range (p - 1), -((k + 1 : ℕ) : ℤ) : ℤ) : ℚ) by push_cast; rfl, Rat.num_intCast,
      Prime.dvd_finsetProd_iff (Nat.prime_iff_prime_int.1 hp.out)]
    rintro ⟨k, hk, hd⟩
    rw [dvd_neg, Int.natCast_dvd_natCast] at hd
    have := Nat.le_of_dvd (Nat.succ_pos k) hd
    have := mem_range.1 hk
    omega)
  have hg2 : g ^ 2 = u ∨ g ^ 2 = -u := by
    have hzz := pow_ne_zero (p - 1) hz
    rw [hgeq, mul_pow, ← pow_mul, mul_comm ((p - 1) / 2) 2, hodd, hpu, ← mul_neg,
      mul_right_inj' hzz, mul_right_inj' hzz] at hsq
    exact hsq
  have hu0 : u ≠ 0 := fun h => hp.out.ne_zero (by simpa [h] using hpu)
  rcases hg2 with h | h
  · exact ⟨g * u⁻¹, mul_mem hg hui.mem, by rw [hgeq]; field_simp; linear_combination h⟩
  · exact ⟨-(g * u⁻¹), neg_mem (mul_mem hg hui.mem), by
      rw [hgeq]; field_simp; linear_combination -h⟩

/-- The exponential sum of a polynomial of degree at most `k`, over the Gauss sum, is a multiple
of `(ζ - 1) ^ (-⌊k / 2⌋)`. -/
theorem pow_mul_lineSum_div_mem (hp2 : p ≠ 2) {f : ℤ} (hf : (f : ZMod p) ≠ 0) (e : ℤ)
    {Q : Polynomial ℚ} (hQ : ∀ i, IsPIntegral p (Q.coeff i)) {k : ℕ} (hk : Q.natDegree ≤ k)
    (hkp : k ≤ p - 1) :
    (ζ - 1) ^ (k / 2) * (lineSum hζ f e (fun x => ((Q.eval (x : ℚ) : ℚ) : ℂ)) /
      ∑ x, character hζ ((f : ZMod p) * x ^ 2)) ∈ localAdjoin p ζ := by
  obtain ⟨y, hy, hye⟩ := exists_lineSum_eq hζ f e hQ (n := (p - 1) / 2 - k / 2) (by omega)
    fun _ => by omega
  obtain ⟨w, hw, hwe⟩ := exists_inv_gaussSum hζ hp2 hf
  have hG := sum_addChar_sq_ne_zero hζ hp2 hf
  convert mul_mem hy hw using 1
  rw [hye, mul_div_assoc', div_eq_iff hG, mul_assoc, mul_comm w, hwe, ← mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (Nat.div_le_div_right hkp), mul_comm]

/-- A power is a combination of binomial coefficients. -/
theorem exists_pow_eq_sum_choose (t : ℕ) :
    ∃ s : ℕ → ℚ, ∀ x : ℕ, (x : ℚ) ^ t = ∑ i ∈ range (t + 1), s i * (x.choose i : ℚ) := by
  induction t with
  | zero => exact ⟨fun _ => 1, fun x => by simp⟩
  | succ t ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨fun i => (if i = 0 then 0 else s (i - 1) * i) + (if i ≤ t then s i * i else 0),
      fun x => ?_⟩
    have hx : ∀ i : ℕ, (x : ℚ) * (x.choose i : ℚ) =
        (i + 1) * (x.choose (i + 1) : ℚ) + i * (x.choose i : ℚ) := fun i => by
      rcases le_or_gt i x with h | h
      · have := congrArg (fun z : ℕ => (z : ℚ)) (Nat.choose_succ_right_eq x i)
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h] at this
        linear_combination -this
      · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (h.trans i.lt_succ_self)]
    rw [pow_succ', hs, mul_sum]
    simp only [add_mul, sum_add_distrib]
    rw [sum_range_succ' (fun i => (if i = 0 then 0 else s (i - 1) * i) * (x.choose i : ℚ)),
      sum_range_succ (fun i => (if i ≤ t then s i * i else 0) * (x.choose i : ℚ))]
    simp only [Nat.succ_ne_zero, ite_false, add_tsub_cancel_right, ite_true, zero_mul, add_zero,
      Nat.not_succ_le_self, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [if_pos (Nat.lt_succ_iff.1 (mem_range.1 hi)), mul_left_comm, hx i]
    push_cast
    ring

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- A polynomial whose values on the box are `p`-integral is there an integral combination of
products of binomial coefficients of index below `p` and of total index at most its degree. -/
theorem exists_eval_eq_sum_choose (P : MvPolynomial σ ℚ) {k : ℕ}
    (hk : P.totalDegree ≤ k)
    (hP : ∀ a ∈ Fintype.piFinset fun _ : σ => range p,
      IsPIntegral p (MvPolynomial.eval (fun j => (a j : ℚ)) P)) :
    ∃ c : (σ → ℕ) → ℚ, (∀ i, IsPIntegral p (c i)) ∧ (∀ i, k < ∑ j, i j → c i = 0) ∧
      ∀ a ∈ Fintype.piFinset fun _ : σ => range p,
        MvPolynomial.eval (fun j => (a j : ℚ)) P =
          ∑ i ∈ Fintype.piFinset fun _ : σ => range p, c i * ∏ j, ((a j).choose (i j) : ℚ) := by
  classical
  choose s hs using exists_pow_eq_sum_choose
  set s' : ℕ → ℕ → ℚ := fun t i => if i ≤ t then s t i else 0 with hs'
  set B := Fintype.piFinset fun _ : σ => range p with hBdef
  set c : (σ → ℕ) → ℚ := fun i => ∑ u ∈ P.support, P.coeff u * ∏ j, s' (u j) (i j) with hc
  have hval : ∀ a ∈ B, MvPolynomial.eval (fun j => (a j : ℚ)) P =
      ∑ i ∈ B, c i * ∏ j, ((a j).choose (i j) : ℚ) := fun a ha => by
    rw [MvPolynomial.eval_eq']
    simp only [hc, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    simp only [mul_assoc, ← mul_sum, ← prod_mul_distrib]
    rw [hBdef, ← prod_univ_sum (fun _ : σ => range p)
      (fun j i => s' (u j) i * ((a j).choose i : ℚ))]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    have haj : a j < p := mem_range.1 (Fintype.mem_piFinset.1 ha j)
    rw [hs (u j) (a j)]
    refine (sum_congr_of_eq_on_inter (fun i hi hi' => ?_) (fun i hi hi' => ?_)
      fun i hi hi' => ?_).symm
    · simp only [hs', mem_range, not_lt] at hi' ⊢
      rw [if_neg (by omega), zero_mul]
    · simp only [mem_range, not_lt] at hi'
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    · simp only [hs', mem_range] at hi' ⊢
      rw [if_pos (by omega)]
  have hhigh : ∀ i, k < ∑ j, i j → c i = 0 := fun i hi => by
    refine sum_eq_zero fun u hu => ?_
    have hdeg : ∑ j, u j ≤ k := by
      have := MvPolynomial.le_totalDegree hu
      rw [Finsupp.sum_fintype _ _ fun _ => rfl] at this
      exact this.trans hk
    obtain ⟨j, hj⟩ : ∃ j, u j < i j := by
      by_contra h
      push Not at h
      exact absurd (sum_le_sum fun j _ => h j) (by omega : ¬ ∑ j, i j ≤ ∑ j, u j)
    rw [prod_eq_zero (mem_univ j) (if_neg (by omega)), mul_zero]
  have hint : ∀ n i, i ∈ B → ∑ j, i j = n → IsPIntegral p (c i) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi hn
      have h := hval i hi
      rw [← add_sum_erase _ _ hi] at h
      simp only [Nat.choose_self, Nat.cast_one, prod_const_one, mul_one] at h
      rw [← sub_eq_iff_eq_add.2 h]
      refine (hP i hi).sub (isPIntegral_sum _ _ fun l hl => ?_)
      obtain ⟨hne, hlB⟩ := mem_erase.1 hl
      by_cases hle : ∀ j, l j ≤ i j
      · have hlt : ∑ j, l j < n := by
          obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
          exact hn ▸ sum_lt_sum (fun j _ => hle j) ⟨j, mem_univ j, lt_of_le_of_ne (hle j) hj⟩
        exact (ih _ hlt l hlB rfl).mul (by
          rw [← Nat.cast_prod]; exact isPIntegral_natCast _)
      · push Not at hle
        obtain ⟨j, hj⟩ := hle
        rw [prod_eq_zero (mem_univ j) (by rw [Nat.choose_eq_zero_of_lt hj, Nat.cast_zero]),
          mul_zero]
        exact isPIntegral_zero
  refine ⟨fun i => if i ∈ B then c i else 0, fun i => ?_, fun i hi => ?_, fun a ha => ?_⟩
  · dsimp only
    split_ifs with hi
    · exact hint _ i hi rfl
    · exact isPIntegral_zero
  · simp [hhigh i hi]
  · rw [hval a ha]
    exact sum_congr rfl fun i hi => by dsimp only; rw [if_pos hi]

/-- An additive character takes sums to products. -/
theorem map_prod_eq_prod_of_addChar {A M ι : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) (s : Finset ι) (g : ι → A) : ∏ i ∈ s, ψ (g i) = ψ (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, AddChar.map_add_eq_mul]

/-- The exponential sum of a function over the box, over the product of the Gauss sums. -/
def boxSum (f e : σ → ℤ) (y : (σ → ℤ) → ℂ) : ℂ :=
  (∑ a ∈ Fintype.piFinset fun _ : σ => range p,
      character hζ ((∑ j, (f j * (a j : ℤ) ^ 2 + e j * a j) : ℤ) : ZMod p) * y fun j => a j) /
    ∏ j, ∑ x, character hζ ((f j : ZMod p) * x ^ 2)

/-- The exponential sum over the box of a product is the product of the exponential sums. -/
theorem boxSum_prod (f e : σ → ℤ) (h : σ → ℕ → ℂ) :
    boxSum hζ f e (fun a => ∏ j, h j (a j).toNat) =
      ∏ j, lineSum hζ (f j) (e j) (h j) / ∑ x, character hζ ((f j : ZMod p) * x ^ 2) := by
  classical
  rw [prod_div_distrib, boxSum]
  congr 1
  simp only [lineSum]
  rw [prod_univ_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [prod_mul_distrib, Int.cast_sum,
    ← map_prod_eq_prod_of_addChar (character hζ) univ fun j =>
      (((f j * (a j : ℤ) ^ 2 + e j * a j) : ℤ) : ZMod p)]
  simp

/-- **The exponential sum of a polynomial of degree at most `k` with `p`-integral values on the
box**, over the Gauss sums, is a multiple of `(ζ - 1) ^ (-⌊k / 2⌋)`. -/
theorem pow_mul_boxSum_mem (hp2 : p ≠ 2) {f : σ → ℤ} (hf : ∀ j, (f j : ZMod p) ≠ 0) (e : σ → ℤ)
    (P : MvPolynomial σ ℚ) {k : ℕ} (hk : P.totalDegree ≤ k)
    (hP : ∀ a ∈ Fintype.piFinset fun _ : σ => range p,
      IsPIntegral p (MvPolynomial.eval (fun j => (a j : ℚ)) P)) :
    (ζ - 1) ^ (k / 2) *
      boxSum hζ f e (fun a => ((MvPolynomial.eval (fun j => (a j : ℚ)) P : ℚ) : ℂ)) ∈
        localAdjoin p ζ := by
  classical
  obtain ⟨c, hc, hc0, hcP⟩ := exists_eval_eq_sum_choose P hk hP
  set B := Fintype.piFinset fun _ : σ => range p with hB
  have hlin : boxSum hζ f e (fun a => ((MvPolynomial.eval (fun j => (a j : ℚ)) P : ℚ) : ℂ)) =
      ∑ i ∈ B, (c i : ℂ) *
        boxSum hζ f e (fun a => ∏ j, ((a j).toNat.choose (i j) : ℂ)) := by
    simp only [boxSum, mul_div_assoc', ← sum_div, mul_sum]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    simp only [Int.cast_natCast, Int.toNat_natCast]
    rw [hcP a ha]
    push_cast
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [hlin, mul_sum]
  refine sum_mem fun i hi => ?_
  by_cases hik : k < ∑ j, i j
  · simp [hc0 i hik]
  have hip : ∀ j, i j < p := fun j => mem_range.1 (Fintype.mem_piFinset.1 hi j)
  have hsum : ∑ j, i j / 2 ≤ k / 2 := by
    rw [Nat.le_div_iff_mul_le two_pos, sum_mul]
    exact (sum_le_sum fun j _ => Nat.div_mul_le_self _ _).trans (by omega)
  rw [mul_left_comm, boxSum_prod hζ f e fun j x => (x.choose (i j) : ℂ),
    ← Nat.add_sub_cancel' hsum, add_comm, pow_add, ← prod_pow_eq_pow_sum, mul_assoc,
    ← prod_mul_distrib]
  refine mul_mem (ratCast_mem (hc i)) (mul_mem (pow_mem self_sub_one_mem _)
    (prod_mem fun j _ => ?_))
  obtain ⟨Q, hQ, hQd, hQe⟩ := exists_chooseComp (q := Polynomial.X) (fun l => by
    rw [Polynomial.coeff_X]
    split_ifs
    · simpa using isPIntegral_intCast (p := p) 1
    · exact isPIntegral_zero) (hip j)
  have hQc : (fun x : ℕ => (x.choose (i j) : ℂ)) = fun x : ℕ => ((Q.eval (x : ℚ) : ℚ) : ℂ) :=
    funext fun x => by rw [hQe, Polynomial.eval_X, Ring.choose_natCast]; simp
  rw [hQc]
  exact pow_mul_lineSum_div_mem hζ hp2 (hf j) (e j) hQ
    (by simpa [Polynomial.natDegree_X] using hQd) (by have := hip j; omega)

end CyclotomicAdic

end

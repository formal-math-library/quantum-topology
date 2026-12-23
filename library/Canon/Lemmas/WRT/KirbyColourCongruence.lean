/-
Congruences for twisted sums of binomial coefficients at a root of unity of prime order, and the
expansion of the Chebyshev polynomials at `-2`.
-/
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Sums over the integers modulo `p` that vanish modulo a power of `q - 1`

Let `p` be a prime, and let `q` be an element of a commutative ring in which `p = 0` and
`(q - 1) ^ N = 0`.  By the binomial theorem `q ^ x` is then the polynomial
`∑_{r < N} C(x, r) (q - 1) ^ r` in `x`, and a sum over all residues modulo `p` of a polynomial of
degree less than `p - 1` vanishes.  So `∑ x, P(x) q ^ φ(x)` is `0` when `P` and `φ` are polynomials
over `ZMod p` with `deg P + deg φ * (N - 1) < p - 1`.  Applied to the colours of the Kirby colour
this gives the divisibility behind its integrality in the basis of the powers of `z + 2`.

## Main results

* `KirbyColour.sum_pow_eval_mul_eq_zero`: the vanishing of `∑ x, P(x) q ^ φ(x)`.
* `KirbyColour.sum_odd_mul_choose_eq_zero`: the twisted odd sum
  `∑ (q ^ n - q ^ (-n)) q ^ (k (n² - 1) / 2) C(n + j, 2j + 1)` vanishes.
* `KirbyColour.coeff_S_comp_X_sub_two`: the coefficients of `S_i` at `-2`.
-/

open Finset Polynomial

namespace KirbyColour

variable {p : ℕ} [hp : Fact p.Prime]

/-- A sum over `ZMod p` of the values of a polynomial of degree less than `p - 1` is zero. -/
theorem sum_eval_eq_zero (Q : (ZMod p)[X]) (hQ : Q.natDegree < p - 1) :
    ∑ x : ZMod p, Q.eval x = 0 := by
  simp only [eval_eq_sum_range]
  rw [sum_comm]
  refine sum_eq_zero fun i hi => ?_
  rw [mem_range] at hi
  rw [← mul_sum, FiniteField.sum_pow_lt_card_sub_one (ZMod p) i (by rw [ZMod.card]; omega),
    mul_zero]

variable {Q : Type*} [CommRing Q]

/-- In a ring where `p = 0`, natural numbers congruent modulo `p` are equal. -/
theorem natCast_eq_of_zmod_eq (hpQ : (p : Q) = 0) {a b : ℕ} (h : (a : ZMod p) = b) :
    (a : Q) = b := by
  have h' := (ZMod.natCast_eq_natCast_iff' a b p).1 h
  rw [← Nat.mod_add_div a p, ← Nat.mod_add_div b p, h']
  simp [hpQ]

/-- In a ring where `p = 0`, the representative of `-y` is minus the representative of `y`. -/
theorem natCast_val_neg (hpQ : (p : Q) = 0) (y : ZMod p) :
    ((-y).val : Q) = -(y.val : Q) := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← Nat.cast_add, natCast_eq_of_zmod_eq hpQ (a := (-y).val + y.val) (b := 0) (by simp)]
  simp

/-- If `p = 0` and `(q - 1) ^ N = 0`, the sum over the residues `x` modulo `p` of `P(x) q ^ φ(x)`
is zero, for polynomials with `deg P + deg φ * (N - 1) < p - 1`. -/
theorem sum_pow_eval_mul_eq_zero (hpQ : (p : Q) = 0) {q : Q} {N : ℕ} (hq : (q - 1) ^ N = 0)
    (hN : N ≤ p) (P φ : (ZMod p)[X]) (hdeg : P.natDegree + φ.natDegree * (N - 1) < p - 1) :
    ∑ x : ZMod p, ((P.eval x).val : Q) * q ^ (φ.eval x).val = 0 := by
  have hpow : ∀ m : ℕ, q ^ m = ∑ r ∈ range N, (q - 1) ^ r * (m.choose r : Q) := fun m => by
    conv_lhs => rw [show q = (q - 1) + 1 by ring, add_pow]
    simp only [one_pow, mul_one]
    rcases Nat.le_total (m + 1) N with h | h
    · refine sum_subset (range_subset_range.2 h) fun r _ hr => ?_
      rw [mem_range, not_lt] at hr
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    · refine (sum_subset (range_subset_range.2 h) fun r _ hr => ?_).symm
      rw [mem_range, not_lt] at hr
      rw [pow_eq_zero_of_le hr hq, zero_mul]
  simp only [hpow, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun r hr => ?_
  rw [mem_range] at hr
  have hfact : ((r.factorial : ℕ) : ZMod p) ≠ 0 := fun h => by
    have := (Nat.Prime.dvd_factorial hp.out).1 ((ZMod.natCast_eq_zero_iff _ _).1 h)
    omega
  have hzero : ((∑ x : ZMod p, (P.eval x).val * ((φ.eval x).val.choose r) : ℕ) : ZMod p) = 0 := by
    refine mul_left_cancel₀ hfact ?_
    rw [mul_zero, Nat.cast_sum, mul_sum]
    have hdQ : (P * (descPochhammer (ZMod p) r).comp φ).natDegree < p - 1 := by
      refine lt_of_le_of_lt natDegree_mul_le ?_
      rw [natDegree_comp, descPochhammer_natDegree]
      have : r * φ.natDegree ≤ φ.natDegree * (N - 1) := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    refine Eq.trans (sum_congr rfl fun x _ => ?_) (sum_eval_eq_zero _ hdQ)
    rw [eval_mul, eval_comp, Nat.cast_mul, ZMod.natCast_zmod_val, mul_left_comm, ← Nat.cast_mul,
      ← Nat.descFactorial_eq_factorial_mul_choose, ← descPochhammer_eval_eq_descFactorial,
      ZMod.natCast_zmod_val]
  have h0 := natCast_eq_of_zmod_eq hpQ (b := 0) (by rw [hzero, Nat.cast_zero])
  rw [Nat.cast_sum, Nat.cast_zero] at h0
  calc ∑ x : ZMod p, ((P.eval x).val : Q) * ((q - 1) ^ r * (((φ.eval x).val.choose r : ℕ) : Q))
      = (q - 1) ^ r *
          ∑ x : ZMod p, (((P.eval x).val * ((φ.eval x).val.choose r) : ℕ) : Q) := by
        rw [mul_sum]; exact sum_congr rfl fun x _ => by push_cast; ring
    _ = 0 := by rw [h0, mul_zero]

/-- Integer powers of a unit of order dividing `p` depend on the exponent modulo `p`. -/
theorem zpow_eq_pow_val {q : Qˣ} (hq : q ^ p = 1) (z : ℤ) : q ^ z = q ^ (z : ZMod p).val := by
  have h := ZMod.val_intCast (n := p) z
  conv_lhs => rw [← Int.emod_add_mul_ediv z p, zpow_add, zpow_mul, zpow_natCast, hq, one_zpow,
    mul_one, ← h, zpow_natCast]

/-- A sum over the residues modulo an odd `p` of an even function vanishing at `0` is twice the
sum over the odd natural numbers below `p`. -/
theorem sum_zmod_eq_two_mul_sum_odd (hp2 : p ≠ 2) (g : ZMod p → Q) (hg : ∀ x, g (-x) = g x)
    (h0 : g 0 = 0) :
    ∑ x : ZMod p, g x = 2 * ∑ n ∈ (range p).filter Odd, g (n : ZMod p) := by
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  have hsum : ∑ x : ZMod p, g x = ∑ n ∈ range p, g (n : ZMod p) :=
    sum_bij' (fun x _ => x.val) (fun n _ => (n : ZMod p))
      (fun x _ => mem_range.2 (ZMod.val_lt x)) (fun n _ => mem_univ _)
      (fun x _ => ZMod.natCast_zmod_val x) (fun n hn => ZMod.val_cast_of_lt (mem_range.1 hn))
      (fun x _ => by rw [ZMod.natCast_zmod_val])
  rw [hsum, ← sum_filter_add_sum_filter_not (range p) Odd, two_mul]
  congr 1
  rw [← add_sum_erase _ _ (a := 0) (by simp [hp.out.pos]), Nat.cast_zero, h0, zero_add]
  refine sum_bij' (fun n _ => p - n) (fun n _ => p - n) (fun n hn => ?_) (fun n hn => ?_)
    (fun n hn => ?_) (fun n hn => ?_) fun n hn => ?_
  all_goals simp only [mem_erase, mem_filter, mem_range, Nat.not_odd_iff_even] at hn ⊢
  · refine ⟨by omega, ?_⟩
    rw [Nat.odd_sub (by omega)]
    exact iff_of_true hodd hn.2.2
  · refine ⟨by omega, by obtain ⟨m, hm⟩ := hn.2; omega, ?_⟩
    exact Nat.Odd.sub_odd hodd hn.2
  · omega
  · omega
  · rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, hg]

variable (p) in
/-- The polynomial over `ZMod p` whose value at `x` is `C(x + j, 2j + 1)`. -/
noncomputable def choosePoly (j : ℕ) : (ZMod p)[X] :=
  C ((((2 * j + 1).factorial : ℕ) : ZMod p))⁻¹ *
    (descPochhammer (ZMod p) (2 * j + 1)).comp (X + C (j : ZMod p))

/-- The polynomial `C(x + j, 2j + 1)` is odd. -/
theorem eval_choosePoly_neg (j : ℕ) (x : ZMod p) :
    (choosePoly p j).eval (-x) = -(choosePoly p j).eval x := by
  simp only [choosePoly, eval_mul, eval_C, eval_comp, eval_add, eval_X,
    descPochhammer_eval_eq_prod_range]
  rw [← mul_neg]
  congr 1
  rw [← prod_range_reflect (fun i => x + (j : ZMod p) - (i : ℕ)) (2 * j + 1)]
  calc ∏ i ∈ range (2 * j + 1), (-x + (j : ZMod p) - i)
      = ∏ i ∈ range (2 * j + 1),
          (-1) * (x + (j : ZMod p) - ((2 * j + 1 - 1 - i : ℕ) : ZMod p)) := by
        refine prod_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        rw [Nat.cast_sub (by omega), show 2 * j + 1 - 1 = 2 * j by omega, Nat.cast_mul]
        push_cast
        ring
    _ = _ := by
        rw [prod_mul_distrib, prod_const, card_range]
        simp [pow_succ, pow_mul]

/-- The values of `C(x + j, 2j + 1)` at natural numbers, for `2j + 1 < p`. -/
theorem eval_choosePoly_natCast {j : ℕ} (hj : 2 * j + 1 < p) (n : ℕ) :
    (choosePoly p j).eval (n : ZMod p) = ((n + j).choose (2 * j + 1) : ℕ) := by
  have hfact : (((2 * j + 1).factorial : ℕ) : ZMod p) ≠ 0 := fun h => by
    have := (Nat.Prime.dvd_factorial hp.out).1 ((ZMod.natCast_eq_zero_iff _ _).1 h)
    omega
  simp only [choosePoly, eval_mul, eval_C, eval_comp, eval_add, eval_X]
  rw [← Nat.cast_add, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc, inv_mul_cancel₀ hfact,
    one_mul]

/-- The degree of `C(x + j, 2j + 1)` is at most `2j + 1`. -/
theorem natDegree_choosePoly_le (j : ℕ) : (choosePoly p j).natDegree ≤ 2 * j + 1 := by
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_comp, descPochhammer_natDegree, natDegree_X_add_C, mul_one]

/-- For an odd prime `p`, in a ring with `p = 0` and a unit `q` with `q ^ p = 1` and
`(q - 1) ^ N = 0`, the sum over odd `n < p` of
`(q ^ n - q ^ (-n)) q ^ (k (n² - 1) / 2) C(n + j, 2j + 1)` vanishes when
`2 (N + j) + 1 ≤ p`. -/
theorem sum_odd_mul_choose_eq_zero (hp2 : p ≠ 2) (hpQ : (p : Q) = 0) {q : Qˣ} (hq : q ^ p = 1)
    {N j : ℕ} (hN : ((q : Q) - 1) ^ N = 0) (hle : 2 * (N + j) + 1 ≤ p) (k : ℤ) :
    ∑ n ∈ (range p).filter Odd,
      (((q ^ (n : ℤ) : Qˣ) : Q) - ((q ^ (-(n : ℤ)) : Qˣ) : Q)) *
        ((q ^ (k * (((n : ℤ) * n - 1) / 2)) : Qˣ) : Q) *
        (((n + j).choose (2 * j + 1) : ℕ) : Q) = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · exact @Subsingleton.elim _ (subsingleton_of_zero_eq_one (by simpa using hN.symm)) _ _
  have hj : 2 * j + 1 < p := by omega
  have h2 : (2 : ZMod p) ≠ 0 := fun h => by
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)
  set w : (ZMod p)[X] := C ((k : ZMod p) * 2⁻¹) * (X ^ 2 - 1) with hw
  set P := choosePoly p j with hP
  set g : ZMod p → Q := fun x => ((P.eval x).val : Q) * (q : Q) ^ ((w + X).eval x).val -
    ((P.eval x).val : Q) * (q : Q) ^ ((w - X).eval x).val with hg
  have hdw : ∀ u : (ZMod p)[X], u.natDegree ≤ 2 →
      P.natDegree + u.natDegree * (N - 1) < p - 1 := fun u hu => by
    have h1 : P.natDegree ≤ 2 * j + 1 := natDegree_choosePoly_le j
    have h3 : u.natDegree * (N - 1) ≤ 2 * (N - 1) := Nat.mul_le_mul_right _ hu
    omega
  have hwdeg : w.natDegree ≤ 2 := by
    refine (natDegree_C_mul_le _ _).trans ?_
    exact (natDegree_sub_le _ _).trans (by simp)
  have hsum : ∑ x : ZMod p, g x = 0 := by
    rw [hg, sum_sub_distrib, sum_pow_eval_mul_eq_zero hpQ hN (by omega) P (w + X)
        (hdw _ (natDegree_add_le_of_degree_le hwdeg (natDegree_X_le.trans one_le_two))),
      sum_pow_eval_mul_eq_zero hpQ hN (by omega) P (w - X)
        (hdw _ ((natDegree_sub_le _ _).trans (max_le hwdeg (natDegree_X_le.trans one_le_two)))),
      sub_zero]
  have hneg : ∀ x, g (-x) = g x := fun x => by
    have e1 : (w + X).eval (-x) = (w - X).eval x := by simp [hw]; ring
    have e2 : (w - X).eval (-x) = (w + X).eval x := by simp [hw]
    simp only [hg, e1, e2, hP, eval_choosePoly_neg, natCast_val_neg hpQ]
    ring
  have hg0 : g 0 = 0 := by
    have hP0 : P.eval 0 = 0 := by
      have := eval_choosePoly_neg (p := p) j 0
      rw [neg_zero, eq_neg_iff_add_eq_zero, ← two_mul] at this
      exact (mul_eq_zero.1 this).resolve_left h2
    simp [hg, hP0]
  rw [sum_zmod_eq_two_mul_sum_odd hp2 g hneg hg0] at hsum
  have hhalf : (2 : Q) * ((p + 1) / 2 : ℕ) = 1 := by
    obtain ⟨m, hm⟩ := hp.out.odd_of_ne_two hp2
    rw [show ((2 : Q)) = ((2 : ℕ) : Q) by simp, ← Nat.cast_mul,
      show 2 * ((p + 1) / 2) = p + 1 by omega, Nat.cast_add, hpQ, Nat.cast_one, zero_add]
  have hgz : ∑ n ∈ (range p).filter Odd, g (n : ZMod p) = 0 := by
    have := congrArg ((((p + 1) / 2 : ℕ) : Q) * ·) hsum
    simpa [← mul_assoc, mul_comm ((((p + 1) / 2 : ℕ) : Q)) 2, hhalf] using this
  refine Eq.trans (sum_congr rfl fun n hn => ?_) hgz
  simp only [mem_filter, mem_range] at hn
  obtain ⟨m, hm⟩ := hn.2
  have hexp : ((k * (((n : ℤ) * n - 1) / 2) : ℤ) : ZMod p) = w.eval (n : ZMod p) := by
    rw [show ((n : ℤ) * n - 1) / 2 = 2 * m * m + 2 * m by
      rw [hm]; push_cast; rw [show ((2 * (m : ℤ) + 1) * (2 * m + 1) - 1) = 2 * (2 * m * m + 2 * m)
        by ring, Int.mul_ediv_cancel_left _ two_ne_zero]]
    simp only [hw, eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_one, hm]
    push_cast
    field_simp
    ring
  have hC : (((n + j).choose (2 * j + 1) : ℕ) : Q) = ((P.eval (n : ZMod p)).val : Q) :=
    natCast_eq_of_zmod_eq hpQ (by rw [ZMod.natCast_zmod_val, hP, eval_choosePoly_natCast hj])
  have hu : ∀ z : ℤ, ((q ^ z : Qˣ) : Q) = (q : Q) ^ (z : ZMod p).val := fun z => by
    rw [zpow_eq_pow_val hq, Units.val_pow_eq_pow_val]
  rw [sub_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, hu, hu, hC]
  simp only [hg, eval_add, eval_sub, eval_X, Int.cast_add, Int.cast_neg, Int.cast_natCast, hexp]
  rw [add_comm (n : ZMod p), neg_add_eq_sub]
  ring

/-- The coefficient of `y ^ j` in `S_i(y - 2)` is `(-1) ^ (i + j) C(i + 1 + j, 2j + 1)`. -/
theorem coeff_S_comp_X_sub_two (R : Type*) [CommRing R] (i j : ℕ) :
    ((Chebyshev.S R i).comp (X - C 2)).coeff j =
      (-1) ^ (i + j) * (((i + 1 + j).choose (2 * j + 1) : ℕ) : R) := by
  induction i using Nat.twoStepInduction generalizing j with
  | zero =>
    rcases j with _ | j
    · simp
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp [coeff_one]
  | one =>
    rcases j with _ | _ | j
    · simp
    · simp
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp [coeff_X]
  | more i ih0 ih1 =>
    have hS : Chebyshev.S R ((i + 2 : ℕ) : ℤ) =
        X * Chebyshev.S R ((i + 1 : ℕ) : ℤ) - Chebyshev.S R (i : ℤ) := by
      push_cast
      exact Chebyshev.S_add_two R i
    rw [hS, sub_comp, mul_comp, X_comp, sub_mul, coeff_sub, coeff_sub, coeff_C_mul, ih0, ih1]
    rcases j with _ | j
    · rw [coeff_X_mul_zero]
      simp only [add_zero, mul_zero, zero_add, Nat.choose_one_right]
      push_cast
      ring
    · rw [coeff_X_mul, ih1]
      have e1 : i + 2 + 1 + (j + 1) = (i + 1 + 1 + j) + 2 := by ring
      have e2 : i + 1 + 1 + (j + 1) = (i + 1 + 1 + j) + 1 := by ring
      have e3 : i + 1 + (j + 1) = i + 1 + 1 + j := by ring
      have e4 : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by ring
      rw [e1, e2, e3, e4]
      have pascal : ∀ M t : ℕ, (M + 2).choose (t + 2) =
          M.choose t + 2 * M.choose (t + 1) + M.choose (t + 2) ∧
          (M + 1).choose (t + 2) = M.choose (t + 1) + M.choose (t + 2) := fun M t => by
        refine ⟨?_, Nat.choose_succ_succ M (t + 1)⟩
        rw [Nat.choose_succ_succ (M + 1), Nat.choose_succ_succ M, Nat.choose_succ_succ M]
        ring
      rw [(pascal _ _).1, (pascal _ _).2]
      push_cast
      ring

/-- The expansion of `S_i` in the powers of `X + 2`. -/
theorem S_eq_sum_choose_mul_pow (R : Type*) [CommRing R] (i : ℕ) :
    Chebyshev.S R i =
      ∑ j ∈ range (i + 1),
        C ((-1) ^ (i + j) * (((i + 1 + j).choose (2 * j + 1) : ℕ) : R)) * (X + C 2) ^ j := by
  have h : (Chebyshev.S R i).comp (X - C 2) = ∑ j ∈ range (i + 1),
      C ((-1) ^ (i + j) * (((i + 1 + j).choose (2 * j + 1) : ℕ) : R)) * X ^ j := by
    ext j
    rw [coeff_S_comp_X_sub_two, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow, sum_ite_eq, mem_range]
    split_ifs with hj
    · rfl
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  calc Chebyshev.S R i = ((Chebyshev.S R i).comp (X - C 2)).comp (X + C 2) := by
        rw [comp_assoc]; simp
    _ = _ := by rw [h, Polynomial.sum_comp]; exact sum_congr rfl fun j _ => by simp

end KirbyColour

/-
A long relation between two generators is impossible.
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.DihedralRep
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.IntervalCases
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Codegrees exclude long relations

Give the generators `g` and `τ` the dimensions `1` and the golden ratio `φ`.  If a fusion ring
with the relation `(g τ) ^ k = (τ g) ^ k`, `k ≥ 4`, had a central element with natural
coefficients whose dimension times the codegree of the two-dimensional representation is the
total dimension `D`, that codegree would lie in `ℚ(√5)`, so `cos (2 π / k)` would; this leaves
`k = 4, 5, 6, 10`, where `D / f` is no integer of `ℚ(√5)` or, for `k = 5`, no such element exists.

## Main definitions

* `FarTopology.Subfactor.CompositeWord.weight`: the dimension of a label.
* `FarTopology.Subfactor.CompositeWord.IsCentral`: coefficients of a central element.

## Main results

* `FarTopology.Subfactor.CompositeWord.not_exists_central_of_four_le`: the exclusion.
-/

namespace FarTopology.Subfactor.CompositeWord

open Finset Real goldenRatio

noncomputable section

/-- The number of occurrences of `τ` in a label. -/
def tCount (x : ℕ) : ℕ :=
  if x % 2 = 1 then (x + 3) / 4 else x / 4

/-- The dimension of a label. -/
def weight (x : ℕ) : ℝ :=
  φ ^ tCount x

/-- The total dimension of the labels. -/
def totalWeight (k : ℕ) : ℝ :=
  ∑ x ∈ range (4 * k), weight x ^ 2

/-- The coefficients `v` are those of a central element: it has the same product with either
generator on both sides. -/
def IsCentral (k : ℕ) (v : ℕ → ℕ) : Prop :=
  ∀ w < 4 * k,
    (∑ x ∈ range (4 * k), v x * (gLeft x).count w =
        ∑ x ∈ range (4 * k), v x * (gRight k x).count w) ∧
      ∑ x ∈ range (4 * k), v x * (tLeft k x).count w =
        ∑ x ∈ range (4 * k), v x * (tRight x).count w

/-- A number of the form `p + q √5` with rational `p` and `q`. -/
def IsQuadratic (x : ℝ) : Prop :=
  ∃ p q : ℚ, x = p + q * √5

/-- Rational numbers lie in `ℚ(√5)`. -/
theorem isQuadratic_ratCast (p : ℚ) : IsQuadratic p := ⟨p, 0, by simp⟩

/-- `ℚ(√5)` is closed under sums. -/
theorem IsQuadratic.add {x y : ℝ} (hx : IsQuadratic x) (hy : IsQuadratic y) :
    IsQuadratic (x + y) := by
  obtain ⟨p, q, rfl⟩ := hx
  obtain ⟨r, s, rfl⟩ := hy
  exact ⟨p + r, q + s, by push_cast; ring⟩

/-- `ℚ(√5)` is closed under negation. -/
theorem IsQuadratic.neg {x : ℝ} (hx : IsQuadratic x) : IsQuadratic (-x) := by
  obtain ⟨p, q, rfl⟩ := hx
  exact ⟨-p, -q, by push_cast; ring⟩

/-- `ℚ(√5)` is closed under differences. -/
theorem IsQuadratic.sub {x y : ℝ} (hx : IsQuadratic x) (hy : IsQuadratic y) :
    IsQuadratic (x - y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

/-- `ℚ(√5)` is closed under products. -/
theorem IsQuadratic.mul {x y : ℝ} (hx : IsQuadratic x) (hy : IsQuadratic y) :
    IsQuadratic (x * y) := by
  obtain ⟨p, q, rfl⟩ := hx
  obtain ⟨r, s, rfl⟩ := hy
  refine ⟨p * r + 5 * q * s, p * s + q * r, ?_⟩
  push_cast
  linear_combination (q * s : ℝ) * mul_self_sqrt (show (0 : ℝ) ≤ 5 by norm_num)

/-- `ℚ(√5)` is closed under inverses. -/
theorem IsQuadratic.inv {x : ℝ} (hx : IsQuadratic x) : IsQuadratic x⁻¹ := by
  obtain ⟨p, q, rfl⟩ := hx
  by_cases hne : (p : ℝ) ^ 2 - 5 * q ^ 2 = 0
  · rcases eq_or_ne q 0 with rfl | hq
    · exact ⟨p⁻¹, 0, by simp⟩
    · exfalso
      have h5 : Irrational √5 := by simpa using Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 5)
      have hs : (((p / q : ℚ) : ℝ)) ^ 2 = 5 := by
        push_cast
        field_simp
        linarith
      refine h5 ⟨|p / q|, ?_⟩
      rw [Rat.cast_abs, ← sqrt_sq_eq_abs, hs]
  · refine ⟨p / (p ^ 2 - 5 * q ^ 2), -q / (p ^ 2 - 5 * q ^ 2), ?_⟩
    push_cast
    have h : ((p : ℝ) + q * √5) * (p - q * √5) = p ^ 2 - 5 * q ^ 2 := by
      linear_combination -(q : ℝ) ^ 2 * mul_self_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    refine inv_eq_of_mul_eq_one_right ?_
    rw [show (p : ℝ) / (p ^ 2 - 5 * q ^ 2) + -q / (p ^ 2 - 5 * q ^ 2) * √5 =
      (p - q * √5) / (p ^ 2 - 5 * q ^ 2) by ring, mul_div_assoc', h, div_self hne]

/-- The golden ratio lies in `ℚ(√5)`. -/
theorem isQuadratic_goldenRatio : IsQuadratic φ :=
  ⟨1 / 2, 1 / 2, by unfold Real.goldenRatio; push_cast; ring⟩

/-- `ℚ(√5)` is closed under powers. -/
theorem IsQuadratic.pow {x : ℝ} (hx : IsQuadratic x) (n : ℕ) : IsQuadratic (x ^ n) := by
  induction n with
  | zero => simpa using isQuadratic_ratCast 1
  | succ n ih => exact pow_succ x n ▸ ih.mul hx

/-- `ℚ(√5)` is closed under finite sums. -/
theorem isQuadratic_sum {ι : Type*} (s : Finset ι) (h : ι → ℝ) (hh : ∀ i, IsQuadratic (h i)) :
    IsQuadratic (∑ i ∈ s, h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isQuadratic_ratCast 0
  | insert i s hi ih => rw [sum_insert hi]; exact (hh i).add ih

/-- **Cosines in `ℚ(√5)`.**  If `cos (2 π / k)` lies in `ℚ(√5)` then `k` has totient at most
four. -/
theorem totient_le_four_of_isQuadratic_cos {k : ℕ} (hk : 0 < k)
    (h : IsQuadratic (cos (2 * π / k))) : Nat.totient k ≤ 4 := by
  obtain ⟨p, q, hpq⟩ := h
  set ζ := Complex.exp (2 * π * Complex.I / k)
  have hζ : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k hk.ne'
  open Polynomial in
  let P : ℚ[X] := (X ^ 2 - C (2 * p) * X + 1) ^ 2 - C (20 * q ^ 2) * X ^ 2
  open Polynomial in
  have hdeg : P.natDegree = 4 := by
    simp only [P]
    compute_degree!
  have hP0 : P ≠ 0 := fun h0 => by simp [h0] at hdeg
  have hval : ζ ^ 2 + 1 = 2 * (cos (2 * π / k) : ℂ) * ζ := by
    have h2 : ζ = Complex.exp (((2 * π / k : ℝ) : ℂ) * Complex.I) := by
      simp only [ζ]
      congr 1
      push_cast
      ring
    rw [h2, Complex.exp_mul_I, Complex.ofReal_cos]
    linear_combination -Complex.sin_sq_add_cos_sq ((2 * π / k : ℝ) : ℂ) +
      (Complex.sin ((2 * π / k : ℝ) : ℂ)) ^ 2 * Complex.I_sq
  have hroot : Polynomial.aeval ζ P = 0 := by
    rw [hpq] at hval
    push_cast at hval
    simp only [P, map_sub, map_add, map_mul, map_pow, map_one, Polynomial.aeval_X,
      Polynomial.aeval_C, eq_ratCast, Rat.cast_ofNat]
    have h5 : ((√5 : ℝ) : ℂ) ^ 2 = 5 := by
      rw [← Complex.ofReal_pow, sq_sqrt (by norm_num)]
      norm_num
    linear_combination (ζ ^ 2 + 1 - 2 * (p : ℂ) * ζ + 2 * q * ((√5 : ℝ) : ℂ) * ζ) * hval +
      4 * (q : ℂ) ^ 2 * ζ ^ 2 * h5
  calc Nat.totient k = (Polynomial.cyclotomic k ℚ).natDegree := (Polynomial.natDegree_cyclotomic k ℚ).symm
    _ ≤ P.natDegree := Polynomial.natDegree_le_of_dvd
        (Polynomial.cyclotomic_eq_minpoly_rat hζ hk ▸ minpoly.dvd ℚ ζ hroot) hP0
    _ = 4 := hdeg

/-- The numbers of totient at most four. -/
theorem mem_of_totient_le_four {k : ℕ} (hk : 0 < k) (h : Nat.totient k ≤ 4) :
    k ∈ ({1, 2, 3, 4, 5, 6, 8, 10, 12} : Finset ℕ) := by
  have hno : ∀ d, 4 < Nat.totient d → ¬d ∣ k := fun d hd hdk => by
    have := Nat.le_of_dvd (Nat.totient_pos.2 hk) (Nat.totient_dvd_of_dvd hdk)
    omega
  have hdvd : k ∣ 120 := by
    rw [← Nat.factorization_le_iff_dvd hk.ne' (by norm_num)]
    intro p
    by_cases hp : p.Prime
    · by_contra hlt
      have hdk : p ^ (Nat.factorization 120 p + 1) ∣ k :=
        (hp.pow_dvd_iff_le_factorization hk.ne').2 (by omega)
      by_cases h5 : p ≤ 5
      · have h2 := hp.two_le
        interval_cases p
        · have e : ¬(2 : ℕ) ^ 4 ∣ 120 := by norm_num
          rw [hp.pow_dvd_iff_le_factorization (by norm_num)] at e
          have e' : (2 : ℕ) ^ 3 ∣ 120 := by norm_num
          rw [hp.pow_dvd_iff_le_factorization (by norm_num)] at e'
          exact hno 16 (by decide) (by rwa [show Nat.factorization 120 2 = 3 by omega] at hdk)
        · have e : ¬(3 : ℕ) ^ 2 ∣ 120 := by norm_num
          rw [hp.pow_dvd_iff_le_factorization (by norm_num)] at e
          have e' : (3 : ℕ) ^ 1 ∣ 120 := by norm_num
          rw [hp.pow_dvd_iff_le_factorization (by norm_num)] at e'
          exact hno 9 (by decide) (by rwa [show Nat.factorization 120 3 = 1 by omega] at hdk)
        · norm_num at hp
        · have e : ¬(5 : ℕ) ^ 2 ∣ 120 := by norm_num
          rw [hp.pow_dvd_iff_le_factorization (by norm_num)] at e
          have e' : (5 : ℕ) ^ 1 ∣ 120 := by norm_num
          rw [hp.pow_dvd_iff_le_factorization (by norm_num)] at e'
          exact hno 25 (by decide) (by rwa [show Nat.factorization 120 5 = 1 by omega] at hdk)
      · exact hno p (by rw [Nat.totient_prime hp]; omega)
          ((dvd_pow_self p (Nat.succ_ne_zero _)).trans hdk)
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hall : ∀ d ∈ Nat.divisors 120, Nat.totient d ≤ 4 →
      d ∈ ({1, 2, 3, 4, 5, 6, 8, 10, 12} : Finset ℕ) := by decide +kernel
  exact hall k (Nat.mem_divisors.2 ⟨hdvd, by norm_num⟩) h

/-- The total dimension as a sum over blocks of four labels. -/
theorem totalWeight_eq (k : ℕ) :
    totalWeight k = ∑ j ∈ range k, (2 * (φ ^ 2) ^ j + 2 * (φ ^ 2) ^ (j + 1)) := by
  rw [totalWeight, sum_range_four_mul]
  refine sum_congr rfl fun j _ => ?_
  simp only [weight, tCount, show (4 * j) % 2 = 0 by omega, show (4 * j + 1) % 2 = 1 by omega,
    show (4 * j + 2) % 2 = 0 by omega, show (4 * j + 3) % 2 = 1 by omega, ↓reduceIte,
    zero_ne_one, show 4 * j / 4 = j by omega, show (4 * j + 1 + 3) / 4 = j + 1 by omega,
    show (4 * j + 2) / 4 = j by omega, show (4 * j + 3 + 3) / 4 = j + 1 by omega, ← pow_mul]
  ring

/-- The rational part of `(φ ^ 2) ^ j`. -/
def sqPowConst : ℕ → ℕ
  | 0 => 1
  | j + 1 => Nat.fib (2 * j + 1)

/-- The powers of the square of the golden ratio by Fibonacci numbers. -/
theorem sq_pow_goldenRatio (j : ℕ) :
    (φ ^ 2) ^ j = (sqPowConst j : ℝ) + Nat.fib (2 * j) * φ := by
  cases j with
  | zero => simp [sqPowConst]
  | succ i =>
    have h := goldenRatio_mul_fib_succ_add_fib (2 * i + 1)
    rw [← pow_mul, show 2 * (i + 1) = 2 * i + 1 + 1 by ring, ← h, sqPowConst]
    ring

/-- The total dimension by Fibonacci numbers. -/
theorem totalWeight_eq_fib (k : ℕ) :
    totalWeight k = ((∑ j ∈ range k, (2 * sqPowConst j + 2 * sqPowConst (j + 1)) : ℕ) : ℝ) +
      ((∑ j ∈ range k, (2 * Nat.fib (2 * j) + 2 * Nat.fib (2 * (j + 1))) : ℕ) : ℝ) * φ := by
  rw [totalWeight_eq, Nat.cast_sum, Nat.cast_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [sq_pow_goldenRatio, sq_pow_goldenRatio]
  push_cast
  ring

/-- The total dimension is positive. -/
theorem totalWeight_pos {k : ℕ} (hk : 0 < k) : 0 < totalWeight k :=
  sum_pos (fun x _ => pow_pos (pow_pos goldenRatio_pos _) 2) ⟨0, mem_range.2 (by omega)⟩

/-- Equal integer combinations of `1` and the golden ratio are equal coefficientwise. -/
theorem eq_of_add_mul_goldenRatio {a b c d : ℤ} (h : (a : ℝ) + b * φ = c + d * φ) :
    a = c ∧ b = d := by
  have hbd : b = d := by
    by_contra hne
    have h' : (φ : ℝ) * ((b - d : ℤ) : ℝ) = ((c - a : ℤ) : ℝ) := by push_cast; linarith
    exact (goldenRatio_irrational.mul_intCast (sub_ne_zero.2 hne)).ne_int _ h'
  exact ⟨by subst hbd; exact_mod_cast add_right_cancel h, hbd⟩

/-- The dimension of natural coefficients is `a + b φ` with natural `a` and `b`. -/
theorem exists_eq_sum_weight (k : ℕ) (v : ℕ → ℕ) :
    ∃ a b : ℕ, ∑ x ∈ range (4 * k), (v x : ℝ) * weight x = a + b * φ := by
  have hpow : ∀ n : ℕ, ∃ a b : ℕ, φ ^ n = (a : ℝ) + b * φ := fun n => by
    induction n with
    | zero => exact ⟨1, 0, by simp⟩
    | succ n ih =>
      obtain ⟨a, b, h⟩ := ih
      refine ⟨b, a + b, ?_⟩
      push_cast
      rw [pow_succ, h]
      linear_combination (b : ℝ) * goldenRatio_sq
  induction range (4 * k) using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp⟩
  | insert x s hx ih =>
    obtain ⟨a, b, h⟩ := ih
    obtain ⟨c, d, h'⟩ := hpow (tCount x)
    refine ⟨v x * c + a, v x * d + b, ?_⟩
    push_cast
    rw [sum_insert hx, h, weight, h']
    ring

/-- The equations of a central element at `k = 5` that are needed. -/
theorem equations_of_isCentral_five {v : ℕ → ℕ} (hv : IsCentral 5 v) :
    (v 3 = v 4 ∧ v 7 = v 8 ∧ v 11 = v 12 ∧ v 15 = v 16 ∧ v 1 = v 6 ∧ v 9 = v 14 ∧ v 5 = v 10) ∧
      v 13 = v 18 ∧ v 1 + v 8 + v 16 = v 17 ∧ v 9 + v 16 = v 17 ∧ v 5 + v 12 = v 18 ∧
        v 2 + v 4 + v 12 = v 18 := by
  simp only [IsCentral] at hv
  have hw := fun w (hw : w < 20) => hv w (by omega)
  simp only [gLeft, gRight, tLeft, tRight, sum_range_succ, sum_range_zero] at hw
  have E0 := hw 0 (by norm_num)
  have E1 := hw 1 (by norm_num)
  have E2 := hw 2 (by norm_num)
  have E3 := hw 3 (by norm_num)
  have E4 := hw 4 (by norm_num)
  have E5 := hw 5 (by norm_num)
  have E6 := hw 6 (by norm_num)
  have E7 := hw 7 (by norm_num)
  have E8 := hw 8 (by norm_num)
  have E9 := hw 9 (by norm_num)
  have E10 := hw 10 (by norm_num)
  have E11 := hw 11 (by norm_num)
  have E12 := hw 12 (by norm_num)
  have E13 := hw 13 (by norm_num)
  have E14 := hw 14 (by norm_num)
  have E15 := hw 15 (by norm_num)
  have E16 := hw 16 (by norm_num)
  have E17 := hw 17 (by norm_num)
  have E18 := hw 18 (by norm_num)
  have E19 := hw 19 (by norm_num)
  simp at E0 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19
  omega

/-- At `k = 5` no central element has dimension `9 + 14 φ`. -/
theorem not_isCentral_five {v : ℕ → ℕ} (hv : IsCentral 5 v) :
    ∑ x ∈ range 20, (v x : ℝ) * weight x ≠ 9 + 14 * φ := by
  intro h
  norm_num [sum_range_succ, weight, tCount] at h
  have h2 : (φ : ℝ) ^ 2 = φ + 1 := goldenRatio_sq
  have h3 : (φ : ℝ) ^ 3 = 2 * φ + 1 := by linear_combination (φ + 1) * h2
  have h4 : (φ : ℝ) ^ 4 = 3 * φ + 2 := by linear_combination (φ ^ 2 + φ + 2) * h2
  have h5 : (φ : ℝ) ^ 5 = 5 * φ + 3 := by linear_combination (φ ^ 3 + φ ^ 2 + 2 * φ + 3) * h2
  rw [h3, h4, h5] at h
  obtain ⟨e1, e2⟩ := eq_of_add_mul_goldenRatio
    (a := (v 0 + v 2 + v 5 + v 7 + v 8 + v 10 + v 9 + v 11 + v 12 + v 14 + 2 * v 13 + 2 * v 15 +
      2 * v 16 + 2 * v 18 + 3 * v 17 + 3 * v 19 : ℕ))
    (b := (v 1 + v 3 + v 4 + v 6 + v 5 + v 7 + v 8 + v 10 + 2 * v 9 + 2 * v 11 + 2 * v 12 +
      2 * v 14 + 3 * v 13 + 3 * v 15 + 3 * v 16 + 3 * v 18 + 5 * v 17 + 5 * v 19 : ℕ))
    (c := 9) (d := 14) (by push_cast; linarith)
  obtain ⟨⟨r1, r2, r3, r4, r5, r6, r7⟩, r8, r9, r10, r11, r12⟩ := equations_of_isCentral_five hv
  have hA : 11 * v 17 + 8 * v 18 + 5 * v 19 + 2 * (v 4 + v 12) = 14 := by omega
  have hB : v 4 + v 12 ≤ v 18 := by omega
  have hC : 5 * v 17 + 6 * v 18 + 3 * v 19 ≤ 9 := by omega
  have h19 : v 19 ≤ 2 := by omega
  have h18 : v 18 ≤ 1 := by omega
  have h17 : v 17 ≤ 1 := by omega
  interval_cases h : v 19 <;> interval_cases h' : v 18 <;> interval_cases h'' : v 17 <;> omega

/-- **No long relation.**  For `k ≥ 4` no central element with natural coefficients has
dimension `D / f`, with `D` the total dimension and `f` the codegree. -/
theorem not_exists_central_of_four_le {k : ℕ} (hk : 4 ≤ k) :
    ¬∃ v : ℕ → ℕ, IsCentral k v ∧
      (∑ x ∈ range (4 * k), (v x : ℝ) * weight x) * codegree k = totalWeight k := by
  rintro ⟨v, hv, heq⟩
  have hD := totalWeight_pos (k := k) (by omega)
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hc1 : 1 - cos (2 * π / k) ≠ 0 := by
    rw [one_sub_cos_eq]
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (sin_angle_pos (by omega)).ne')
  set W := ∑ x ∈ range (4 * k), (v x : ℝ) * weight x
  have hW : W ≠ 0 := fun h => by rw [h, zero_mul] at heq; linarith
  have hWq : IsQuadratic W := isQuadratic_sum _ _ fun x =>
    IsQuadratic.mul ⟨v x, 0, by simp⟩ (isQuadratic_goldenRatio.pow _)
  have hDq : IsQuadratic (totalWeight k) :=
    isQuadratic_sum _ _ fun x => (isQuadratic_goldenRatio.pow _).pow 2
  have hf : codegree k = totalWeight k * W⁻¹ := by rw [← heq]; field_simp
  have hcq : IsQuadratic (cos (2 * π / k)) := by
    have e1 : codegree k * (1 - cos (2 * π / k)) = k * (3 - 2 * cos (2 * π / k)) := by
      rw [codegree, div_mul_cancel₀ _ hc1]
    have hne : 2 * (k : ℝ) - codegree k ≠ 0 := fun h0 => by
      have hf2 : codegree k = 2 * k := by linarith
      rw [hf2] at e1
      exact hk0 (by linarith)
    have e2 : cos (2 * π / k) = (3 * k - codegree k) * (2 * (k : ℝ) - codegree k)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hne]
      linarith
    have hfq : IsQuadratic (codegree k) := hf ▸ hDq.mul hWq.inv
    have h3 : IsQuadratic (3 * (k : ℝ)) := ⟨3 * k, 0, by push_cast; simp⟩
    have h2 : IsQuadratic (2 * (k : ℝ)) := ⟨2 * k, 0, by push_cast; simp⟩
    exact e2 ▸ (h3.sub hfq).mul (h2.sub hfq).inv
  obtain ⟨a, b, hab⟩ := exists_eq_sum_weight k v
  have hbad : ∀ r : ℚ, r ^ 2 ≠ 2 ∧ r ^ 2 ≠ 3 := fun r => by
    have h2 := irrational_sqrt_two
    have h3 : Irrational √3 := by simpa using Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 3)
    refine ⟨fun h => h2 ⟨|r|, ?_⟩, fun h => h3 ⟨|r|, ?_⟩⟩ <;>
      rw [Rat.cast_abs, ← sqrt_sq_eq_abs, ← Rat.cast_pow, h] <;> norm_num
  -- `√m` lies in `ℚ(√5)` for neither `m = 2` nor `m = 3`
  have hroot : ∀ m : ℕ, m = 2 ∨ m = 3 → ¬IsQuadratic √m := by
    rintro m hm ⟨p, q, hpq⟩
    have hsq : (m : ℝ) = (p : ℝ) ^ 2 + 5 * q ^ 2 + 2 * p * q * √5 := by
      linear_combination (√(m : ℝ) + p + q * √5) * hpq - sq_sqrt (Nat.cast_nonneg (α := ℝ) m) +
        (q : ℝ) ^ 2 * mul_self_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    rcases eq_or_ne (2 * p * q) 0 with h0 | h0
    · rcases mul_eq_zero.1 h0 with hp | hq
      · obtain rfl : p = 0 := by simpa using hp
        have : (5 * q) ^ 2 = 5 * (m : ℚ) := by
          exact_mod_cast (show ((5 : ℝ) * q) ^ 2 = 5 * m by push_cast at hsq; linarith)
        have h10 : Irrational √(5 * m : ℕ) := by
          rcases hm with rfl | rfl <;> (rw [irrational_sqrt_natCast_iff]; decide +kernel)
        refine h10 ⟨|5 * q|, ?_⟩
        rw [Rat.cast_abs, ← sqrt_sq_eq_abs, ← Rat.cast_pow, this]
        norm_num
      · subst hq
        have : p ^ 2 = (m : ℚ) := by
          exact_mod_cast (show ((p : ℝ)) ^ 2 = m by push_cast at hsq; linarith)
        rcases hm with rfl | rfl
        · exact (hbad p).1 this
        · exact (hbad p).2 this
    · have h5' : Irrational √5 := by simpa using Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 5)
      exact (h5'.ratCast_mul h0).ne_rat ((m : ℚ) - p ^ 2 - 5 * q ^ 2) (by push_cast; linarith)
  have hφ := goldenRatio_sq
  have hmem := mem_of_totient_le_four (by omega) (totient_le_four_of_isQuadratic_cos (by omega) hcq)
  simp only [mem_insert, mem_singleton] at hmem
  rw [show W = _ from hab] at heq
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try omega
  · -- `k = 4`
    have hc : cos (2 * π / (4 : ℕ)) = 0 := by
      rw [show 2 * π / (4 : ℕ) = π / 2 by push_cast; ring, cos_pi_div_two]
    rw [totalWeight_eq_fib, codegree, hc] at heq
    norm_num [sum_range_succ, sqPowConst, Nat.fib_add_two] at heq
    obtain ⟨-, e⟩ := eq_of_add_mul_goldenRatio (a := 12 * a) (b := 12 * b) (c := 60) (d := 90)
      (by push_cast; linarith)
    omega
  · -- `k = 5`
    have hc : cos (2 * π / (5 : ℕ)) = (φ - 1) / 2 := by
      rw [show 2 * π / (5 : ℕ) = 2 * (π / 5) by push_cast; ring, cos_two_mul, cos_pi_div_five]
      unfold Real.goldenRatio
      linear_combination (1 / 8 : ℝ) * mul_self_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    have hden : (3 : ℝ) - φ ≠ 0 := by linarith [goldenRatio_lt_two]
    rw [totalWeight_eq_fib, codegree, hc,
      show 1 - (φ - 1) / 2 = (3 - φ) / 2 by ring, div_div_eq_mul_div, mul_div_assoc', div_eq_iff hden]
      at heq
    norm_num [sum_range_succ, sqPowConst, Nat.fib_add_two] at heq
    obtain ⟨e1, e2⟩ := eq_of_add_mul_goldenRatio (a := 40 * a - 10 * b) (b := 30 * b - 10 * a)
      (c := 220) (d := 330) (by
        push_cast
        linear_combination heq + (-242 + 10 * (b : ℝ)) * hφ)
    refine not_isCentral_five hv (hab.trans ?_)
    obtain rfl : a = 9 := by omega
    obtain rfl : b = 14 := by omega
    norm_num
  · -- `k = 6`
    have hc : cos (2 * π / (6 : ℕ)) = 1 / 2 := by
      rw [show 2 * π / (6 : ℕ) = π / 3 by push_cast; ring, cos_pi_div_three]
    rw [totalWeight_eq_fib, codegree, hc] at heq
    norm_num [sum_range_succ, sqPowConst, Nat.fib_add_two] at heq
    obtain ⟨-, e⟩ := eq_of_add_mul_goldenRatio (a := 24 * a) (b := 24 * b) (c := 400) (d := 640)
      (by push_cast; linarith)
    omega
  · -- `k = 8`
    refine hroot 2 (.inl rfl) ?_
    have e : √((2 : ℕ) : ℝ) = ((2 : ℚ) : ℝ) * cos (2 * π / (8 : ℕ)) := by
      rw [show 2 * π / (8 : ℕ) = π / 4 by push_cast; ring, cos_pi_div_four]
      push_cast
      ring
    exact e ▸ (isQuadratic_ratCast 2).mul hcq
  · -- `k = 10`
    have hc : cos (2 * π / (10 : ℕ)) = φ / 2 := by
      rw [show 2 * π / (10 : ℕ) = π / 5 by push_cast; ring, cos_pi_div_five]
      unfold Real.goldenRatio
      ring
    have hden : (2 : ℝ) - φ ≠ 0 := by linarith [goldenRatio_lt_two]
    have hf10 : codegree 10 = 20 * (φ + 2) := by
      rw [codegree, hc, show 1 - φ / 2 = (2 - φ) / 2 by ring, div_div_eq_mul_div, div_eq_iff hden]
      push_cast
      linear_combination 20 * hφ
    rw [totalWeight_eq_fib, hf10] at heq
    norm_num [sum_range_succ, sqPowConst, Nat.fib_add_two] at heq
    obtain ⟨-, e⟩ := eq_of_add_mul_goldenRatio (a := 40 * a + 20 * b) (b := 20 * a + 60 * b)
      (c := 18700) (d := 30250) (by push_cast; linear_combination heq - 20 * (b : ℝ) * hφ)
    omega
  · -- `k = 12`
    refine hroot 3 (.inr rfl) ?_
    have e : √((3 : ℕ) : ℝ) = ((2 : ℚ) : ℝ) * cos (2 * π / (12 : ℕ)) := by
      rw [show 2 * π / (12 : ℕ) = π / 6 by push_cast; ring, cos_pi_div_six]
      push_cast
      ring
    exact e ▸ (isQuadratic_ratCast 2).mul hcq

end

end FarTopology.Subfactor.CompositeWord

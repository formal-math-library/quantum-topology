/-
Alternating sums of balanced Gaussian binomial coefficients.
-/
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# Alternating sums of Gaussian binomial coefficients

* `QuantumGroup.sum_neg_one_pow_mul_qBinomial_eq_zero`: the vanishing
  `∑ d ≤ S, (-1)^d v^(c d) [S choose d] = 0` for `c = S - 1 - 2 i`, `i < S`.
* `QuantumGroup.sum_alternating_qBinomial_mul_eq_zero`: the same sums with a further factor
  `[N + d choose r]`, `r < S`, which is a polynomial of degree `r` in `v ^ (±2 d)`.
* `QuantumGroup.sum_alternating_qBinomial_mul_self`: the value of the sum for `r = S`, `c = 1`.
-/

namespace QuantumGroup

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- The alternating sum `∑ d ≤ S, (-1)^d v^(c d) [S choose d] [N + d choose r]`. -/
def alternatingQSum (S r N : ℕ) (c : ℤ) : R :=
  ∑ d ∈ Finset.range (S + 1),
    (-1) ^ d * ((v ^ (c * d) : Rˣ) : R) * qBinomial v S d * qBinomial v (N + d) r

/-- Pascal's rule for the alternating sums in the upper index, for `r = 0`. -/
theorem alternatingQSum_succ_zero (S : ℕ) (c : ℤ) :
    alternatingQSum v (S + 1) 0 0 c =
      (1 - ((v ^ (c - S) : Rˣ) : R)) * alternatingQSum v S 0 0 (c + 1) := by
  unfold alternatingQSum
  simp only [qBinomial_zero_right, mul_one]
  rw [Finset.sum_range_succ' _ (S + 1)]
  simp only [qBinomial_succ_succ' v, mul_add, Finset.sum_add_distrib, qBinomial_zero_right,
    mul_one, pow_zero, Nat.cast_zero, mul_zero, zpow_zero, Units.val_one]
  have h1 : ∑ d ∈ Finset.range (S + 1), (-1 : R) ^ (d + 1) *
        ((v ^ (c * ((d + 1 : ℕ) : ℤ)) : Rˣ) : R) *
          (((v ^ (-((S : ℤ) - d)) : Rˣ) : R) * qBinomial v S d) =
      -((v ^ (c - S) : Rˣ) : R) *
        ∑ d ∈ Finset.range (S + 1),
          (-1) ^ d * ((v ^ ((c + 1) * d) : Rˣ) : R) * qBinomial v S d := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have e := val_zpow_mul_val_zpow v
      (show c * ((d + 1 : ℕ) : ℤ) + -((S : ℤ) - d) = (c - S) + (c + 1) * d by push_cast; ring)
    rw [zpow_add, Units.val_mul] at e
    rw [pow_succ]
    linear_combination (-1 : R) ^ (d + 1) * qBinomial v S d * e
  have h2 : ∑ d ∈ Finset.range (S + 1), (-1 : R) ^ (d + 1) *
        ((v ^ (c * ((d + 1 : ℕ) : ℤ)) : Rˣ) : R) *
          (((v ^ ((d : ℤ) + 1) : Rˣ) : R) * qBinomial v S (d + 1)) + 1 =
      ∑ d ∈ Finset.range (S + 1),
          (-1) ^ d * ((v ^ ((c + 1) * d) : Rˣ) : R) * qBinomial v S d := by
    rw [Finset.sum_range_succ' (fun d => (-1 : R) ^ d * ((v ^ ((c + 1) * d) : Rˣ) : R) *
      qBinomial v S d) S, Finset.sum_range_succ _ S,
      qBinomial_eq_zero_of_lt v (Nat.lt_succ_self S)]
    simp only [mul_zero, add_zero, qBinomial_zero_right, pow_zero, mul_one,
      Nat.cast_zero, zpow_zero, Units.val_one]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    have e := val_zpow_mul_val_zpow v
      (show c * ((d + 1 : ℕ) : ℤ) + ((d : ℤ) + 1) = (c + 1) * ((d + 1 : ℕ) : ℤ) by push_cast; ring)
    linear_combination (-1 : R) ^ (d + 1) * qBinomial v S (d + 1) * e
  linear_combination h1 + h2

/-- `∑ d ≤ S, (-1)^d v^(c d) [S choose d] = 0` for `c = S - 1 - 2 i`, `i < S`. -/
theorem sum_neg_one_pow_mul_qBinomial_eq_zero (S i : ℕ) (hi : i < S) (c : ℤ)
    (hc : c = (S : ℤ) - 1 - 2 * i) : alternatingQSum v S 0 0 c = 0 := by
  induction S generalizing i c with
  | zero => omega
  | succ S ih =>
    rw [alternatingQSum_succ_zero]
    rcases i with _ | i
    · rw [show c - S = 0 by omega, zpow_zero, Units.val_one, sub_self, zero_mul]
    · rw [ih i (by omega) (c + 1) (by omega), mul_zero]

/-- Pascal's rule for the alternating sums in the parameter `N`. -/
theorem alternatingQSum_succ_N (S r N : ℕ) (c : ℤ) :
    alternatingQSum v S (r + 1) (N + 1) c =
      ((v ^ ((r : ℤ) + 1) : Rˣ) : R) * alternatingQSum v S (r + 1) N c +
        ((v ^ (-((N : ℤ) - r)) : Rˣ) : R) * alternatingQSum v S r N (c - 1) := by
  unfold alternatingQSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [show N + 1 + d = (N + d) + 1 by ring, qBinomial_succ_succ' v]
  have e := val_zpow_mul_val_zpow v
    (show c * (d : ℤ) + -(((N + d : ℕ) : ℤ) - r) = -((N : ℤ) - r) + (c - 1) * d by push_cast; ring)
  rw [zpow_add, Units.val_mul] at e
  linear_combination (-1 : R) ^ d * qBinomial v S d * qBinomial v (N + d) r * e

/-- Subset-of-a-subset for Gaussian binomial coefficients:
`[r + t choose j + r] [j + r choose r] = [r + t choose r] [t choose j]`. -/
theorem qBinomial_mul_qBinomial {K : Type*} [Field K] (v : Kˣ)
    (hv : ∀ n : ℕ, qFactorial v n ≠ 0) {r t j : ℕ} (hj : j ≤ t) :
    qBinomial v (r + t) (j + r) * qBinomial v (j + r) r =
      qBinomial v (r + t) r * qBinomial v t j := by
  have h1 := qBinomial_mul_qFactorial v (show j + r ≤ r + t by omega)
  have h2 := qBinomial_mul_qFactorial v (show r ≤ j + r by omega)
  have h3 := qBinomial_mul_qFactorial v (show r ≤ r + t by omega)
  have h4 := qBinomial_mul_qFactorial v hj
  rw [show r + t - (j + r) = t - j by omega] at h1
  rw [show j + r - r = j by omega] at h2
  rw [show r + t - r = t by omega] at h3
  refine mul_right_cancel₀
    (mul_ne_zero (mul_ne_zero (hv r) (hv j)) (hv (t - j))) ?_
  linear_combination (qBinomial v (r + t) (j + r) * qFactorial v (t - j)) * h2 + h1 - h3
    - (qBinomial v (r + t) r * qFactorial v r) * h4

variable {K : Type*} [Field K] (w : Kˣ) (hw : ∀ n : ℕ, qFactorial w n ≠ 0)

include hw

/-- The alternating sums at `N = 0` reduce to the sums with `r = 0`. -/
theorem alternatingQSum_zero_N (S r : ℕ) (hr : r ≤ S) (c : ℤ) :
    alternatingQSum w S r 0 c =
      (-1) ^ r * ((w ^ (c * r) : Kˣ) : K) * qBinomial w S r *
        alternatingQSum w (S - r) 0 0 c := by
  obtain ⟨t, rfl⟩ : ∃ t, S = r + t := ⟨S - r, by omega⟩
  unfold alternatingQSum
  rw [show r + t + 1 = r + (t + 1) by ring, Finset.sum_range_add]
  rw [Finset.sum_eq_zero fun d hd => ?_, zero_add, show r + t - r = t by omega, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have e := qBinomial_mul_qBinomial w hw (r := r) (show j ≤ t by omega)
    rw [zero_add, qBinomial_zero_right, mul_one, show r + j = j + r by ring,
      show c * ((j + r : ℕ) : ℤ) = c * r + c * j by push_cast; ring, zpow_add, Units.val_mul,
      pow_add]
    linear_combination (-1 : K) ^ j * (-1) ^ r * ((w ^ (c * r) : Kˣ) : K) *
      ((w ^ (c * j) : Kˣ) : K) * e
  · rw [Finset.mem_range] at hd
    rw [zero_add, qBinomial_eq_zero_of_lt w hd, mul_zero]

/-- `∑ d ≤ S, (-1)^d v^(c d) [S choose d] [N + d choose r] = 0` for `r < S` and
`c = S - r - 1 - 2 i`, `i < S - r`. -/
theorem sum_alternating_qBinomial_mul_eq_zero (S r N i : ℕ) (hi : r + i < S) (c : ℤ)
    (hc : c = (S : ℤ) - r - 1 - 2 * i) : alternatingQSum w S r N c = 0 := by
  induction r generalizing N i c with
  | zero =>
    have h := sum_neg_one_pow_mul_qBinomial_eq_zero w S i (by omega) c (by omega)
    unfold alternatingQSum at h ⊢
    simp only [qBinomial_zero_right] at h ⊢
    exact h
  | succ r ih =>
    induction N generalizing i c with
    | zero =>
      rw [alternatingQSum_zero_N w hw S (r + 1) (by omega),
        sum_neg_one_pow_mul_qBinomial_eq_zero w (S - (r + 1)) i (by omega) c (by omega), mul_zero]
    | succ N ihN =>
      rw [alternatingQSum_succ_N, ihN i hi c hc, mul_zero, zero_add,
        ih N (i + 1) (by omega) (c - 1) (by omega), mul_zero]

/-- `∑ d ≤ S, (-1)^d v^d [S choose d] [N + d choose S] = (-1)^S v^(S (N + 1))`. -/
theorem sum_alternating_qBinomial_mul_self (S N : ℕ) :
    alternatingQSum w S S N 1 = (-1) ^ S * ((w ^ ((S : ℤ) * ((N : ℤ) + 1)) : Kˣ) : K) := by
  induction N with
  | zero =>
    rw [alternatingQSum_zero_N w hw S S le_rfl]
    unfold alternatingQSum
    simp
  | succ N ih =>
    rcases S with _ | r
    · simp [alternatingQSum]
    · rw [alternatingQSum_succ_N, ih,
        sum_alternating_qBinomial_mul_eq_zero w hw (r + 1) r N 0 (by omega) (1 - 1) (by omega),
        mul_zero, add_zero]
      have e := val_zpow_mul_val_zpow w
        (show ((r : ℤ) + 1) + ((r + 1 : ℕ) : ℤ) * ((N : ℤ) + 1) =
          ((r + 1 : ℕ) : ℤ) * (((N + 1 : ℕ) : ℤ) + 1) by push_cast; ring)
      linear_combination (-1 : K) ^ (r + 1) * e

end QuantumGroup

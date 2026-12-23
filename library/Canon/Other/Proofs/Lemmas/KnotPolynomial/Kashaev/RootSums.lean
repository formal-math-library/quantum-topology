import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.Rationality.Basic
import Canon.Other.Proofs.QuantumInvariant.HabiroRing
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# Sums of q-Pochhammer symbols at a root of unity

The discrete Fourier transform of the entries of Kashaev's R-matrix in two of their indices: a
threefold sum of reciprocals of q-Pochhammer symbols at a primitive `N`-th root of unity that
reduces, by the q-binomial theorem, to a single product.

## Main results

* `Canon.Kashaev.sum_zpow_mul_rootSum`: the transform.
* `Canon.Kashaev.rootSum_eq`: its inverse.
-/

noncomputable section

open Finset

namespace Canon.Kashaev

open MelvinMorton (gaussian gaussian_zero_right gaussian_eq_zero_of_lt)

section Ring

variable {R : Type*} [CommRing R]

/-- The q-Pochhammer symbol of one more factor. -/
theorem qPochhammer_succ (q : R) (n : ℕ) :
    qPochhammer q (n + 1) = qPochhammer q n * (1 - q ^ (n + 1)) := by
  rw [qPochhammer, qPochhammer, prod_range_succ]

/-- The q-Pochhammer symbol of `a + b` splits after `a` factors. -/
theorem qPochhammer_add (q : R) (a b : ℕ) :
    qPochhammer q (a + b) = qPochhammer q a * ∏ r ∈ range b, (1 - q ^ (a + r + 1)) := by
  rw [qPochhammer, qPochhammer, prod_range_add]

/-- The Gaussian binomial coefficient as a quotient of q-Pochhammer symbols, cleared of
denominators. -/
theorem gaussian_mul_qPochhammer (q : R) : ∀ n k : ℕ, k ≤ n →
    gaussian q n k * (qPochhammer q k * qPochhammer q (n - k)) = qPochhammer q n
  | n, 0, _ => by simp [gaussian_zero_right, qPochhammer]
  | n + 1, k + 1, h => by
    rw [gaussian, Nat.add_sub_add_right, qPochhammer_succ q k, qPochhammer_succ q n]
    have h₁ := gaussian_mul_qPochhammer q n k (by omega)
    rcases Nat.lt_or_ge k n with hk | hk
    · have h₂ := gaussian_mul_qPochhammer q n (k + 1) hk
      rw [qPochhammer_succ q k] at h₂
      have hs : qPochhammer q (n - k) =
          qPochhammer q (n - (k + 1)) * (1 - q ^ (n - k)) := by
        rw [show n - k = (n - (k + 1)) + 1 by omega, qPochhammer_succ]
      have hp : q ^ (k + 1) * q ^ (n - k) = q ^ (n + 1) := by
        rw [← pow_add]; congr 1; omega
      linear_combination (1 - q ^ (k + 1)) * h₁ + q ^ (k + 1) * (1 - q ^ (n - k)) * h₂ +
        (q ^ (k + 1) * gaussian q n (k + 1) * qPochhammer q k * (1 - q ^ (k + 1))) * hs -
        qPochhammer q n * hp
    · rw [gaussian_eq_zero_of_lt q (show n < k + 1 by omega)]
      obtain rfl : k = n := by omega
      linear_combination (1 - q ^ (k + 1)) * h₁

/-- The q-binomial theorem. -/
theorem sum_gaussian_mul_pow (q : R) : ∀ (n : ℕ) (z : R),
    ∑ k ∈ range (n + 1), gaussian q n k * q ^ k.choose 2 * z ^ k =
      ∏ r ∈ range n, (1 + z * q ^ r)
  | 0, z => by simp [gaussian_zero_right]
  | n + 1, z => by
    have ih := sum_gaussian_mul_pow q n (z * q)
    rw [prod_range_succ', pow_zero, mul_one,
      show ∏ r ∈ range n, (1 + z * q ^ (r + 1)) = ∏ r ∈ range n, (1 + z * q * q ^ r) from
        prod_congr rfl fun r _ => by ring, ← ih, sum_range_succ']
    have hc : ∀ k : ℕ, (k + 1).choose 2 = k.choose 2 + k := fun k => by
      rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
    have h : ∀ k, gaussian q (n + 1) (k + 1) * q ^ (k + 1).choose 2 * z ^ (k + 1) =
        z * (gaussian q n k * q ^ k.choose 2 * (z * q) ^ k) +
          gaussian q n (k + 1) * q ^ (k + 1).choose 2 * (z * q) ^ (k + 1) := fun k => by
      rw [gaussian, hc]
      ring
    rw [sum_congr rfl fun k _ => h k, sum_add_distrib, ← mul_sum,
      sum_range_succ (fun k => gaussian q n (k + 1) * q ^ (k + 1).choose 2 * (z * q) ^ (k + 1)),
      gaussian_eq_zero_of_lt q (Nat.lt_succ_self n),
      sum_range_succ' (fun k => gaussian q n k * q ^ k.choose 2 * (z * q) ^ k)]
    simp only [gaussian_zero_right, Nat.choose_zero_succ, pow_zero, zero_mul, add_zero, mul_one]
    ring

end Ring

variable {K : Type*} [Field K] {q : K} {N : ℕ}

/-- The discrete Fourier sum of one Kashaev entry in the indices that fix `y`, over the pairs
`u`, `v` with `y + u + v < N`. -/
def rootSum (q : K) (N i j y : ℕ) : K :=
  ∑ u ∈ range N, ∑ v ∈ range N, if y + u + v < N then
    (N : K) * q ^ ((1 : ℤ) + (y + v) + (y + u) * (y + v) + u * (i + 1) - v * (j + 1)) /
      (qPochhammer q (N - 1 - y - u - v) * qPochhammer q⁻¹ u * qPochhammer q y *
        qPochhammer q⁻¹ v)
  else 0

/-- The value of the transform: an entry of the R-matrix of the `N`-dimensional module in the
variable `q`. -/
def rootCoeff (q : K) (N i j k : ℕ) : K :=
  if k ≤ i ∧ j + k < N then
    q ^ ((1 : ℤ) + i * j + j - j * k) * (qPochhammer q (j + k) * qPochhammer q i) /
      (qPochhammer q j * qPochhammer q k * qPochhammer q (i - k))
  else 0

/-- The symbol in `q⁻¹` is the symbol in `q` up to a signed power. -/
theorem qPochhammer_inv (hq0 : q ≠ 0) (n : ℕ) :
    qPochhammer q⁻¹ n = (-1) ^ n * (q ^ (n + 1).choose 2)⁻¹ * qPochhammer q n := by
  induction n with
  | zero => simp [qPochhammer]
  | succ n ih =>
    rw [qPochhammer_succ, qPochhammer_succ, ih, Nat.choose_succ_succ' (n + 1), Nat.choose_one_right,
      pow_add q (n + 1), inv_pow]
    field_simp
    ring

variable [NeZero N] (hq : IsPrimitiveRoot q N)
include hq

/-- A primitive root is not zero. -/
theorem root_ne_zero : q ≠ 0 :=
  hq.ne_zero (NeZero.ne N)

/-- Exponents of a primitive root count modulo `N`. -/
theorem zpow_eq_zpow {x y : ℤ} (h : (N : ℤ) ∣ x - y) : q ^ x = q ^ y := by
  rw [← sub_add_cancel x y, zpow_add₀ (root_ne_zero hq), (hq.zpow_eq_one_iff_dvd _).2 h, one_mul]

omit [NeZero N] in
/-- Below the order the q-Pochhammer symbol does not vanish. -/
theorem qPochhammer_ne_zero {n : ℕ} (hn : n < N) : qPochhammer q n ≠ 0 :=
  prod_ne_zero_iff.2 fun r hr => sub_ne_zero.2
    (hq.pow_ne_one_of_pos_of_lt r.succ_ne_zero (by have := mem_range.1 hr; omega)).symm

/-- Complementary symbols multiply to `N`. -/
theorem qPochhammer_mul_inv {n : ℕ} (hn : n < N) :
    qPochhammer q (N - 1 - n) * qPochhammer q⁻¹ n = N := by
  induction n with
  | zero =>
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := NeZero.pos N; omega⟩
    rw [Nat.add_sub_cancel, Nat.sub_zero, show qPochhammer q⁻¹ 0 = 1 from rfl, mul_one,
      qPochhammer, hq.prod_one_sub_pow_eq_order, Nat.cast_succ]
  | succ n ih =>
    rw [← ih (by omega), show N - 1 - n = N - 1 - (n + 1) + 1 by omega,
      qPochhammer_succ q (N - 1 - (n + 1)), qPochhammer_succ q⁻¹ n,
      show q⁻¹ ^ (n + 1) = q ^ (N - 1 - (n + 1) + 1) by
        rw [inv_pow]
        refine inv_eq_of_mul_eq_one_right ?_
        rw [← pow_add, show n + 1 + (N - 1 - (n + 1) + 1) = N by omega, hq.pow_eq_one]]
    ring

/-- The two Gaussian coefficients in `q` and `q⁻¹` differ by a power. -/
theorem gaussian_inv {a b : ℕ} (h : a + b < N) :
    gaussian q⁻¹ (a + b) a = (q ^ (a * b))⁻¹ * gaussian q (a + b) a := by
  have h₁ := gaussian_mul_qPochhammer q (a + b) a (by omega)
  have h₂ := gaussian_mul_qPochhammer q⁻¹ (a + b) a (by omega)
  rw [Nat.add_sub_cancel_left] at h₁ h₂
  rw [qPochhammer_inv (root_ne_zero hq), qPochhammer_inv (root_ne_zero hq),
    qPochhammer_inv (root_ne_zero hq)] at h₂
  have hc : (a + b + 1).choose 2 = (a + 1).choose 2 + (b + 1).choose 2 + a * b := by
    clear * - a b
    induction b with
    | zero => simp
    | succ b ih =>
      have e : ∀ m : ℕ, (m + 1).choose 2 = m.choose 2 + m := fun m => by
        rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
      rw [show a + (b + 1) + 1 = a + b + 1 + 1 by omega, e (a + b + 1), e (b + 1), ih,
        Nat.mul_succ]
      omega
  rw [hc, ← h₁, pow_add, pow_add, pow_add] at h₂
  have := root_ne_zero hq
  have := qPochhammer_ne_zero hq (show a < N by omega)
  have := qPochhammer_ne_zero hq (show b < N by omega)
  field_simp at h₂ ⊢
  linear_combination h₂

/-- Pairs of indices that add up to less than `N` turn a Gaussian coefficient round. -/
theorem gaussian_add_eq {v m : ℕ} (h : v + m < N) :
    gaussian q (v + m) v =
      (-1) ^ v * q ^ (m * v + (v + 1).choose 2) * gaussian q (N - 1 - m) v := by
  have h₁ := gaussian_mul_qPochhammer q (v + m) v (by omega)
  have h₂ := gaussian_mul_qPochhammer q (N - 1 - m) v (by omega)
  rw [Nat.add_sub_cancel_left] at h₁
  have h₃ := qPochhammer_mul_inv hq (show m < N by omega)
  have h₄ := qPochhammer_mul_inv hq h
  rw [show N - 1 - m - v = N - 1 - (v + m) by omega] at h₂
  rw [qPochhammer_inv (root_ne_zero hq)] at h₃ h₄
  have hc : (v + m + 1).choose 2 = (m + 1).choose 2 + (m * v + (v + 1).choose 2) := by
    clear * - v m
    induction v with
    | zero => simp
    | succ v ih =>
      have e : ∀ n : ℕ, (n + 1).choose 2 = n.choose 2 + n := fun n => by
        rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
      rw [show v + 1 + m + 1 = v + m + 1 + 1 by omega, e (v + m + 1), e (v + 1), ih, Nat.mul_succ]
      omega
  rw [hc, pow_add q, pow_add (-1 : K), ← h₃, ← h₂, ← h₁] at h₄
  have := root_ne_zero hq
  have := qPochhammer_ne_zero hq (show v < N by omega)
  have := qPochhammer_ne_zero hq (show m < N by omega)
  have := qPochhammer_ne_zero hq (show N - 1 - (v + m) < N by omega)
  field_simp at h₄
  refine mul_left_cancel₀ (pow_ne_zero v (neg_ne_zero.2 one_ne_zero : (-1 : K) ≠ 0)) ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_pow]
  linear_combination h₄

/-- The summand of the transform splits into two Gaussian coefficients. -/
theorem rootTerm_eq {y u v : ℕ} (i j : ℕ) (e : ℤ) (h : y + u + v < N) :
    q ^ (-(e * y)) *
        ((N : K) * q ^ ((1 : ℤ) + (y + v) + (y + u) * (y + v) + u * (i + 1) - v * (j + 1)) /
          (qPochhammer q (N - 1 - y - u - v) * qPochhammer q⁻¹ u * qPochhammer q y *
            qPochhammer q⁻¹ v)) =
      q * (gaussian q (v + (y + u)) v * (q ^ (-(j : ℤ))) ^ v) *
        ((q ^ ((i + 1 : ℕ) : ℤ)) ^ (y + u) * (gaussian q⁻¹ (y + u) y * q⁻¹ ^ y.choose 2 *
          (-(q ^ ((y + u : ℕ) - e - (i + 1)))) ^ y)) := by
  have hq0 := root_ne_zero hq
  have hN := qPochhammer_mul_inv hq h
  rw [show N - 1 - y - u - v = N - 1 - (y + u + v) by omega]
  rw [← hN]
  have hx := qPochhammer_ne_zero hq (show N - 1 - (y + u + v) < N by omega)
  have h₁ := gaussian_mul_qPochhammer q⁻¹ (v + (y + u)) v (by omega)
  have h₂ := gaussian_mul_qPochhammer q⁻¹ (y + u) y (by omega)
  rw [Nat.add_sub_cancel_left] at h₁ h₂
  rw [show y + u + v = v + (y + u) by omega, ← h₁, ← h₂,
    gaussian_inv hq (show v + (y + u) < N by omega)]
  have hy := qPochhammer_ne_zero hq (show y < N by omega)
  have hu := qPochhammer_ne_zero hq.inv (show u < N by omega)
  have hv := qPochhammer_ne_zero hq.inv (show v < N by omega)
  rw [show v + (y + u) = y + u + v by omega] at *
  rw [qPochhammer_inv hq0 y]
  have hc : y.choose 2 + y = (y + 1).choose 2 := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
  have hpow : q ^ (-(e * y)) *
        q ^ ((1 : ℤ) + (y + v) + (y + u) * (y + v) + u * (i + 1) - v * (j + 1)) *
        (q ^ (v * (y + u)))⁻¹ * ((-1) ^ y * (q ^ (y + 1).choose 2)⁻¹) =
      q * (q ^ (-(j : ℤ))) ^ v * (q ^ ((i + 1 : ℕ) : ℤ)) ^ (y + u) * q⁻¹ ^ y.choose 2 *
          (-(q ^ ((y + u : ℕ) - e - (i + 1)))) ^ y := by
    rw [← hc, neg_pow (q ^ _)]
    simp only [← zpow_natCast q, inv_pow, ← zpow_neg, ← zpow_natCast (q ^ (_ : ℤ)), ← zpow_mul]
    have h1 : q * q ^ (-(j : ℤ) * v) = q ^ (1 + -(j : ℤ) * v) := by
      rw [zpow_add₀ hq0, zpow_one]
    rw [h1]
    calc _ = (-1 : K) ^ y * q ^ ((-(e * y)) +
          ((1 : ℤ) + (y + v) + (y + u) * (y + v) + u * (i + 1) - v * (j + 1)) +
          -((v * (y + u) : ℕ) : ℤ) + -((y.choose 2 + y : ℕ) : ℤ)) := by
          rw [zpow_add₀ hq0, zpow_add₀ hq0, zpow_add₀ hq0]
          ring
      _ = (-1 : K) ^ y * q ^ ((1 + -(j : ℤ) * v) + ((i + 1 : ℕ) : ℤ) * (y + u : ℕ) +
          -(y.choose 2 : ℤ) + ((y + u : ℕ) - e - (i + 1)) * y) := by
          congr 2
          push_cast
          ring
      _ = _ := by
          rw [zpow_add₀ hq0, zpow_add₀ hq0, zpow_add₀ hq0]
          ring
  generalize gaussian q⁻¹ (y + u) y = G
  generalize qPochhammer q⁻¹ u = U at hu ⊢
  generalize qPochhammer q⁻¹ v = V at hv ⊢
  field_simp
  field_simp at hpow
  linear_combination hpow * gaussian q (y + u + v) v * G

omit hq [NeZero N] in
/-- Three indices of sum below `N` by their two partial sums. -/
theorem sum_simplex (f : ℕ → ℕ → ℕ → K) :
    ∑ y ∈ range N, ∑ u ∈ range N, ∑ v ∈ range N, (if y + u + v < N then f y u v else 0) =
      ∑ m ∈ range N, ∑ y ∈ range (m + 1), ∑ v ∈ range (N - m), f y (m - y) v := by
  have h₁ : ∀ y ∈ range N, ∑ u ∈ range N, ∑ v ∈ range N,
      (if y + u + v < N then f y u v else 0) =
      ∑ m ∈ range N, if y ≤ m then ∑ v ∈ range (N - m), f y (m - y) v else 0 := fun y hy => by
    rw [← sum_filter]
    refine (sum_subset (s₁ := range (N - y)) (range_subset_range.2 (by omega)) fun u hu hu' =>
      sum_eq_zero fun v _ => if_neg ?_).symm.trans ?_
    · simp only [mem_range] at hu hu'; omega
    refine sum_nbij' (· + y) (· - y) (fun u hu => ?_) (fun m hm => ?_) (fun u _ => by simp)
      (fun m hm => ?_) fun u hu => ?_
    · simp only [mem_range] at hu
      simp only [mem_filter, mem_range]
      omega
    · simp only [mem_filter, mem_range] at hm ⊢
      omega
    · simp only [mem_filter] at hm
      omega
    · simp only [mem_range] at hu
      rw [Nat.add_sub_cancel, ← sum_filter]
      refine sum_congr (Finset.ext fun v => ?_) fun _ _ => rfl
      simp only [mem_filter, mem_range]
      omega
  rw [sum_congr rfl h₁, sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [← sum_filter]
  refine sum_congr (Finset.ext fun y => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_range] at hm ⊢
  omega

/-- The transform as a single sum of products. -/
theorem sum_zpow_mul_rootSum_eq (i j : ℕ) (e : ℤ) :
    ∑ y ∈ range N, q ^ (-(e * y)) * rootSum q N i j y =
      q * ∑ m ∈ range N, q ^ ((i + 1) * m : ℤ) *
        (∏ r ∈ range m, (1 - q ^ ((m : ℤ) - e - (i + 1) - r))) *
        ∏ r ∈ range (N - 1 - m), (1 - q ^ ((m : ℤ) + 1 - j + r)) := by
  have hq0 := root_ne_zero hq
  unfold rootSum
  simp only [mul_sum, mul_ite, mul_zero]
  rw [sum_simplex]
  refine sum_congr rfl fun m hm => ?_
  have hm' : m < N := mem_range.1 hm
  have hterm : ∀ y ∈ range (m + 1), ∀ v ∈ range (N - m), _ = _ := fun y hy v hv =>
    rootTerm_eq hq (y := y) (u := m - y) (v := v) i j e
      (by simp only [mem_range] at hy hv; omega)
  rw [sum_congr rfl fun y hy => sum_congr rfl fun v hv => hterm y hy v hv, sum_comm]
  have hy' : ∀ y ∈ range (m + 1), y + (m - y) = m := fun y hy => by
    simp only [mem_range] at hy; omega
  rw [sum_congr rfl fun v _ => sum_congr rfl fun y hy => by rw [hy' y hy]]
  rw [← sum_mul_sum, ← mul_sum, ← mul_sum, sum_gaussian_mul_pow]
  have hv : ∀ v ∈ range (N - m), gaussian q (v + m) v * (q ^ (-(j : ℤ))) ^ v =
      gaussian q (N - 1 - m) v * q ^ v.choose 2 * (-(q ^ ((m : ℤ) + 1 - j))) ^ v := fun v hv => by
    rw [gaussian_add_eq hq (by simp only [mem_range] at hv; omega),
      Nat.choose_succ_succ', Nat.choose_one_right,
      neg_pow (q ^ _), sub_eq_add_neg (_ + 1 : ℤ), zpow_add₀ hq0, zpow_add₀ hq0, zpow_natCast,
      zpow_one]
    ring
  rw [sum_congr rfl hv, show range (N - m) = range (N - 1 - m + 1) by congr 1; omega,
    sum_gaussian_mul_pow]
  simp only [neg_mul, ← sub_eq_add_neg, inv_pow]
  rw [show (q ^ ((i + 1 : ℕ) : ℤ)) ^ m = q ^ ((i + 1) * m : ℤ) by
    rw [← zpow_natCast, ← zpow_mul]; push_cast; rfl]
  rw [show ∏ r ∈ range (N - 1 - m), (1 - q ^ ((m : ℤ) + 1 - j) * q ^ r) =
      ∏ r ∈ range (N - 1 - m), (1 - q ^ ((m : ℤ) + 1 - j + r)) from
    prod_congr rfl fun r _ => by rw [zpow_add₀ hq0, zpow_natCast],
    show ∏ r ∈ range m, (1 - q ^ ((m : ℤ) - e - (i + 1)) * (q ^ r)⁻¹) =
      ∏ r ∈ range m, (1 - q ^ ((m : ℤ) - e - (i + 1) - r)) from
    prod_congr rfl fun r _ => by
      rw [sub_eq_add_neg _ (r : ℤ), zpow_add₀ hq0, zpow_neg, zpow_natCast]]
  ring

/-- The transform of the sums is an entry of the R-matrix in the variable `q`. -/
theorem sum_zpow_mul_rootSum {i j k : ℕ} (hi : i < N) (hj : j < N) (hk : k < N) :
    ∑ y ∈ range N, q ^ (-(((j : ℤ) - i + k) * y)) * rootSum q N i j y =
      (N : K) * rootCoeff q N i j k := by
  have hq0 := root_ne_zero hq
  rw [sum_zpow_mul_rootSum_eq hq i j]
  have hz : ∀ {z : ℤ}, (N : ℤ) ∣ z → 1 - q ^ z = 0 := fun h =>
    sub_eq_zero.2 ((hq.zpow_eq_one_iff_dvd _).2 h).symm
  have hlow : ∀ m ∈ range N, m < j →
      ∏ r ∈ range (N - 1 - m), (1 - q ^ ((m : ℤ) + 1 - j + r)) = 0 := fun m hm h =>
    prod_eq_zero (i := j - m - 1) (mem_range.2 (by omega))
      (hz (by rw [show (m : ℤ) + 1 - j + (j - m - 1 : ℕ) = 0 by omega]; exact dvd_zero _))
  unfold rootCoeff
  by_cases hjk : j + k < N
  swap
  · rw [if_neg (by omega), mul_zero, sum_eq_zero, mul_zero]
    intro m hm
    rcases Nat.lt_or_ge m j with h | h
    · rw [hlow m hm h, mul_zero]
    · rw [prod_eq_zero (i := m + N - (j + k + 1)) (mem_range.2 (by omega))
        (hz ⟨-1, by omega⟩), mul_zero, zero_mul]
  rw [← sum_subset (s₁ := Ico j (j + k + 1)) (fun m hm => by
      simp only [mem_Ico, mem_range] at hm ⊢; omega) fun m hm hm' => by
      simp only [mem_Ico, not_and, not_lt] at hm'
      rcases Nat.lt_or_ge m j with h | h
      · rw [hlow m hm h, mul_zero]
      · have := hm' h
        rw [prod_eq_zero (i := m - (j + k + 1)) (mem_range.2 (by omega))
          (hz (by
            rw [show (m : ℤ) - ((j : ℤ) - i + k) - (i + 1) - (m - (j + k + 1) : ℕ) = 0 by omega]
            exact dvd_zero _)), mul_zero, zero_mul],
    sum_Ico_eq_sum_range, show j + k + 1 - j = k + 1 by omega]
  have hterm : ∀ t ∈ range (k + 1),
      q ^ (((i : ℤ) + 1) * (j + t : ℕ)) *
        (∏ r ∈ range (j + t), (1 - q ^ (((j + t : ℕ) : ℤ) - ((j : ℤ) - i + k) - (i + 1) - r))) *
        ∏ r ∈ range (N - 1 - (j + t)), (1 - q ^ (((j + t : ℕ) : ℤ) + 1 - j + r)) =
      q ^ (((i : ℤ) + 1) * j) * (qPochhammer q⁻¹ (j + k) * qPochhammer q (N - 1 - j)) *
        ((-1) ^ k * q ^ (k + 1).choose 2 / qPochhammer q k) *
        (gaussian q k t * q ^ t.choose 2 * (-(q ^ ((i : ℤ) + 1 - k))) ^ t) := by
    intro t ht
    have ht' : t ≤ k := by simp only [mem_range] at ht; omega
    have h₁ := qPochhammer_add q⁻¹ (k - t) (j + t)
    rw [show k - t + (j + t) = j + k by omega] at h₁
    have h₂ := qPochhammer_add q t (N - 1 - (j + t))
    rw [show t + (N - 1 - (j + t)) = N - 1 - j by omega] at h₂
    rw [h₁, h₂, prod_congr (s₁ := range (j + t)) rfl fun (r : ℕ) _ => show 1 - q ^
          (((j + t : ℕ) : ℤ) - ((j : ℤ) - i + k) - (i + 1) - r) = 1 - q⁻¹ ^ (k - t + r + 1) by
        rw [inv_pow, ← zpow_natCast, ← zpow_neg]
        congr 2
        push_cast [Nat.cast_sub ht']
        ring,
      prod_congr (s₁ := range (N - 1 - (j + t))) rfl fun (r : ℕ) _ =>
          show 1 - q ^ (((j + t : ℕ) : ℤ) + 1 - j + r) =
          1 - q ^ (t + r + 1) by
        rw [← zpow_natCast q (t + r + 1)]; congr 2; push_cast; ring]
    have hg := gaussian_mul_qPochhammer q k t ht'
    have h₃ := qPochhammer_inv (q := q) hq0 (k - t)
    have hc : ∀ a : ℕ, a ≤ k → ((k - a + 1).choose 2 : ℤ) =
        (k + 1).choose 2 - k * a + a.choose 2 := by
      intro a
      induction a with
      | zero => simp
      | succ a ih =>
        intro ha
        have h := ih (by omega)
        rw [show k - a + 1 = k - (a + 1) + 1 + 1 by omega, Nat.choose_succ_succ',
          Nat.choose_one_right] at h
        rw [Nat.choose_succ_succ' a, Nat.choose_one_right]
        push_cast [Nat.cast_sub ha] at h ⊢
        linear_combination h
    rw [h₃, ← hg, neg_pow (q ^ _)]
    have := qPochhammer_ne_zero hq (show t < N by omega)
    have := qPochhammer_ne_zero hq (show k - t < N by omega)
    have := gaussian_mul_qPochhammer q k t ht' ▸ qPochhammer_ne_zero hq hk
    have hg0 : gaussian q k t ≠ 0 := left_ne_zero_of_mul this
    have hsign : (-1 : K) ^ k = (-1) ^ (k - t) * (-1) ^ t := by
      rw [← pow_add, Nat.sub_add_cancel ht']
    have hpow : q ^ (((i : ℤ) + 1) * (j + t : ℕ)) * q ^ (k - t + 1).choose 2 =
        q ^ (((i : ℤ) + 1) * j) * q ^ (k + 1).choose 2 * q ^ t.choose 2 *
          (q ^ ((i : ℤ) + 1 - k)) ^ t := by
      simp only [← zpow_natCast q, ← zpow_natCast (q ^ (_ : ℤ)), ← zpow_mul, ← zpow_add₀ hq0]
      rw [hc t ht']
      congr 1
      push_cast
      ring
    rw [hsign]
    generalize ∏ r ∈ range (j + t), (1 - q⁻¹ ^ (k - t + r + 1)) = P₁
    generalize ∏ r ∈ range (N - 1 - (j + t)), (1 - q ^ (t + r + 1)) = P₂
    field_simp
    simp only [← pow_mul, pow_mul', neg_one_sq, one_pow, mul_one]
    linear_combination P₁ * P₂ * hpow
  rw [sum_congr rfl hterm, ← mul_sum, sum_gaussian_mul_pow]
  simp only [neg_mul, ← sub_eq_add_neg]
  by_cases hki : k ≤ i
  swap
  · rw [if_neg (by omega), mul_zero, prod_eq_zero (i := k - i - 1) (mem_range.2 (by omega))
      (by rw [← zpow_natCast q (k - i - 1), ← zpow_add₀ hq0,
            show (i : ℤ) + 1 - k + (k - i - 1 : ℕ) = 0 by omega, zpow_zero, sub_self]),
      mul_zero, mul_zero]
  have hprod : ∏ r ∈ range k, (1 - q ^ ((i : ℤ) + 1 - k) * q ^ r) =
      ∏ r ∈ range k, (1 - q ^ (i - k + r + 1)) := prod_congr rfl fun r _ => by
    rw [← zpow_natCast q r, ← zpow_add₀ hq0, ← zpow_natCast q (i - k + r + 1)]
    congr 2
    omega
  have hsplit := qPochhammer_add q (i - k) k
  rw [Nat.sub_add_cancel hki] at hsplit
  rw [if_pos ⟨hki, hjk⟩, hprod, hsplit, ← qPochhammer_mul_inv hq hj,
    qPochhammer_inv hq0 (j + k), qPochhammer_inv hq0 j]
  have hc : (j + k + 1).choose 2 = (j + 1).choose 2 + (k + 1).choose 2 + j * k := by
    clear * - j k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : ∀ m : ℕ, (m + 1).choose 2 = m.choose 2 + m := fun m => by
        rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
      rw [show j + (k + 1) + 1 = j + k + 1 + 1 by omega, e (j + k + 1), e (k + 1), ih, Nat.mul_succ]
      omega
  have hsign : (-1 : K) ^ (j + k) * (-1) ^ k = (-1) ^ j := by
    rw [← pow_add, show j + k + k = j + 2 * k by omega, pow_add, pow_mul, neg_one_sq, one_pow,
      mul_one]
  have hpow : q ^ ((1 : ℤ) + i * j + j - j * k) =
      q * q ^ (((i : ℤ) + 1) * j) * (q ^ (j * k))⁻¹ := by
    rw [← zpow_natCast q (j * k), ← zpow_neg, ← zpow_one_add₀ hq0, ← zpow_add₀ hq0]
    congr 1
    push_cast
    ring
  rw [hpow, hc, pow_add, pow_add]
  have := qPochhammer_ne_zero hq hj
  have := qPochhammer_ne_zero hq hk
  have := qPochhammer_ne_zero hq (show i - k < N by omega)
  generalize ∏ r ∈ range k, (1 - q ^ (i - k + r + 1)) = P
  field_simp
  have hk2 : (-1 : K) ^ (k * 2) = 1 := by rw [pow_mul', neg_one_sq, one_pow]
  linear_combination qPochhammer q (N - 1 - j) * qPochhammer q (j + k) * P * hsign +
    qPochhammer q (N - 1 - j) * qPochhammer q (j + k) * P *
      (q ^ (k + 1).choose 2 * q ^ (j + 1).choose 2 - (-1) ^ j) *
        hk2

omit hq [NeZero N] in
/-- The geometric sum of a root of unity that is not `1` vanishes. -/
theorem sum_range_pow_eq_zero {x : K} (hN : x ^ N = 1) (hx : x ≠ 1) :
    ∑ k ∈ range N, x ^ k = 0 := by
  rw [geom_sum_eq hx, hN, sub_self, zero_div]

/-- The inverse of the transform. -/
theorem rootSum_eq {i j y : ℕ} (hi : i < N) (hj : j < N) (hy : y < N) :
    rootSum q N i j y =
      ∑ k ∈ range N, rootCoeff q N i j k * q ^ (((j : ℤ) - i + k) * y) := by
  have hq0 := root_ne_zero hq
  have := hq.neZero'
  refine mul_left_cancel₀ (NeZero.ne (N : K)) ?_
  rw [mul_sum, sum_congr rfl fun k hk => show (N : K) * (rootCoeff q N i j k *
      q ^ (((j : ℤ) - i + k) * y)) = ∑ y' ∈ range N, q ^ (((j : ℤ) - i + k) * (y - y')) *
        rootSum q N i j y' by
      rw [← mul_assoc, ← sum_zpow_mul_rootSum hq hi hj (mem_range.1 hk), sum_mul]
      refine sum_congr rfl fun y' _ => ?_
      rw [mul_right_comm, ← zpow_add₀ hq0]
      congr 2
      ring,
    sum_comm]
  simp only [← sum_mul]
  rw [sum_eq_single y]
  · simp
  · intro y' hy' hne
    have hfac : ∀ k : ℕ, q ^ (((j : ℤ) - i + k) * (y - y')) =
        q ^ (((j : ℤ) - i) * (y - y')) * (q ^ ((y : ℤ) - y')) ^ k := fun k => by
      rw [← zpow_natCast (q ^ _), ← zpow_mul, ← zpow_add₀ hq0]
      congr 1
      ring
    simp only [hfac, ← mul_sum]
    rw [sum_range_pow_eq_zero, mul_zero, zero_mul]
    · rw [← zpow_natCast (q ^ _), ← zpow_mul, hq.zpow_eq_one_iff_dvd]
      exact dvd_mul_left _ _
    · rw [ne_eq, hq.zpow_eq_one_iff_dvd]
      rintro ⟨c, hc⟩
      have := mem_range.1 hy'
      have hlt : |(y : ℤ) - y'| < N := abs_lt.2 ⟨by omega, by omega⟩
      have := Int.eq_zero_of_abs_lt_dvd ⟨c, hc⟩ hlt
      omega
  · exact fun h => absurd (mem_range.2 hy) h

end Canon.Kashaev

end

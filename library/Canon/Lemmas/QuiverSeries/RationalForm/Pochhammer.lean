import Canon.Algebra.BigOperators.QPochhammer
import Canon.Algebra.BigOperators.QPochhammerSymbol
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Splitting one coefficient of a finite q-Pochhammer symbol

For a field with a parameter `p` that is no root of unity, `pochCoeff p n u` is the coefficient of
`z ^ u` in `(z; p)_n`. Cutting `(z; p)_n` along a composition `n = d_1 + ⋯ + d_m` expands
`pochCoeff p n u / ∏ (p; p)_{d_i}` over the ways of splitting every part in two. This is the
identity behind the rewriting of almost quiver forms as quiver forms.
-/

open Finset

namespace QuiverSeries

variable {K : Type*} [Field K]

/-- The coefficient of `z ^ u` in `(z; p)_n`, in closed form. -/
noncomputable def pochCoeff (p : K) (n u : ℕ) : K :=
  if u ≤ n then (-1) ^ u * p ^ u.choose 2 * qPochhammerSelf p n /
    (qPochhammerSelf p u * qPochhammerSelf p (n - u)) else 0

/-- The recursion of `(p; p)_n`. -/
theorem qPochhammerSelf_succ' (p : K) (n : ℕ) :
    qPochhammerSelf p (n + 1) = qPochhammerSelf p n * (1 - p ^ (n + 1)) :=
  Finset.prod_Icc_succ_top (by omega) _

/-- The empty product `(p; p)_0` is one. -/
@[simp] theorem qPochhammerSelf_zero' (p : K) : qPochhammerSelf p 0 = 1 := by
  simp [qPochhammerSelf]

/-- `(p; p)_n` is nonzero when `p` is no root of unity. -/
theorem qPochhammerSelf_ne_zero {p : K} (hp : ∀ n, 0 < n → p ^ n ≠ 1) (n : ℕ) :
    qPochhammerSelf p n ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i hi =>
    sub_ne_zero.2 (hp i (by have := Finset.mem_Icc.1 hi; omega)).symm

/-- The recursion of the coefficients of `(z; p)_n`. -/
theorem pochCoeff_succ_succ {p : K} (hp : ∀ n, 0 < n → p ^ n ≠ 1) (n u : ℕ) :
    pochCoeff p (n + 1) (u + 1) = pochCoeff p n (u + 1) - p ^ n * pochCoeff p n u := by
  have hne := qPochhammerSelf_ne_zero hp
  have h1 : ∀ k, (1 : K) - p ^ (k + 1) ≠ 0 := fun k => sub_ne_zero.2 (hp _ k.succ_pos).symm
  unfold pochCoeff
  rcases lt_trichotomy u n with h | rfl | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega),
      show u + m + 1 + 1 - (u + 1) = m + 1 by omega, show u + m + 1 - (u + 1) = m by omega,
      show u + m + 1 - u = m + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right,
      qPochhammerSelf_succ' p (u + m + 1), qPochhammerSelf_succ' p u,
      qPochhammerSelf_succ' p m, pow_add p u]
    have := hne u; have := hne m; have := h1 u; have := h1 m
    field_simp
    simp only [pow_succ, pow_add]
    ring
  · rw [if_pos le_rfl, if_neg (by omega), if_pos le_rfl, Nat.sub_self, Nat.sub_self,
      qPochhammerSelf_zero', Nat.choose_succ_succ, Nat.choose_one_right, pow_add p u]
    have := hne u; have := hne (u + 1)
    field_simp
    ring
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp

/-- The q-binomial theorem: the coefficients of `(z; p)_n`. -/
theorem qPochhammer_eq_sum_pochCoeff {p : K} (hp : ∀ n, 0 < n → p ^ n ≠ 1) {A : Type*}
    [CommRing A] [Algebra K A] (z : A) (n : ℕ) :
    Ring.qPochhammer z (algebraMap K A p) n =
      ∑ u ∈ range (n + 1), algebraMap K A (pochCoeff p n u) * z ^ u := by
  have hzero : ∀ m, pochCoeff p m 0 = 1 := fun m => by
    simp [pochCoeff, qPochhammerSelf_ne_zero hp m]
  induction n with
  | zero => simp [Ring.qPochhammer, hzero]
  | succ n ih =>
    have htop : ∑ u ∈ range (n + 1), algebraMap K A (pochCoeff p n u) * z ^ u =
        ∑ u ∈ range (n + 2), algebraMap K A (pochCoeff p n u) * z ^ u := by
      rw [Finset.sum_range_succ _ (n + 1)]
      simp [pochCoeff]
    rw [show Ring.qPochhammer z (algebraMap K A p) (n + 1) =
        Ring.qPochhammer z (algebraMap K A p) n * (1 - z * algebraMap K A p ^ n) from
      Finset.prod_range_succ _ _, ih, mul_sub, mul_one]
    nth_rewrite 1 [htop]
    rw [Finset.sum_mul, Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ' _ (n + 1), hzero,
      hzero]
    have hstep : ∀ u, algebraMap K A (pochCoeff p (n + 1) (u + 1)) * z ^ (u + 1) =
        algebraMap K A (pochCoeff p n (u + 1)) * z ^ (u + 1) -
          algebraMap K A (pochCoeff p n u) * z ^ u * (z * algebraMap K A p ^ n) := fun u => by
      rw [pochCoeff_succ_succ hp, map_sub, map_mul, map_pow]
      ring
    simp only [hstep, Finset.sum_sub_distrib]
    ring

/-- Cutting a q-Pochhammer symbol after its first `m` factors. -/
theorem qPochhammer_add {R : Type*} [CommRing R] (x p : R) (m n : ℕ) :
    Ring.qPochhammer x p (m + n) = Ring.qPochhammer x p m * Ring.qPochhammer (x * p ^ m) p n := by
  simp only [Ring.qPochhammer, Finset.prod_range_add, pow_add, mul_assoc]

/-- The quotient of two values of `(p; p)_n` is a q-Pochhammer symbol. -/
theorem qPochhammerSelf_add (p : K) (m n : ℕ) :
    qPochhammerSelf p (m + n) = qPochhammerSelf p m * Ring.qPochhammer (p ^ (m + 1)) p n := by
  induction n with
  | zero => simp [Ring.qPochhammer]
  | succ n ih =>
    rw [← Nat.add_assoc, qPochhammerSelf_succ', ih,
      show Ring.qPochhammer (p ^ (m + 1)) p (n + 1) =
        Ring.qPochhammer (p ^ (m + 1)) p n * (1 - p ^ (m + 1) * p ^ n) from
      Finset.prod_range_succ _ _, ← pow_add, show m + 1 + n = m + n + 1 by omega]
    ring

/-- Cutting a q-Pochhammer symbol along a composition of its length. -/
theorem qPochhammer_sum {R : Type*} [CommRing R] (p : R) :
    ∀ {m : ℕ} (z : R) (d : Fin m → ℕ), Ring.qPochhammer z p (∑ i, d i) =
      ∏ i, Ring.qPochhammer (z * p ^ (∑ l ∈ univ.filter (· < i), d l)) p (d i) := by
  intro m
  induction m with
  | zero => intro z d; simp [Ring.qPochhammer]
  | succ m ih =>
    intro z d
    rw [Fin.sum_univ_succ, qPochhammer_add, Fin.prod_univ_succ, ih _ fun i => d i.succ]
    congr 1
    · simp [Finset.filter_false_of_mem]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_assoc z, ← pow_add, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
      simp

/-- The coefficient of `z ^ u` in `(z; p)_n` over a composition of `n`: a sum over the ways of
splitting every part, weighted by a power of `p` that is bilinear in the parts. -/
theorem pochCoeff_sum {p : K} (hp : ∀ n, 0 < n → p ^ n ≠ 1) {m : ℕ} (d : Fin m → ℕ) (u : ℕ) :
    pochCoeff p (∑ i, d i) u =
      ∑ c ∈ (Fintype.piFinset fun i => range (d i + 1)).filter (fun c => ∑ i, c i = u),
        ∏ i, pochCoeff p (d i) (c i) * p ^ (c i * ∑ l ∈ univ.filter (· < i), d l) := by
  have h := qPochhammer_sum (algebraMap K (Polynomial K) p) Polynomial.X d
  rw [qPochhammer_eq_sum_pochCoeff hp] at h
  rw [Finset.prod_congr rfl fun i _ => qPochhammer_eq_sum_pochCoeff hp
    (Polynomial.X * algebraMap K (Polynomial K) p ^ _) (d i)] at h
  simp only [Finset.prod_univ_sum, mul_pow, ← pow_mul, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Polynomial.algebraMap_eq] at h
  have h' := congrArg (Polynomial.coeff · u) h
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    ← Polynomial.C_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range] at h'
  rw [Finset.sum_filter]
  refine Eq.trans ?_ (h'.trans (Finset.sum_congr rfl fun c _ => ?_))
  · split_ifs with hu
    · rfl
    · rw [pochCoeff, if_neg (by omega)]
  · rw [← map_prod, mul_comm (Polynomial.X ^ _), ← mul_assoc, ← map_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hc : ∑ i, c i = u
    · simp [hc, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_comm]
    · simp [hc, Ne.symm hc]

/-- The number of pairs in a disjoint union. -/
theorem add_choose_two (a b : ℕ) : (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ, Nat.choose_one_right, ih, Nat.choose_succ_succ b,
      Nat.choose_one_right]
    ring

/-- The number of pairs in a disjoint union of ordered parts. -/
theorem sum_choose_two : ∀ {m : ℕ} (c : Fin m → ℕ), (∑ i, c i).choose 2 =
    ∑ i, ((c i).choose 2 + c i * ∑ l with l < i, c l) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro c
    rw [Fin.sum_univ_succ, add_choose_two, ih, Fin.sum_univ_succ]
    have : ∀ i : Fin m, ∑ l with l < i.succ, c l = c 0 + ∑ l with l < i, c l.succ := fun i => by
      rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
      simp
    simp only [this, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    simp [mul_comm]
    ring

/-- The Gaussian binomial coefficient of a composition: a sum over the ways of splitting every
part, weighted by a power of `p` that counts inversions. -/
theorem qPochhammerSelf_div_sum {p : K} (hp : ∀ n, 0 < n → p ^ n ≠ 1) (hp0 : p ≠ 0) {m : ℕ}
    (d : Fin m → ℕ) {u v : ℕ} (h : u + v = ∑ i, d i) :
    qPochhammerSelf p (u + v) / (qPochhammerSelf p u * qPochhammerSelf p v) =
      ∑ c ∈ (Fintype.piFinset fun i => range (d i + 1)).filter (fun c => ∑ i, c i = u),
        ∏ i, qPochhammerSelf p (d i) / (qPochhammerSelf p (c i) * qPochhammerSelf p (d i - c i)) *
          p ^ (c i * ∑ l with l < i, (d l - c l)) := by
  have hne := mul_ne_zero (pow_ne_zero u (neg_ne_zero.2 (one_ne_zero (α := K))))
    (pow_ne_zero (u.choose 2) hp0)
  have key := pochCoeff_sum hp d u
  rw [pochCoeff, if_pos (by omega), ← h, Nat.add_sub_cancel_left, mul_div_assoc] at key
  refine mul_left_cancel₀ hne (key.trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  simp only [mem_filter, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff] at hc
  obtain ⟨hc, rfl⟩ := hc
  rw [sum_choose_two, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have : ∑ l with l < i, d l = (∑ l with l < i, c l) + ∑ l with l < i, (d l - c l) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => (Nat.add_sub_cancel' (hc l)).symm
  rw [pochCoeff, if_pos (hc i), this, mul_add, pow_add, pow_add]
  ring

end QuiverSeries

import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The quantum dilogarithm of a noncommutative power series

For a field `k`, an element `q` of `k` and an algebra `A` over `k`, which need not be commutative,
the quantum dilogarithm `Ψ(x) = ∏_{r ≥ 1} (1 + q ^ (2r - 1) x)⁻¹` of a power series `x` over `A`
without constant term is the series `∑ c m • x ^ m`, with `c 0 = 1` and
`c (m + 1) = q / (q ^ (2 (m + 1)) - 1) * c m`. Three identities hold for it:

* `dilog_add`: `Ψ(u + v) = Ψ(u) Ψ(v)` if `v u = q² u v`;
* `dilog_mul_conj`: `Ψ(v) u = (u + w) Ψ(v)` if `v u - u v = (q - q⁻¹) w` and `v w = q² w v`;
* `dilog_pentagon`: then, if also `w u = q² u w`, the pentagon relation
  `Ψ(v) Ψ(u) = Ψ(u) Ψ(w) Ψ(v)`.
-/

open Finset PowerSeries

namespace NoncommutativeDilog

variable {k : Type*} [Field k] (q : k)

/-- The coefficient of `x ^ m` in the quantum dilogarithm `Ψ(x)` at the parameter `q`. -/
def dilogCoeff : ℕ → k
  | 0 => 1
  | m + 1 => q / (q ^ (2 * (m + 1)) - 1) * dilogCoeff m

/-- The coefficient of `x ^ 0` in the quantum dilogarithm is `1`. -/
@[simp] theorem dilogCoeff_zero : dilogCoeff q 0 = 1 := by rw [dilogCoeff]

variable {q}

/-- The difference equation of the coefficients of the quantum dilogarithm. -/
theorem dilogCoeff_succ (hq : ∀ m : ℕ, 0 < m → q ^ (2 * m) ≠ 1) (m : ℕ) :
    (q ^ (2 * (m + 1)) - 1) * dilogCoeff q (m + 1) = q * dilogCoeff q m := by
  have h : q ^ (2 * (m + 1)) - 1 ≠ 0 := sub_ne_zero.2 (hq _ m.succ_pos)
  rw [dilogCoeff]
  field_simp

variable {A : Type*} [Ring A] [Algebra k A]

/-- A power of a series without constant term has no coefficients below the exponent. -/
theorem coeff_pow_eq_zero {x : A⟦X⟧} (hx : constantCoeff x = 0) :
    ∀ {m n : ℕ}, n < m → coeff n (x ^ m) = 0 := by
  intro m
  induction m with
  | zero => intro n hn; omega
  | succ m ih =>
    intro n hn
    rw [pow_succ, coeff_mul]
    refine sum_eq_zero fun p hp => ?_
    rw [mem_antidiagonal] at hp
    rcases Nat.eq_zero_or_pos p.2 with h | h
    · rw [h, coeff_zero_eq_constantCoeff_apply, hx, mul_zero]
    · rw [ih (by omega), zero_mul]

/-- The product of a power of `u` and a power of `v` has no coefficients below the sum of the
exponents, for series `u` and `v` without constant term. -/
theorem coeff_pow_mul_pow_eq_zero {u v : A⟦X⟧} (hu : constantCoeff u = 0)
    (hv : constantCoeff v = 0) {a b n : ℕ} (h : n < a + b) : coeff n (u ^ a * v ^ b) = 0 := by
  rw [coeff_mul]
  refine sum_eq_zero fun p hp => ?_
  rw [mem_antidiagonal] at hp
  rcases Nat.lt_or_ge p.1 a with h1 | h1
  · rw [coeff_pow_eq_zero hu h1, zero_mul]
  · rw [coeff_pow_eq_zero hv (show p.2 < b by omega), mul_zero]

/-- A coefficient of a product depends only on the coefficients of the factors up to it. -/
theorem coeff_mul_congr {f f' g g' : A⟦X⟧} {n : ℕ} (hf : ∀ i ≤ n, coeff i f = coeff i f')
    (hg : ∀ i ≤ n, coeff i g = coeff i g') : coeff n (f * g) = coeff n (f' * g') := by
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_antidiagonal] at hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

variable (q)

/-- The quantum dilogarithm of a power series: the series whose coefficient at `X ^ n` is that of
the partial sum `∑ m ≤ n, dilogCoeff q m • x ^ m`. It is the sum of all these terms when `x` has no
constant term. -/
noncomputable def dilog (x : A⟦X⟧) : A⟦X⟧ :=
  mk fun n => coeff n (∑ m ∈ range (n + 1), dilogCoeff q m • x ^ m)

variable {q}

/-- A coefficient of the quantum dilogarithm is that of every long enough partial sum. -/
theorem coeff_dilog {x : A⟦X⟧} (hx : constantCoeff x = 0) {n N : ℕ} (h : n < N) :
    coeff n (dilog q x) = coeff n (∑ m ∈ range N, dilogCoeff q m • x ^ m) := by
  rw [dilog, coeff_mk, map_sum, map_sum]
  refine sum_subset (range_subset_range.2 h) fun m _ hm => ?_
  rw [mem_range, not_lt] at hm
  simp only [LinearMap.map_smul_of_tower, coeff_pow_eq_zero hx (show n < m by omega), smul_zero]

/-- The quantum dilogarithm of `0` is `1`. -/
@[simp] theorem dilog_zero : dilog q (0 : A⟦X⟧) = 1 := by
  ext n
  rw [dilog, coeff_mk, sum_range_succ']
  simp

/-- The quantum dilogarithm has constant coefficient `1`. -/
@[simp] theorem constantCoeff_dilog (x : A⟦X⟧) : constantCoeff (dilog q x) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, dilog, coeff_mk]
  simp

/-- If `v u = u v`, the quantum dilogarithm of `u` commutes with `v`. -/
theorem commute_dilog {u v : A⟦X⟧} (hu : constantCoeff u = 0) (h : Commute v u) :
    Commute v (dilog q u) := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_mul_congr (f' := v) (fun _ _ => rfl) fun i hi => coeff_dilog hu (Nat.lt_succ_of_le hi),
    coeff_mul_congr (g' := v) (fun i hi => coeff_dilog hu (Nat.lt_succ_of_le hi)) fun _ _ => rfl]
  congr 1
  exact (Commute.sum_right _ _ _ fun m _ => (h.pow_right m).smul_right _).eq

/-- If `u` and `v` commute, so do their quantum dilogarithms. -/
theorem commute_dilog_dilog {u v : A⟦X⟧} (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    (h : Commute v u) : Commute (dilog q v) (dilog q u) :=
  commute_dilog hu (commute_dilog hv h.symm).symm

/-- If `v u = Q u v` then `v u ^ a = Q ^ a u ^ a v`. -/
theorem mul_pow_of_comm {R : Type*} [Semiring R] [Algebra k R] {u v : R} {c : k}
    (h : v * u = c • (u * v)) (a : ℕ) : v * u ^ a = c ^ a • (u ^ a * v) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul,
      ← pow_succ, mul_assoc]

/-- For `v u = q² u v` the term of degree `m` of the quantum dilogarithm of `u + v` is the sum of
the products of the terms of degrees `a` and `b` of those of `u` and `v`, for `a + b = m`. -/
theorem dilogCoeff_smul_add_pow (hq : ∀ m : ℕ, 0 < m → q ^ (2 * m) ≠ 1) {u v : A⟦X⟧}
    (h : v * u = q ^ 2 • (u * v)) (m : ℕ) :
    dilogCoeff q m • (u + v) ^ m =
      ∑ p ∈ antidiagonal m, (dilogCoeff q p.1 * dilogCoeff q p.2) • (u ^ p.1 * v ^ p.2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    set g : ℕ × ℕ → A⟦X⟧ := fun p =>
      (dilogCoeff q p.1 * dilogCoeff q p.2) • (u ^ p.1 * v ^ p.2) with hg
    have hne : q ^ (2 * (m + 1)) - 1 ≠ 0 := sub_ne_zero.2 (hq _ m.succ_pos)
    refine smul_right_injective _ hne ?_
    change (q ^ (2 * (m + 1)) - 1) • _ = (q ^ (2 * (m + 1)) - 1) • ∑ p ∈ _, g p
    rw [smul_smul, dilogCoeff_succ hq, mul_smul, pow_succ', ← mul_smul_comm, ih, mul_sum,
      smul_sum, smul_sum]
    have lhs : ∀ p ∈ antidiagonal m, q • ((u + v) *
          (dilogCoeff q p.1 * dilogCoeff q p.2) • (u ^ p.1 * v ^ p.2)) =
        (q ^ (2 * (p.1 + 1)) - 1) • g (p.1 + 1, p.2) +
          (q ^ (2 * p.1) * (q ^ (2 * (p.2 + 1)) - 1)) • g (p.1, p.2 + 1) := by
      intro p _
      have e1 := dilogCoeff_succ hq p.1
      have e2 := dilogCoeff_succ hq p.2
      simp only [hg, smul_smul, add_mul, mul_smul_comm, smul_add, pow_succ' v]
      rw [← mul_assoc v, mul_pow_of_comm h, ← mul_assoc u, ← pow_succ', smul_mul_assoc, smul_smul,
        mul_assoc (u ^ p.1)]
      congr 1
      · congr 1
        linear_combination -(dilogCoeff q p.2) * e1
      · congr 1
        rw [← pow_mul]
        linear_combination -(dilogCoeff q p.1 * q ^ (2 * p.1)) * e2
    rw [sum_congr rfl lhs, sum_add_distrib]
    have h1 := Nat.sum_antidiagonal_succ (n := m)
      (f := fun p => (q ^ (2 * p.1) - 1) • g p)
    have h2 := Nat.sum_antidiagonal_succ' (n := m)
      (f := fun p => (q ^ (2 * p.1) * (q ^ (2 * p.2) - 1)) • g p)
    simp only [mul_zero, pow_zero, sub_self, zero_smul, zero_add] at h1
    simp only [mul_zero, pow_zero, sub_self, zero_smul, zero_add] at h2
    rw [← h1, ← h2, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [mem_antidiagonal] at hp
    rw [← add_smul, ← hp, Nat.mul_add, pow_add]
    congr 1
    ring

/-- The addition law of the quantum dilogarithm: `Ψ(u + v) = Ψ(u) Ψ(v)` if `v u = q² u v`. -/
theorem dilog_add (hq : ∀ m : ℕ, 0 < m → q ^ (2 * m) ≠ 1) {u v : A⟦X⟧}
    (hu : constantCoeff u = 0) (hv : constantCoeff v = 0) (h : v * u = q ^ 2 • (u * v)) :
    dilog q (u + v) = dilog q u * dilog q v := by
  ext n
  rw [coeff_dilog (by rw [map_add, hu, hv, add_zero]) n.lt_succ_self,
    coeff_mul_congr (fun i hi => coeff_dilog hu (Nat.lt_succ_of_le hi))
      (fun i hi => coeff_dilog hv (Nat.lt_succ_of_le hi)), sum_congr rfl
      fun m _ => dilogCoeff_smul_add_pow hq h m, sum_mul_sum, map_sum, map_sum]
  simp only [map_sum, smul_mul_smul_comm, LinearMap.map_smul_of_tower]
  set g : ℕ × ℕ → A := fun p =>
    (dilogCoeff q p.1 * dilogCoeff q p.2) • coeff n (u ^ p.1 * v ^ p.2) with hg
  change ∑ m ∈ range (n + 1), ∑ p ∈ antidiagonal m, g p =
    ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), g (a, b)
  rw [← sum_product', ← sum_biUnion (s := range (n + 1)) (t := antidiagonal) (f := g)
    fun i _ j _ hij => disjoint_left.2 fun p h1 h2 =>
      hij ((mem_antidiagonal.1 h1).symm.trans (mem_antidiagonal.1 h2))]
  refine sum_subset ?_ fun p hp hnot => ?_
  · intro p hp
    simp only [mem_biUnion, mem_range, mem_antidiagonal] at hp
    simp only [mem_product, mem_range]
    omega
  · simp only [mem_biUnion, mem_range, mem_antidiagonal, not_exists, not_and] at hnot
    rw [hg]
    simp only
    rw [coeff_pow_mul_pow_eq_zero hu hv (by have := hnot (p.1 + p.2); omega), smul_zero]

/-- Conjugation by a quantum dilogarithm: `Ψ(v) u = (u + w) Ψ(v)` if
`v u - u v = (q - q⁻¹) w` and `v w = q² w v`. -/
theorem dilog_mul_conj (hq : ∀ m : ℕ, 0 < m → q ^ (2 * m) ≠ 1) (hq0 : q ≠ 0) {u v w : A⟦X⟧}
    (hv : constantCoeff v = 0) (hw : v * u - u * v = (q - q⁻¹) • w)
    (hvw : v * w = q ^ 2 • (w * v)) : dilog q v * u = (u + w) * dilog q v := by
  have hδ : q - q⁻¹ ≠ 0 := by
    intro h
    apply hq 1 one_pos
    rw [sub_eq_zero] at h
    rw [mul_one, pow_two]
    nth_rewrite 2 [h]
    exact mul_inv_cancel₀ hq0
  have hw0 : constantCoeff w = 0 := by
    have := congrArg constantCoeff hw
    rw [map_sub, map_mul, map_mul, hv, zero_mul, mul_zero, sub_zero] at this
    rw [← coeff_zero_eq_constantCoeff_apply] at this ⊢
    rw [LinearMap.map_smul_of_tower] at this
    exact (smul_eq_zero.1 this.symm).resolve_left hδ
  have hpow : ∀ m, dilogCoeff q (m + 1) • (v ^ (m + 1) * u) =
      dilogCoeff q (m + 1) • (u * v ^ (m + 1)) + dilogCoeff q m • (w * v ^ m) := by
    have key : ∀ m, v ^ (m + 1) * u =
        u * v ^ (m + 1) + ((q ^ (2 * (m + 1)) - 1) / q) • (w * v ^ m) := by
      intro m
      induction m with
      | zero =>
        rw [zero_add, mul_one, pow_one, pow_zero, mul_one, show (q ^ 2 - 1) / q = q - q⁻¹ by
          field_simp, ← hw]
        abel
      | succ m ih =>
        rw [pow_succ' v (m + 1), mul_assoc, ih, mul_add, mul_smul_comm, ← mul_assoc, ← mul_assoc,
          hvw, smul_mul_assoc, smul_smul, sub_eq_iff_eq_add'.1 hw, add_mul, smul_mul_assoc,
          mul_assoc u, mul_assoc w v, ← pow_succ' v m, add_assoc, ← add_smul]
        congr 2
        field_simp
        ring
    intro m
    rw [key, smul_add, smul_smul]
    congr 2
    rw [div_eq_mul_inv, ← mul_assoc, mul_comm (dilogCoeff q (m + 1)), dilogCoeff_succ hq,
      mul_comm q, mul_assoc, mul_inv_cancel₀ hq0, mul_one]
  ext n
  rw [coeff_mul_congr (g' := u) (fun i hi => coeff_dilog hv (Nat.lt_succ_of_le hi))
    (fun _ _ => rfl), coeff_mul_congr (f' := u + w) (fun _ _ => rfl)
    (fun i hi => coeff_dilog hv (Nat.lt_succ_of_le hi)), add_mul]
  conv_lhs => rw [sum_mul, sum_range_succ']
  conv_rhs => rw [mul_sum, mul_sum]
              rw [sum_range_succ' (fun m => u * _), sum_range_succ (fun m => w * _)]
  simp only [mul_smul_comm, smul_mul_assoc, hpow, sum_add_distrib, map_add, pow_zero, mul_one,
    one_mul, dilogCoeff_zero, one_smul]
  have hzero : coeff n (w * v ^ n) = 0 := by
    simpa using coeff_pow_mul_pow_eq_zero hw0 hv (a := 1) (b := n) (n := n) (by omega)
  rw [LinearMap.map_smul_of_tower, hzero, smul_zero, add_zero]
  abel

/-- Conjugation by a quantum dilogarithm carries the quantum dilogarithm of `u` to that of
`u + w`. -/
theorem dilog_mul_dilog_conj {u v w : A⟦X⟧} (hu : constantCoeff u = 0) (hw : constantCoeff w = 0)
    (h : dilog q v * u = (u + w) * dilog q v) :
    dilog q v * dilog q u = dilog q (u + w) * dilog q v := by
  have hpow : ∀ m : ℕ, dilog q v * u ^ m = (u + w) ^ m * dilog q v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, h, ← mul_assoc, ← pow_succ]
  ext n
  rw [coeff_mul_congr (f' := dilog q v) (fun _ _ => rfl)
      (fun i hi => coeff_dilog hu (Nat.lt_succ_of_le hi)),
    coeff_mul_congr
      (fun i hi => coeff_dilog (x := u + w) (by rw [map_add, hu, hw, add_zero])
        (Nat.lt_succ_of_le hi))
      (g' := dilog q v) (fun _ _ => rfl)]
  simp only [mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, hpow]

/-- The pentagon relation `Ψ(v) Ψ(u) = Ψ(u) Ψ(w) Ψ(v)`, for `v u - u v = (q - q⁻¹) w` with
`v w = q² w v` and `w u = q² u w`. -/
theorem dilog_pentagon (hq : ∀ m : ℕ, 0 < m → q ^ (2 * m) ≠ 1) (hq0 : q ≠ 0) {u v w : A⟦X⟧}
    (hu : constantCoeff u = 0) (hv : constantCoeff v = 0) (hw0 : constantCoeff w = 0)
    (hw : v * u - u * v = (q - q⁻¹) • w) (hvw : v * w = q ^ 2 • (w * v))
    (hwu : w * u = q ^ 2 • (u * w)) :
    dilog q v * dilog q u = dilog q u * dilog q w * dilog q v := by
  rw [dilog_mul_dilog_conj hu hw0 (dilog_mul_conj hq hq0 hv hw hvw), dilog_add hq hu hw0 hwu]

end NoncommutativeDilog

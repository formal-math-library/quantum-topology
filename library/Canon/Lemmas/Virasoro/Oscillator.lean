import Mathlib.Algebra.Lie.Free
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Complex.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.Derivation.Lie

/-!
# The oscillator representation of the Virasoro algebra

On the polynomial ring `ℂ[x₁, x₂, …]` (the Fock space of one free boson) the operators
`a k = ∂/∂x_k`, `a (-k) = k x_k` (`k ≥ 1`) and `a 0 = μ` satisfy the Heisenberg relations, and

`L n = ½ ∑_j : a (-j) a (j + n) :`

satisfy the Virasoro relations with central charge `1`:
`[L m, L n] = (m - n) L (m + n) + (m³ - m) / 12 δ_{m+n,0}`.
The constant polynomial `1` is killed by `L n` for `n > 0` and `L 0 1 = (μ² / 2) 1`.

## Main definitions and results

* `Virasoro.Oscillator.L μ n`: the operator `L n`, written out as a derivation plus a second
  order part, a multiplication and the terms with `μ`.
* `Virasoro.Oscillator.lie_L`: the Virasoro relations.
* `Virasoro.Oscillator.L_apply_one_of_pos`, `L_zero_apply_one`, `L_neg_one_apply_one`: the action on
  the vacuum `1`.

The relations are proved without expanding products of sums: every `L n` satisfies
`[L n, a k] = -k a (n + k)`, an operator commuting with all `a k` is a scalar, and the scalar
is read off from the vacuum.
-/

noncomputable section

open MvPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Virasoro.Oscillator

/-- The Fock space `ℂ[x₁, x₂, …]`; the variable `x_{i+1}` is `MvPolynomial.X i`. -/
abbrev Fock : Type := MvPolynomial ℕ ℂ

/-- The variable `x_k` for `k ≥ 1`, and `0` for `k ≤ 0`. -/
def x (k : ℤ) : Fock := if 0 < k then X (k - 1).toNat else 0

/-- The partial derivative with respect to `x_k` for `k ≥ 1`, and `0` for `k ≤ 0`. -/
def d (k : ℤ) : Derivation ℂ Fock Fock := if 0 < k then pderiv (k - 1).toNat else 0

/-- Multiplication by a polynomial, as an operator on the Fock space. -/
abbrev M (p : Fock) : Module.End ℂ Fock := LinearMap.mulLeft ℂ p

theorem x_of_nonpos {k : ℤ} (hk : k ≤ 0) : x k = 0 := if_neg (by omega)

theorem d_of_nonpos {k : ℤ} (hk : k ≤ 0) : d k = 0 := if_neg (by omega)

theorem x_natCast_add_one (i : ℕ) : x ((i : ℤ) + 1) = X i := by
  rw [x, if_pos (by omega)]
  congr 1
  omega

theorem d_natCast_add_one (i : ℕ) : d ((i : ℤ) + 1) = pderiv i := by
  rw [d, if_pos (by omega)]
  congr 1
  omega

theorem d_x (k j : ℤ) : d k (x j) = if 0 < k ∧ k = j then 1 else 0 := by
  by_cases hk : 0 < k
  · by_cases hj : 0 < j
    · have h : ((j - 1).toNat = (k - 1).toNat) ↔ (0 < k ∧ k = j) := by omega
      simp only [d, x, if_pos hk, if_pos hj, pderiv_X, Pi.single_apply, h]
    · have h : ¬ (0 < k ∧ k = j) := by omega
      simp only [x, if_neg hj, map_zero, if_neg h]
  · have h : ¬ (0 < k ∧ k = j) := by omega
    rw [d, if_neg hk, if_neg h]
    rfl

theorem d_one (k : ℤ) : d k (1 : Fock) = 0 := (d k).map_one_eq_zero

theorem M_apply (p f : Fock) : M p f = p * f := rfl

theorem M_zero : M (0 : Fock) = 0 :=
  LinearMap.ext fun f => by simp

theorem M_one : M (1 : Fock) = 1 :=
  LinearMap.ext fun f => by simp

theorem M_smul (c : ℂ) (p : Fock) : M (c • p) = c • M p :=
  LinearMap.ext fun f => by simp

theorem M_add (p p' : Fock) : M (p + p') = M p + M p' :=
  LinearMap.ext fun f => by simp [add_mul]

theorem M_mul_M_comm (p p' : Fock) : M p * M p' = M p' * M p :=
  LinearMap.ext fun f => by simp [mul_left_comm]

/-- The commutator of a derivation with a multiplication operator. -/
theorem lie_derivation_M (D : Derivation ℂ Fock Fock) (p : Fock) :
    ⁅(D : Module.End ℂ Fock), M p⁆ = M (D p) := by
  refine LinearMap.ext fun f => ?_
  simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
    M_apply, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul]
  ring

theorem lie_M_derivation (D : Derivation ℂ Fock Fock) (p : Fock) :
    ⁅M p, (D : Module.End ℂ Fock)⁆ = -M (D p) := by
  rw [← lie_derivation_M, LieRing.of_associative_ring_bracket,
    LieRing.of_associative_ring_bracket, neg_sub]

/-- The partial derivatives commute. -/
theorem d_mul_d_comm (i j : ℤ) :
    (d i : Module.End ℂ Fock) * (d j : Module.End ℂ Fock) = (d j : Module.End ℂ Fock) * d i := by
  have h : ⁅d i, d j⁆ = 0 := by
    refine MvPolynomial.derivation_ext fun l => ?_
    rw [Derivation.commutator_apply, ← x_natCast_add_one, d_x, d_x]
    split_ifs <;> simp
  have h' := congrArg (fun D : Derivation ℂ Fock Fock => (D : Module.End ℂ Fock)) h
  simp only [Derivation.commutator_coe_linear_map, LieRing.of_associative_ring_bracket] at h'
  exact sub_eq_zero.1 h'

theorem lie_d_d (i j : ℤ) : ⁅(d i : Module.End ℂ Fock), (d j : Module.End ℂ Fock)⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket, d_mul_d_comm, sub_self]

/-- The commutator of a second order operator with a multiplication operator. -/
theorem lie_d_mul_d_M (i j : ℤ) (p : Fock) :
    ⁅(d i : Module.End ℂ Fock) * (d j : Module.End ℂ Fock), M p⁆ =
      M (d i (d j p)) + M (d j p) * (d i : Module.End ℂ Fock) +
        M (d i p) * (d j : Module.End ℂ Fock) := by
  refine LinearMap.ext fun f => ?_
  simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
    M_apply, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, LinearMap.add_apply, map_add]
  ring

theorem lie_M_M (p p' : Fock) : ⁅M p, M p'⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket, M_mul_M_comm, sub_self]

/-- The Heisenberg operators: `a k = ∂/∂x_k` and `a (-k) = k x_k` for `k ≥ 1`, and `a 0 = μ`. -/
def a (μ : ℂ) (k : ℤ) : Module.End ℂ Fock :=
  (d k : Module.End ℂ Fock) + (-(k : ℂ)) • M (x (-k)) + if k = 0 then μ • 1 else 0

/-- The first order part of `L n`: the derivation with `x_k ↦ (k - n) x_{k-n}`. -/
def D (n : ℤ) : Derivation ℂ Fock Fock :=
  mkDerivation ℂ fun i : ℕ => (((i : ℤ) + 1 - n : ℤ) : ℂ) • x ((i : ℤ) + 1 - n)

theorem D_x (n k : ℤ) (hk : 0 < k) : D n (x k) = ((k - n : ℤ) : ℂ) • x (k - n) := by
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, k = (i : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
  rw [x_natCast_add_one, D, mkDerivation_X]

/-- The multiplication part of `L n`: `½ ∑_{0 < j < -n} j (-n - j) x_j x_{-n-j}`. -/
def q (n : ℤ) : Fock :=
  (1 / 2 : ℂ) • ∑ j ∈ Finset.Ioo (0 : ℤ) (-n), ((j * (-n - j) : ℤ) : ℂ) • (x j * x (-n - j))

/-- The Virasoro operators of the free boson with momentum `μ`:
`L n = ½ ∑_j : a (-j) a (j + n) :`. -/
def L (μ : ℂ) (n : ℤ) : Module.End ℂ Fock :=
  (D n : Module.End ℂ Fock) +
    (1 / 2 : ℂ) • ∑ j ∈ Finset.Ioo (0 : ℤ) n,
      (d j : Module.End ℂ Fock) * (d (n - j) : Module.End ℂ Fock) +
    M (q n) + μ • ((d n : Module.End ℂ Fock) + (-(n : ℂ)) • M (x (-n))) +
    if n = 0 then (μ ^ 2 / 2) • 1 else 0

theorem d_q (n k : ℤ) (hk : 0 < k) : d k (q n) = ((k * (-n - k) : ℤ) : ℂ) • x (-n - k) := by
  have h1 : ∀ j : ℤ, d k (x j * x (-n - j)) =
      (if k = j then x (-n - j) else 0) + (if j = -n - k then x j else 0) := by
    intro j
    rw [Derivation.leibniz, d_x, d_x]
    have e1 : (0 < k ∧ k = -n - j) ↔ j = -n - k := by omega
    have e2 : (0 < k ∧ k = j) ↔ k = j := by omega
    simp only [e1, e2, smul_eq_mul]
    split_ifs <;> simp [add_comm]
  rw [q, Derivation.map_smul, map_sum]
  simp only [Derivation.map_smul, h1, smul_add, Finset.sum_add_distrib, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_Ioo]
  by_cases h : k < -n
  · rw [if_pos ⟨hk, h⟩, if_pos ⟨by omega, by omega⟩, smul_smul, smul_smul, ← add_smul]
    congr 1
    push_cast
    ring
  · rw [if_neg (by omega), if_neg (by omega), x_of_nonpos (by omega)]
    simp

theorem lie_D_d (n k : ℤ) (hk : 0 < k) :
    ⁅(D n : Module.End ℂ Fock), (d k : Module.End ℂ Fock)⁆ =
      (-(k : ℂ)) • (d (n + k) : Module.End ℂ Fock) := by
  have h : ⁅D n, d k⁆ = (-(k : ℂ)) • d (n + k) := by
    refine MvPolynomial.derivation_ext fun i => ?_
    rw [Derivation.commutator_apply, ← x_natCast_add_one, d_x, D_x _ _ (by omega),
      Derivation.map_smul, d_x, Derivation.smul_apply, d_x]
    have e0 : D n (if 0 < k ∧ k = (i : ℤ) + 1 then (1 : Fock) else 0) = 0 := by
      split_ifs <;> simp
    rw [e0, zero_sub]
    by_cases h1 : k = (i : ℤ) + 1 - n
    · rw [if_pos ⟨hk, h1⟩, if_pos ⟨by omega, by omega⟩, ← h1]
      simp
    · rw [if_neg (by omega), if_neg (by omega)]
      simp
  have h' := congrArg (fun D : Derivation ℂ Fock Fock => (D : Module.End ℂ Fock)) h
  simpa only [Derivation.commutator_coe_linear_map, Derivation.coe_smul_linearMap] using h'

theorem M_ite (c : Prop) [Decidable c] :
    M (if c then (1 : Fock) else 0) = if c then 1 else 0 := by
  split_ifs
  · exact M_one
  · exact M_zero

theorem one_lie (T : Module.End ℂ Fock) : ⁅(1 : Module.End ℂ Fock), T⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket, one_mul, mul_one, sub_self]

theorem lie_one (T : Module.End ℂ Fock) : ⁅T, (1 : Module.End ℂ Fock)⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket, one_mul, mul_one, sub_self]

theorem smul_lie' (c : ℂ) (A B : Module.End ℂ Fock) : ⁅c • A, B⁆ = c • ⁅A, B⁆ := by
  simp only [LieRing.of_associative_ring_bracket, smul_mul_assoc, mul_smul_comm, smul_sub]

theorem lie_smul' (c : ℂ) (A B : Module.End ℂ Fock) : ⁅A, c • B⁆ = c • ⁅A, B⁆ := by
  simp only [LieRing.of_associative_ring_bracket, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- `[L n, x_k] = a (n - k)` for `k ≥ 1`. -/
theorem lie_L_M_x (μ : ℂ) (n k : ℤ) (hk : 0 < k) : ⁅L μ n, M (x k)⁆ = a μ (n - k) := by
  have P1 : ⁅(D n : Module.End ℂ Fock), M (x k)⁆ = ((k - n : ℤ) : ℂ) • M (x (k - n)) := by
    rw [lie_derivation_M, D_x n k hk, M_smul]
  have P2 : ⁅(1 / 2 : ℂ) • ∑ j ∈ Finset.Ioo (0 : ℤ) n,
      (d j : Module.End ℂ Fock) * (d (n - j) : Module.End ℂ Fock), M (x k)⁆ =
        (d (n - k) : Module.End ℂ Fock) := by
    have h3 : ∀ j ∈ Finset.Ioo (0 : ℤ) n,
        ⁅(d j : Module.End ℂ Fock) * (d (n - j) : Module.End ℂ Fock), M (x k)⁆ =
          (if j = n - k then (d j : Module.End ℂ Fock) else 0) +
            (if j = k then (d (n - j) : Module.End ℂ Fock) else 0) := by
      intro j hj
      rw [Finset.mem_Ioo] at hj
      rw [lie_d_mul_d_M, d_x, d_x]
      have e1 : (0 < n - j ∧ n - j = k) ↔ j = n - k := by omega
      have e2 : (0 < j ∧ j = k) ↔ j = k := by omega
      simp only [e1, e2]
      have e0 : d j (if j = n - k then (1 : Fock) else 0) = 0 := by
        split_ifs <;> simp
      simp only [e0, M_zero, zero_add, M_ite, ite_mul, one_mul, zero_mul]
    rw [smul_lie', sum_lie, Finset.sum_congr rfl h3, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    simp only [Finset.mem_Ioo]
    by_cases h : k < n
    · rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨hk, h⟩, ← two_smul ℂ, smul_smul]
      norm_num
    · rw [if_neg (by omega), if_neg (by omega), d_of_nonpos (by omega)]
      simp
  have P3 : ⁅M (q n), M (x k)⁆ = 0 := lie_M_M _ _
  have P4 : ⁅μ • ((d n : Module.End ℂ Fock) + (-(n : ℂ)) • M (x (-n))), M (x k)⁆ =
      if n = k then μ • 1 else 0 := by
    rw [smul_lie', add_lie, smul_lie', lie_M_M, smul_zero, add_zero, lie_derivation_M, d_x]
    have e : (0 < n ∧ n = k) ↔ n = k := by omega
    simp only [e]
    rw [M_ite, smul_ite, smul_zero]
  have P5 : ⁅(if n = 0 then (μ ^ 2 / 2) • (1 : Module.End ℂ Fock) else 0), M (x k)⁆ = 0 := by
    split_ifs
    · rw [smul_lie', one_lie, smul_zero]
    · rw [zero_lie]
  rw [L, add_lie, add_lie, add_lie, add_lie, P1, P2, P3, P4, P5, a, neg_sub, add_zero, add_zero]
  have e : n = k ↔ n - k = 0 := by omega
  simp only [e]
  split_ifs <;>
  · push_cast
    module

/-- `[L n, ∂/∂x_k] = -k a (n + k)` for `k ≥ 1`. -/
theorem lie_L_d (μ : ℂ) (n k : ℤ) (hk : 0 < k) :
    ⁅L μ n, (d k : Module.End ℂ Fock)⁆ = (-(k : ℂ)) • a μ (n + k) := by
  have Q2 : ⁅(1 / 2 : ℂ) • ∑ j ∈ Finset.Ioo (0 : ℤ) n,
      (d j : Module.End ℂ Fock) * (d (n - j) : Module.End ℂ Fock), (d k : Module.End ℂ Fock)⁆ =
        0 := by
    rw [smul_lie', sum_lie, Finset.sum_eq_zero, smul_zero]
    intro j _
    rw [LieRing.of_associative_ring_bracket, mul_assoc, d_mul_d_comm (n - j) k, ← mul_assoc,
      d_mul_d_comm j k, mul_assoc, sub_self]
  have Q3 : ⁅M (q n), (d k : Module.End ℂ Fock)⁆ =
      (-((k * (-n - k) : ℤ) : ℂ)) • M (x (-n - k)) := by
    rw [lie_M_derivation, d_q n k hk, M_smul]
    module
  have Q4 : ⁅μ • ((d n : Module.End ℂ Fock) + (-(n : ℂ)) • M (x (-n))),
      (d k : Module.End ℂ Fock)⁆ = if n + k = 0 then (-(k : ℂ)) • (μ • 1) else 0 := by
    rw [smul_lie', add_lie, smul_lie', lie_d_d, zero_add, lie_M_derivation, d_x]
    have e : (0 < k ∧ k = -n) ↔ n + k = 0 := by omega
    simp only [e]
    rw [M_ite]
    split_ifs with h
    · have hn : (n : ℂ) = -(k : ℂ) := by
        have : n = -k := by omega
        rw [this]
        push_cast
        ring
      rw [hn]
      module
    · simp
  have Q5 : ⁅(if n = 0 then (μ ^ 2 / 2) • (1 : Module.End ℂ Fock) else 0),
      (d k : Module.End ℂ Fock)⁆ = 0 := by
    split_ifs
    · rw [smul_lie', one_lie, smul_zero]
    · rw [zero_lie]
  rw [L, add_lie, add_lie, add_lie, add_lie, lie_D_d n k hk, Q2, Q3, Q4, Q5, a, add_zero, add_zero,
    show -(n + k) = -n - k by ring]
  split_ifs <;>
  · push_cast
    module

/-- The operators `L n` act on the Heisenberg operators by `[L n, a k] = -k a (n + k)`. -/
theorem lie_L_a (μ : ℂ) (n k : ℤ) : ⁅L μ n, a μ k⁆ = (-(k : ℂ)) • a μ (n + k) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have h : a μ k = (-(k : ℂ)) • M (x (-k)) := by
      rw [a, d_of_nonpos hk.le, if_neg hk.ne]
      simp
    rw [h, lie_smul', lie_L_M_x μ n (-k) (by omega), sub_neg_eq_add]
  · have h : a μ 0 = μ • 1 := by
      rw [a, d_of_nonpos le_rfl, if_pos rfl]
      simp
    rw [h, lie_smul', lie_one]
    simp
  · have h : a μ k = (d k : Module.End ℂ Fock) := by
      rw [a, x_of_nonpos (by omega), if_neg hk.ne']
      simp
    rw [h, lie_L_d μ n k hk]

/-- An operator that commutes with all Heisenberg operators is a scalar. -/
theorem exists_eq_smul_one_of_lie_a (μ : ℂ) (T : Module.End ℂ Fock)
    (h : ∀ k : ℤ, ⁅T, a μ k⁆ = 0) : ∃ c : ℂ, T = c • 1 := by
  have hM : ∀ i : ℕ, T * M (X i) = M (X i) * T := by
    intro i
    have h1 := h (-((i : ℤ) + 1))
    have h2 : a μ (-((i : ℤ) + 1)) = ((i : ℂ) + 1) • M (X i) := by
      rw [a, d_of_nonpos (by omega), if_neg (by omega), neg_neg, x_natCast_add_one,
        Derivation.coe_zero_linearMap]
      push_cast
      module
    rw [h2, lie_smul'] at h1
    have h3 : ⁅T, M (X i)⁆ = 0 :=
      (smul_eq_zero.1 h1).resolve_left (Nat.cast_add_one_ne_zero i)
    rw [LieRing.of_associative_ring_bracket] at h3
    exact sub_eq_zero.1 h3
  have hd : ∀ i : ℕ, T * ((pderiv i : Derivation ℂ Fock Fock) : Module.End ℂ Fock) =
      ((pderiv i : Derivation ℂ Fock Fock) : Module.End ℂ Fock) * T := by
    intro i
    have h1 := h ((i : ℤ) + 1)
    have h2 : a μ ((i : ℤ) + 1) = ((pderiv i : Derivation ℂ Fock Fock) : Module.End ℂ Fock) := by
      rw [a, x_of_nonpos (by omega), if_neg (by omega), d_natCast_add_one]
      simp
    rw [h2, LieRing.of_associative_ring_bracket] at h1
    exact sub_eq_zero.1 h1
  have hT : ∀ p : Fock, T p = p * T 1 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have e : (C c : Fock) = c • (1 : Fock) := by rw [smul_eq_C_mul, mul_one]
      rw [e, map_smul, smul_mul_assoc, one_mul]
    | add p q hp hq => rw [map_add, hp, hq, add_mul]
    | mul_X p i hp =>
      have h1 := LinearMap.congr_fun (hM i) p
      simp only [Module.End.mul_apply, M_apply] at h1
      rw [mul_comm p (X i), h1, hp, mul_assoc]
  have h0 : ∀ i : ℕ, pderiv i (T 1) = 0 := by
    intro i
    have h1 := LinearMap.congr_fun (hd i) 1
    simp only [Module.End.mul_apply, Derivation.coeFn_coe] at h1
    rw [← h1, pderiv_one, map_zero]
  have hc : T 1 = C (coeff 0 (T 1)) := by
    ext m
    rw [coeff_C]
    by_cases hm : m = 0
    · subst hm
      simp
    · rw [if_neg (Ne.symm hm)]
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hm
      have hi' : m i ≠ 0 := by simpa using hi
      have h1 := congrArg (coeff (m - Finsupp.single i 1)) (h0 i)
      rw [coeff_pderiv, coeff_zero] at h1
      have e : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
        ext j
        by_cases hj : j = i
        · subst hj
          simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_eq_same]
          omega
        · simp [Ne.symm hj]
      rw [e] at h1
      exact (mul_eq_zero.1 h1).resolve_right (Nat.cast_add_one_ne_zero _)
  refine ⟨coeff 0 (T 1), LinearMap.ext fun p => ?_⟩
  rw [hT p, LinearMap.smul_apply, Module.End.one_apply, smul_eq_C_mul, ← hc, mul_comm]

theorem D_one (n : ℤ) : D n (1 : Fock) = 0 := (D n).map_one_eq_zero

theorem q_of_nonneg {n : ℤ} (hn : 0 ≤ n) : q n = 0 := by
  rw [q, Finset.Ioo_eq_empty (by omega), Finset.sum_empty, smul_zero]

/-- The action of `L n` on the vacuum. -/
theorem L_apply_one (μ : ℂ) (n : ℤ) :
    L μ n 1 = q n + (μ * (-(n : ℂ))) • x (-n) + if n = 0 then (μ ^ 2 / 2) • (1 : Fock) else 0 := by
  have h1 : ∀ j : ℤ, ((d j : Module.End ℂ Fock) * (d (n - j) : Module.End ℂ Fock)) 1 = 0 := by
    intro j
    rw [Module.End.mul_apply, Derivation.coeFn_coe, Derivation.coeFn_coe, d_one, map_zero]
  simp only [L, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, h1,
    Finset.sum_const_zero, smul_zero, Derivation.coeFn_coe, D_one, d_one, M_apply, mul_one,
    zero_add, add_zero, smul_smul]
  split_ifs <;> simp

theorem L_zero (μ : ℂ) : L μ 0 = (D 0 : Module.End ℂ Fock) + (μ ^ 2 / 2) • 1 := by
  rw [L, Finset.Ioo_self, Finset.sum_empty, smul_zero, q_of_nonneg le_rfl, M_zero,
    d_of_nonpos le_rfl, if_pos rfl, neg_zero, x_of_nonpos le_rfl, M_zero]
  simp

theorem D_zero_x (k : ℤ) : D 0 (x k) = (k : ℂ) • x k := by
  by_cases hk : 0 < k
  · rw [D_x 0 k hk, sub_zero]
  · simp [x_of_nonpos (show k ≤ 0 by omega)]

theorem D_zero_q (n : ℤ) : D 0 (q n) = (-(n : ℂ)) • q n := by
  have h : ∀ j : ℤ, D 0 (((j * (-n - j) : ℤ) : ℂ) • (x j * x (-n - j))) =
      (-(n : ℂ)) • (((j * (-n - j) : ℤ) : ℂ) • (x j * x (-n - j))) := by
    intro j
    rw [Derivation.map_smul, Derivation.leibniz, D_zero_x, D_zero_x, smul_eq_mul, smul_eq_mul,
      mul_smul_comm, mul_smul_comm, mul_comm (x (-n - j)) (x j)]
    push_cast
    module
  rw [q, Derivation.map_smul, map_sum, Finset.sum_congr rfl fun j _ => h j, ← Finset.smul_sum,
    smul_comm]

theorem smul_one_injective : Function.Injective fun c : ℂ => c • (1 : Fock) := by
  intro c c' h
  have e : ∀ c : ℂ, c • (1 : Fock) = C c := fun c => by rw [smul_eq_C_mul, mul_one]
  simp only [e] at h
  exact C_injective ℕ ℂ h

theorem L_apply_one_of_pos (μ : ℂ) {n : ℤ} (hn : 0 < n) : L μ n 1 = 0 := by
  rw [L_apply_one, q_of_nonneg hn.le, x_of_nonpos (by omega), if_neg hn.ne']
  simp

theorem L_zero_apply_one (μ : ℂ) : L μ 0 1 = (μ ^ 2 / 2) • (1 : Fock) := by
  rw [L_zero, LinearMap.add_apply, Derivation.coeFn_coe, D_one, zero_add, LinearMap.smul_apply,
    Module.End.one_apply]

/-- `[L 0, L n] = -n L n`. -/
theorem lie_L_zero_L (μ : ℂ) (n : ℤ) : ⁅L μ 0, L μ n⁆ = (-(n : ℂ)) • L μ n := by
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_lie_a μ (⁅L μ 0, L μ n⁆ + (n : ℂ) • L μ n) (fun k => by
    rw [add_lie, lie_lie, lie_L_a, lie_L_a, lie_smul', lie_smul', lie_L_a, lie_L_a, smul_lie',
      lie_L_a]
    simp only [zero_add]
    push_cast
    module)
  have h1 : (⁅L μ 0, L μ n⁆ + (n : ℂ) • L μ n) 1 = 0 := by
    have e2 : L μ 0 (L μ n 1) = (-(n : ℂ)) • L μ n 1 + (μ ^ 2 / 2) • L μ n 1 := by
      rw [L_zero, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
        Derivation.coeFn_coe]
      congr 1
      have e3 : D 0 (if n = 0 then (μ ^ 2 / 2) • (1 : Fock) else 0) = 0 := by
        split_ifs <;> simp
      rw [L_apply_one, map_add, map_add, D_zero_q, Derivation.map_smul, D_zero_x, e3]
      by_cases hn : n = 0
      · subst hn
        simp
      · rw [if_neg hn]
        push_cast
        module
    rw [LinearMap.add_apply, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
      Module.End.mul_apply, Module.End.mul_apply, L_zero_apply_one, e2, map_smul,
      LinearMap.smul_apply]
    module
  have hc0 : c = 0 := by
    rw [hc, LinearMap.smul_apply, Module.End.one_apply] at h1
    exact smul_one_injective (h1.trans (zero_smul ℂ (1 : Fock)).symm)
  rw [hc0, zero_smul] at hc
  rw [eq_neg_of_add_eq_zero_left hc]
  module

theorem sum_Ioo_succ (f : ℤ → ℂ) (N : ℕ) :
    ∑ j ∈ Finset.Ioo (0 : ℤ) ((N : ℤ) + 1 + 1), f j =
      ∑ j ∈ Finset.Ioo (0 : ℤ) ((N : ℤ) + 1), f j + f ((N : ℤ) + 1) := by
  have h : Finset.Ioo (0 : ℤ) ((N : ℤ) + 1 + 1) =
      insert ((N : ℤ) + 1) (Finset.Ioo (0 : ℤ) ((N : ℤ) + 1)) := by
    ext j
    simp only [Finset.mem_Ioo, Finset.mem_insert]
    omega
  rw [h, Finset.sum_insert (by simp), add_comm]

theorem sum_Ioo_sub_mul {m : ℤ} (hm : 0 < m) :
    ∑ j ∈ Finset.Ioo (0 : ℤ) m, (((m - j) * j : ℤ) : ℂ) = ((m ^ 3 - m : ℤ) : ℂ) / 6 := by
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, m = (N : ℤ) + 1 := ⟨(m - 1).toNat, by omega⟩
  have h0 : Finset.Ioo (0 : ℤ) (((0 : ℕ) : ℤ) + 1) = ∅ := by
    ext j
    simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
    omega
  have h1 : ∀ N : ℕ, ∑ j ∈ Finset.Ioo (0 : ℤ) ((N : ℤ) + 1), (j : ℂ) = (N : ℂ) * (N + 1) / 2 := by
    intro N
    induction N with
    | zero => rw [h0]; simp
    | succ N ih =>
      rw [Nat.cast_succ, sum_Ioo_succ, ih]
      push_cast
      ring
  have h2 : ∀ N : ℕ, ∑ j ∈ Finset.Ioo (0 : ℤ) ((N : ℤ) + 1), (j : ℂ) ^ 2 =
      (N : ℂ) * (N + 1) * (2 * N + 1) / 6 := by
    intro N
    induction N with
    | zero => rw [h0]; simp
    | succ N ih =>
      rw [Nat.cast_succ, sum_Ioo_succ, ih]
      push_cast
      ring
  have h3 : ∑ j ∈ Finset.Ioo (0 : ℤ) ((N : ℤ) + 1), ((((N : ℤ) + 1 - j) * j : ℤ) : ℂ) =
      ((N : ℂ) + 1) * ∑ j ∈ Finset.Ioo (0 : ℤ) ((N : ℤ) + 1), (j : ℂ) -
        ∑ j ∈ Finset.Ioo (0 : ℤ) ((N : ℤ) + 1), (j : ℂ) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [h3, h1, h2]
  push_cast
  ring

/-- The norm computation: `L m L (-m) 1 = ((m³ - m) / 12 + μ² m) 1` for `m > 0`. -/
theorem L_apply_L_neg_apply_one (μ : ℂ) {m : ℤ} (hm : 0 < m) :
    L μ m (L μ (-m) 1) = (((m ^ 3 - m : ℤ) : ℂ) / 12 + μ ^ 2 * m) • (1 : Fock) := by
  have hv : L μ (-m) 1 = q (-m) + (μ * m) • x m := by
    rw [L_apply_one, if_neg (by omega), add_zero, neg_neg]
    push_cast
    rw [neg_neg]
  have A1 : D m (q (-m) + (μ * m) • x m) = 0 := by
    have h1 : D m (q (-m)) = 0 := by
      simp only [q, neg_neg]
      rw [Derivation.map_smul, map_sum, Finset.sum_eq_zero, smul_zero]
      intro j hj
      rw [Finset.mem_Ioo] at hj
      rw [Derivation.map_smul, Derivation.leibniz, D_x m _ (by omega), D_x m j (by omega),
        x_of_nonpos (show m - j - m ≤ 0 by omega), x_of_nonpos (show j - m ≤ 0 by omega)]
      simp
    rw [map_add, h1, Derivation.map_smul, D_x m m hm, sub_self]
    simp
  have A2 : ∀ j ∈ Finset.Ioo (0 : ℤ) m, d j (d (m - j) (q (-m) + (μ * m) • x m)) =
      (((m - j) * j : ℤ) : ℂ) • (1 : Fock) := by
    intro j hj
    rw [Finset.mem_Ioo] at hj
    rw [map_add, d_q (-m) (m - j) (by omega), Derivation.map_smul, d_x,
      if_neg (by omega), smul_zero, add_zero, show -(-m) - (m - j) = j by ring,
      Derivation.map_smul, d_x, if_pos ⟨hj.1, rfl⟩]
  have A3 : d m (q (-m) + (μ * m) • x m) = (μ * m) • (1 : Fock) := by
    rw [map_add, d_q (-m) m hm, Derivation.map_smul, d_x, if_pos ⟨hm, rfl⟩,
      show -(-m) - m = 0 by ring, x_of_nonpos le_rfl, smul_zero, zero_add]
  rw [hv, L]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, Module.End.mul_apply,
    Derivation.coeFn_coe, M_apply]
  rw [A1, Finset.sum_congr rfl A2, A3, q_of_nonneg hm.le, x_of_nonpos (show -m ≤ 0 by omega),
    if_neg hm.ne', ← Finset.sum_smul, sum_Ioo_sub_mul hm]
  simp only [zero_mul, smul_zero, add_zero, zero_add, LinearMap.zero_apply, smul_smul]
  rw [← add_smul]
  congr 1
  ring

/-- The bracket `[L m, L n]` differs from `(m - n) L (m + n)` by a scalar. -/
theorem exists_lie_L_sub (μ : ℂ) (m n : ℤ) :
    ∃ c : ℂ, ⁅L μ m, L μ n⁆ - ((m - n : ℤ) : ℂ) • L μ (m + n) = c • 1 := by
  refine exists_eq_smul_one_of_lie_a μ _ fun k => ?_
  rw [sub_lie, lie_lie, lie_L_a, lie_L_a, lie_smul', lie_smul', lie_L_a, lie_L_a, smul_lie',
    lie_L_a, show n + (m + k) = m + n + k by ring, show m + (n + k) = m + n + k by ring]
  push_cast
  module

theorem lie_L_of_add_ne_zero (μ : ℂ) {m n : ℤ} (h : m + n ≠ 0) :
    ⁅L μ m, L μ n⁆ = ((m - n : ℤ) : ℂ) • L μ (m + n) := by
  obtain ⟨c, hc⟩ := exists_lie_L_sub μ m n
  have h1 : ⁅L μ 0, ⁅L μ m, L μ n⁆ - ((m - n : ℤ) : ℂ) • L μ (m + n)⁆ =
      (-((m + n : ℤ) : ℂ)) • (⁅L μ m, L μ n⁆ - ((m - n : ℤ) : ℂ) • L μ (m + n)) := by
    rw [lie_sub, leibniz_lie, lie_L_zero_L, lie_L_zero_L, smul_lie', lie_smul', lie_smul',
      lie_L_zero_L]
    push_cast
    module
  rw [hc, lie_smul', lie_one, smul_zero, smul_smul] at h1
  have h2 : (-((m + n : ℤ) : ℂ)) * c = 0 := by
    have h3 := LinearMap.congr_fun h1 1
    rw [LinearMap.zero_apply, LinearMap.smul_apply, Module.End.one_apply] at h3
    exact smul_one_injective (h3.symm.trans (zero_smul ℂ (1 : Fock)).symm)
  have hc0 : c = 0 := by
    refine (mul_eq_zero.1 h2).resolve_left (neg_ne_zero.2 ?_)
    exact_mod_cast h
  rw [hc0, zero_smul] at hc
  exact sub_eq_zero.1 hc

theorem lie_L_neg_of_pos (μ : ℂ) {m : ℤ} (hm : 0 < m) :
    ⁅L μ m, L μ (-m)⁆ = ((m - -m : ℤ) : ℂ) • L μ 0 + (((m ^ 3 - m : ℤ) : ℂ) / 12) • 1 := by
  obtain ⟨c, hc⟩ := exists_lie_L_sub μ m (-m)
  rw [add_neg_cancel] at hc
  have h1 := LinearMap.congr_fun hc 1
  rw [LinearMap.sub_apply, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
    Module.End.mul_apply, Module.End.mul_apply, L_apply_L_neg_apply_one μ hm,
    L_apply_one_of_pos μ hm, map_zero, LinearMap.smul_apply, L_zero_apply_one,
    LinearMap.smul_apply, Module.End.one_apply, sub_zero, smul_smul, ← sub_smul] at h1
  have hc' : c = ((m ^ 3 - m : ℤ) : ℂ) / 12 := by
    rw [← smul_one_injective h1]
    push_cast
    ring
  rw [← hc', ← hc]
  abel

/-- The Virasoro relations with central charge `1`:
`[L m, L n] = (m - n) L (m + n) + (m³ - m) / 12 δ_{m+n,0}`. -/
theorem lie_L (μ : ℂ) (m n : ℤ) :
    ⁅L μ m, L μ n⁆ = ((m - n : ℤ) : ℂ) • L μ (m + n) +
      (if m + n = 0 then ((m ^ 3 - m : ℤ) : ℂ) / 12 else 0) • 1 := by
  by_cases h : m + n = 0
  · obtain rfl : n = -m := by omega
    rw [if_pos h, add_neg_cancel]
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · have h2 := lie_L_neg_of_pos μ (show 0 < -m by omega)
      rw [neg_neg] at h2
      rw [← lie_skew, h2]
      push_cast
      module
    · simp
    · exact lie_L_neg_of_pos μ hm
  · rw [if_neg h, zero_smul, add_zero, lie_L_of_add_ne_zero μ h]

theorem L_neg_one_apply_one (μ : ℂ) : L μ (-1) 1 = μ • (X 0 : Fock) := by
  have h : Finset.Ioo (0 : ℤ) (-(-1)) = ∅ := by
    ext j
    simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
    omega
  rw [L_apply_one, q, h, if_neg (by omega), Finset.sum_empty, smul_zero, zero_add, add_zero,
    neg_neg, ← x_natCast_add_one 0]
  simp

/-- The action of `L n`, `n > 0`, on a variable. -/
theorem L_apply_x_of_pos (μ : ℂ) {n k : ℤ} (hn : 0 < n) (hk : 0 < k) :
    L μ n (x k) = ((k - n : ℤ) : ℂ) • x (k - n) + if n = k then μ • (1 : Fock) else 0 := by
  have h1 : ∀ j : ℤ, ((d j : Module.End ℂ Fock) * (d (n - j) : Module.End ℂ Fock)) (x k) = 0 := by
    intro j
    rw [Module.End.mul_apply, Derivation.coeFn_coe, Derivation.coeFn_coe, d_x]
    split_ifs <;> simp
  simp only [L, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, h1,
    Finset.sum_const_zero, smul_zero, Derivation.coeFn_coe, M_apply, add_zero]
  rw [D_x n k hk, q_of_nonneg hn.le, x_of_nonpos (show -n ≤ 0 by omega), d_x, if_neg hn.ne']
  have e : (0 < n ∧ n = k) ↔ n = k := by omega
  simp only [e]
  split_ifs <;> simp

theorem L_zero_apply_x (μ : ℂ) (k : ℤ) : L μ 0 (x k) = ((k : ℂ) + μ ^ 2 / 2) • x k := by
  rw [L_zero, LinearMap.add_apply, Derivation.coeFn_coe, D_zero_x, LinearMap.smul_apply,
    Module.End.one_apply, add_smul]

theorem L_one_apply_X_zero (μ : ℂ) : L μ 1 (X 0 : Fock) = μ • (1 : Fock) := by
  have h := L_apply_x_of_pos μ (n := 1) (k := 1) one_pos one_pos
  rw [sub_self, x_of_nonpos le_rfl, smul_zero, zero_add, if_pos rfl] at h
  rw [← h, ← x_natCast_add_one 0]
  rfl

theorem L_apply_X_zero_of_one_lt (μ : ℂ) {n : ℤ} (hn : 1 < n) : L μ n (X 0 : Fock) = 0 := by
  have h := L_apply_x_of_pos μ (n := n) (k := 1) (by omega) one_pos
  rw [x_of_nonpos (show 1 - n ≤ 0 by omega), smul_zero, zero_add, if_neg (by omega)] at h
  rw [← h, ← x_natCast_add_one 0]
  rfl

theorem L_zero_apply_X_zero (μ : ℂ) : L μ 0 (X 0 : Fock) = (1 + μ ^ 2 / 2) • (X 0 : Fock) := by
  have h := L_zero_apply_x μ 1
  rw [← x_natCast_add_one 0]
  simpa using h

/-- The Lie algebra map from the free Lie algebra on generators `L_n` (`some n`) and `C` (`none`)
to the operators on the Fock space: `L_n ↦ L μ n` and `C ↦ 1`. -/
def freeRep (μ : ℂ) : FreeLieAlgebra ℂ (Option ℤ) →ₗ⁅ℂ⁆ Module.End ℂ Fock :=
  FreeLieAlgebra.lift ℂ fun o : Option ℤ => o.elim 1 (L μ)

theorem freeRep_some (μ : ℂ) (n : ℤ) : freeRep μ (FreeLieAlgebra.of ℂ (some n)) = L μ n :=
  FreeLieAlgebra.lift_of_apply _ _

theorem freeRep_none (μ : ℂ) : freeRep μ (FreeLieAlgebra.of ℂ none) = 1 :=
  FreeLieAlgebra.lift_of_apply _ _

/-- The map `freeRep` kills the Virasoro relators
`[L_m, L_n] - (m - n) L_{m+n} - (m³ - m)/12 δ_{m+n,0} C`. -/
theorem freeRep_relator (μ : ℂ) (m n : ℤ) :
    freeRep μ (⁅FreeLieAlgebra.of ℂ (some m), FreeLieAlgebra.of ℂ (some n)⁆ -
      ((m - n : ℤ) : ℂ) • FreeLieAlgebra.of ℂ (some (m + n)) -
      (if m + n = 0 then ((m ^ 3 - m : ℤ) : ℂ) / 12 else 0) • FreeLieAlgebra.of ℂ none) = 0 := by
  rw [map_sub, map_sub, LieHom.map_lie, map_smul, map_smul, freeRep_some, freeRep_some,
    freeRep_some, freeRep_none, lie_L]
  abel

/-- The map `freeRep` kills the relators `[C, L_n]`. -/
theorem freeRep_central (μ : ℂ) (n : ℤ) :
    freeRep μ ⁅FreeLieAlgebra.of ℂ (none : Option ℤ), FreeLieAlgebra.of ℂ (some n)⁆ = 0 := by
  rw [LieHom.map_lie, freeRep_none, one_lie]

/-- The oscillator operators with `L 0` moved by a scalar: `L n - a δ_{n,0}`. -/
def shiftL (μ a : ℂ) (n : ℤ) : Module.End ℂ Fock :=
  L μ n - if n = 0 then a • 1 else 0

/-- Moving `L 0` by the scalar `a` changes the central term by the coboundary `2 a m δ_{m+n,0}`. -/
theorem lie_shiftL (μ a : ℂ) (m n : ℤ) :
    ⁅shiftL μ a m, shiftL μ a n⁆ = ((m - n : ℤ) : ℂ) • shiftL μ a (m + n) +
      (if m + n = 0 then ((m ^ 3 - m : ℤ) : ℂ) / 12 + 2 * a * m else 0) • 1 := by
  have h1 : ∀ k : ℤ, ⁅shiftL μ a m, if k = 0 then a • (1 : Module.End ℂ Fock) else 0⁆ = 0 := by
    intro k
    split_ifs
    · rw [lie_smul', lie_one, smul_zero]
    · rw [lie_zero]
  have h2 : ∀ k : ℤ, ⁅if k = 0 then a • (1 : Module.End ℂ Fock) else 0, L μ n⁆ = 0 := by
    intro k
    split_ifs
    · rw [smul_lie', one_lie, smul_zero]
    · rw [zero_lie]
  have e : ∀ k : ℤ, shiftL μ a k = L μ k - if k = 0 then a • 1 else 0 := fun k => rfl
  rw [e n, lie_sub, h1, sub_zero, e m, sub_lie, h2, sub_zero, lie_L, e (m + n)]
  by_cases h : m + n = 0
  · have hn : (n : ℂ) = -(m : ℂ) := by
      have : n = -m := by omega
      rw [this]
      push_cast
      ring
    rw [if_pos h, if_pos h, if_pos h]
    push_cast
    rw [hn]
    module
  · rw [if_neg h, if_neg h, if_neg h, sub_zero]

/-- The Lie algebra map from the free Lie algebra on generators `L_n` (`some n`) and `C` (`none`)
to the operators on the Fock space with `L_n ↦ shiftL μ a n` and `C ↦ 1`. -/
def freeRepShift (μ a : ℂ) : FreeLieAlgebra ℂ (Option ℤ) →ₗ⁅ℂ⁆ Module.End ℂ Fock :=
  FreeLieAlgebra.lift ℂ fun o : Option ℤ => o.elim 1 (shiftL μ a)

theorem freeRepShift_some (μ a : ℂ) (n : ℤ) :
    freeRepShift μ a (FreeLieAlgebra.of ℂ (some n)) = shiftL μ a n :=
  FreeLieAlgebra.lift_of_apply _ _

theorem freeRepShift_none (μ a : ℂ) : freeRepShift μ a (FreeLieAlgebra.of ℂ none) = 1 :=
  FreeLieAlgebra.lift_of_apply _ _

/-- The map `freeRepShift μ a` kills the relators
`[L_m, L_n] - (m - n) L_{m+n} - k δ_{m+n,0} C` whose central term is
`k = (m³ - m)/12 + 2 a m`. -/
theorem freeRepShift_relator (μ a : ℂ) (m n : ℤ) (k : ℂ)
    (hk : m + n = 0 → k = ((m ^ 3 - m : ℤ) : ℂ) / 12 + 2 * a * m) :
    freeRepShift μ a (⁅FreeLieAlgebra.of ℂ (some m), FreeLieAlgebra.of ℂ (some n)⁆ -
      ((m - n : ℤ) : ℂ) • FreeLieAlgebra.of ℂ (some (m + n)) -
      (if m + n = 0 then k else 0) • FreeLieAlgebra.of ℂ none) = 0 := by
  rw [map_sub, map_sub, LieHom.map_lie, map_smul, map_smul, freeRepShift_some, freeRepShift_some,
    freeRepShift_some, freeRepShift_none, lie_shiftL]
  by_cases h : m + n = 0
  · rw [if_pos h, if_pos h, hk h]
    abel
  · rw [if_neg h, if_neg h]
    abel

/-- The map `freeRepShift μ a` kills the relators `[C, L_n]`. -/
theorem freeRepShift_central (μ a : ℂ) (n : ℤ) :
    freeRepShift μ a ⁅FreeLieAlgebra.of ℂ (none : Option ℤ), FreeLieAlgebra.of ℂ (some n)⁆ = 0 := by
  rw [LieHom.map_lie, freeRepShift_none, one_lie]

section Quotient

variable {R G A : Type*} [CommRing R] [LieRing G] [LieAlgebra R G] [LieRing A] [LieAlgebra R A]

/-- A map of Lie algebras that kills a set of relators descends to the quotient by the ideal
that the relators generate. -/
def quotLieSpanLift (s : Set G) (f : G →ₗ⁅R⁆ A) (hs : ∀ x ∈ s, f x = 0) :
    (G ⧸ LieSubmodule.lieSpan R G s) →ₗ⁅R⁆ A where
  toLinearMap := Submodule.liftQ (LieSubmodule.lieSpan R G s).toSubmodule (f : G →ₗ[R] A)
    fun x hx => LieHom.mem_ker.1
      ((LieSubmodule.lieSpan_le (N := f.ker)).2 (fun y hy => LieHom.mem_ker.2 (hs y hy)) hx)
  map_lie' := by
    intro x y
    obtain ⟨x, rfl⟩ := LieSubmodule.Quotient.surjective_mk' _ x
    obtain ⟨y, rfl⟩ := LieSubmodule.Quotient.surjective_mk' _ y
    exact f.map_lie x y

theorem quotLieSpanLift_mk (s : Set G) (f : G →ₗ⁅R⁆ A) (hs : ∀ x ∈ s, f x = 0) (x : G) :
    quotLieSpanLift s f hs (LieSubmodule.Quotient.mk x) = f x :=
  rfl

end Quotient

/-- The class of the generator `C` is not zero in the quotient of the free Lie algebra by any
set of relators that `freeRepShift μ a` kills: it acts on the Fock space as the identity. -/
theorem mk_of_none_ne_zero (μ a : ℂ) (s : Set (FreeLieAlgebra ℂ (Option ℤ)))
    (hs : ∀ y ∈ s, freeRepShift μ a y = 0) :
    (LieSubmodule.Quotient.mk (FreeLieAlgebra.of ℂ none) :
      FreeLieAlgebra ℂ (Option ℤ) ⧸ LieSubmodule.lieSpan ℂ (FreeLieAlgebra ℂ (Option ℤ)) s) ≠
        0 := by
  intro h
  have h1 := congrArg (quotLieSpanLift s (freeRepShift μ a) hs) h
  rw [map_zero, quotLieSpanLift_mk, freeRepShift_none] at h1
  exact one_ne_zero h1

/-- The map `freeRep μ` kills every relator of the Virasoro algebra. -/
theorem freeRep_eq_zero_of_mem (μ : ℂ) (y : FreeLieAlgebra ℂ (Option ℤ))
    (hy : y ∈ (Set.range fun p : ℤ × ℤ =>
        ⁅FreeLieAlgebra.of ℂ (some p.1), FreeLieAlgebra.of ℂ (some p.2)⁆ -
          ((p.1 - p.2 : ℤ) : ℂ) • FreeLieAlgebra.of ℂ (some (p.1 + p.2)) -
          (if p.1 + p.2 = 0 then ((p.1 ^ 3 - p.1 : ℤ) : ℂ) / 12 else 0) •
            FreeLieAlgebra.of ℂ none) ∪
      Set.range fun n : ℤ =>
        ⁅FreeLieAlgebra.of ℂ (none : Option ℤ), FreeLieAlgebra.of ℂ (some n)⁆) :
    freeRep μ y = 0 := by
  rcases hy with ⟨p, rfl⟩ | ⟨n, rfl⟩
  · exact freeRep_relator μ p.1 p.2
  · exact freeRep_central μ n

section Module

variable (μ : ℂ) (s : Set (FreeLieAlgebra ℂ (Option ℤ))) (hs : ∀ y ∈ s, freeRep μ y = 0)

/-- The Fock space as a module over the quotient of the free Lie algebra by relators that
`freeRep μ` kills: the class of a generator acts by its operator. -/
abbrev lieRingModule : LieRingModule
    (FreeLieAlgebra ℂ (Option ℤ) ⧸ LieSubmodule.lieSpan ℂ (FreeLieAlgebra ℂ (Option ℤ)) s) Fock :=
  LieRingModule.compLieHom Fock (quotLieSpanLift s (freeRep μ) hs)

theorem lieModule : @LieModule ℂ _ Fock _ _ _ _ _ (lieRingModule μ s hs) :=
  LieModule.compLieHom Fock (quotLieSpanLift s (freeRep μ) hs)

theorem lieRingModule_bracket_mk (y : FreeLieAlgebra ℂ (Option ℤ)) (f : Fock) :
    (lieRingModule μ s hs).bracket (LieSubmodule.Quotient.mk y) f = freeRep μ y f :=
  rfl

end Module

end Virasoro.Oscillator

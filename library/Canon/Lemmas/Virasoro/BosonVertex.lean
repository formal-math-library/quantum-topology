/-
The vertex operator of a free boson and its commutators with the Virasoro operators.
-/
import Canon.Lemmas.Virasoro.FockForm
import Mathlib.Algebra.Polynomial.Monomial

/-!
# The vertex operator of a free boson

For a charge `μ` the vertex operator `exp(μ ∑ x_k z^k) exp(-μ ∑ k⁻¹ z^{-k} ∂/∂x_k)` maps the Fock
space of momentum `ν` to that of momentum `ν + μ`; its coefficient of `z^j` is
`Virasoro.Oscillator.vertexCoeff μ j`.  It satisfies `[a k, V(z)] = μ z^k V(z)`, and therefore
`[L n, V(z)] = z^n (z ∂ + (n + 1) μ²/2) V(z)` when its powers of `z` are shifted by `μν`: it is a
primary field of weight `μ²/2`.

## Main definitions and results

* `Virasoro.Oscillator.creationCoeff μ j`: the coefficient of `z^j` in `exp(μ ∑ x_k z^k)`.
* `Virasoro.Oscillator.vertexCoeff μ j`: the coefficient of `z^j` of the vertex operator.
* `Virasoro.Oscillator.L_vertexCoeff`: the commutator with `L n`.
-/

noncomputable section

open MvPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Virasoro.Oscillator

/-- The coefficient of `z^n` in `exp(μ ∑ x_k z^k)`, by the recursion of the exponential. -/
def creationNat (μ : ℂ) : ℕ → Fock
  | 0 => 1
  | n + 1 => (μ / ((n : ℂ) + 1)) •
      ∑ k : Fin (n + 1), ((k : ℕ) + 1 : ℂ) • (X (k : ℕ) * creationNat μ (n - k))
  decreasing_by omega

/-- The coefficient of `z^j` in `exp(μ ∑ x_k z^k)`, for every integer `j`. -/
def creationCoeff (μ : ℂ) (j : ℤ) : Fock := if j < 0 then 0 else creationNat μ j.toNat

/-- There are no negative powers. -/
theorem creationCoeff_of_neg (μ : ℂ) {j : ℤ} (hj : j < 0) : creationCoeff μ j = 0 := if_pos hj

/-- The constant term is `1`. -/
theorem creationCoeff_zero (μ : ℂ) : creationCoeff μ 0 = 1 := by
  simp [creationCoeff, creationNat]

/-- The recursion `m E_m = μ ∑ k x_k E_{m-k}`, the sum taken over any range that reaches `m`. -/
theorem creationCoeff_rec (μ : ℂ) {m : ℤ} {N : ℕ} (h : m ≤ N) :
    μ • ∑ k ∈ Finset.range N, ((k : ℂ) + 1) • (X k * creationCoeff μ (m - 1 - k)) =
      (m : ℂ) • creationCoeff μ m := by
  rcases lt_or_ge 0 m with hm | hm
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = (n : ℤ) + 1 := ⟨(m - 1).toNat, by omega⟩
    rw [← Finset.sum_subset (Finset.range_mono (show n + 1 ≤ N by omega)) fun k _ hk => by
      rw [Finset.mem_range] at hk
      rw [creationCoeff_of_neg μ (show (n : ℤ) + 1 - 1 - k < 0 by omega), mul_zero, smul_zero]]
    have h1 : creationCoeff μ ((n : ℤ) + 1) = creationNat μ (n + 1) := by
      rw [creationCoeff, if_neg (by omega), show ((n : ℤ) + 1).toNat = n + 1 by omega]
    have h2 : ∀ k : Fin (n + 1),
        creationCoeff μ ((n : ℤ) + 1 - 1 - (k : ℕ)) = creationNat μ (n - k) := fun k => by
      rw [creationCoeff, if_neg (by omega),
        show ((n : ℤ) + 1 - 1 - (k : ℕ)).toNat = n - k by omega]
    rw [h1, creationNat, smul_smul, Finset.sum_range]
    simp only [h2]
    congr 1
    push_cast
    field_simp [Nat.cast_add_one_ne_zero n]
  · rw [Finset.sum_eq_zero fun k _ => by
      rw [creationCoeff_of_neg μ (show m - 1 - k < 0 by omega), mul_zero, smul_zero], smul_zero]
    rcases eq_or_lt_of_le hm with rfl | hm
    · simp
    · rw [creationCoeff_of_neg μ hm, smul_zero]

/-- The derivative of `exp(μ ∑ x_k z^k)` by `x_k` is `μ z^k` times it. -/
theorem pderiv_creationCoeff (μ : ℂ) (i : ℕ) (j : ℤ) :
    pderiv i (creationCoeff μ j) = μ • creationCoeff μ (j - ((i : ℤ) + 1)) := by
  rcases lt_or_ge j 0 with hj | hj
  · rw [creationCoeff_of_neg μ hj, creationCoeff_of_neg μ (by omega), map_zero, smul_zero]
  lift j to ℕ using hj
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    obtain _ | n := j
    · rw [Nat.cast_zero, creationCoeff_zero, pderiv_one, creationCoeff_of_neg μ (by omega),
        smul_zero]
    have hrec := creationCoeff_rec μ (m := (n : ℤ) + 1) (N := n + 1) (by simp)
    have h := congrArg (pderiv i) hrec
    simp only [Derivation.map_smul, map_sum, Derivation.leibniz, smul_eq_mul] at h
    have hterm : ∀ k ∈ Finset.range (n + 1),
        ((k : ℂ) + 1) • (X k * pderiv i (creationCoeff μ ((n : ℤ) + 1 - 1 - k)) +
            creationCoeff μ ((n : ℤ) + 1 - 1 - k) * pderiv i (X k : Fock)) =
          μ • (((k : ℂ) + 1) • (X k * creationCoeff μ ((n : ℤ) - i - 1 - k))) +
            if k = i then ((i : ℂ) + 1) • creationCoeff μ ((n : ℤ) - i) else 0 := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [show ((n : ℤ) + 1 - 1 - k) = ((n - k : ℕ) : ℤ) by omega, ih _ (by omega), pderiv_X,
        show ((n - k : ℕ) : ℤ) - ((i : ℤ) + 1) = (n : ℤ) - i - 1 - k by omega]
      by_cases hki : k = i
      · subst hki
        rw [if_pos rfl, Pi.single_eq_same, mul_one, smul_add, mul_smul_comm, smul_comm μ,
          show ((n - k : ℕ) : ℤ) = (n : ℤ) - k by omega]
      · rw [if_neg hki, Pi.single_eq_of_ne hki, mul_zero, add_zero, add_zero, mul_smul_comm,
          smul_comm μ]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.smul_sum,
      creationCoeff_rec μ (show (n : ℤ) - i ≤ (n + 1 : ℕ) by omega), Finset.sum_ite_eq'] at h
    have hlast : (if i ∈ Finset.range (n + 1) then
        ((i : ℂ) + 1) • creationCoeff μ ((n : ℤ) - i) else 0) =
          ((i : ℂ) + 1) • creationCoeff μ ((n : ℤ) - i) := by
      split_ifs with hi
      · rfl
      · rw [Finset.mem_range] at hi
        rw [creationCoeff_of_neg μ (by omega), smul_zero]
    rw [hlast] at h
    push_cast
    rw [show (n : ℤ) + 1 - ((i : ℤ) + 1) = (n : ℤ) - i by ring]
    refine (smul_right_injective Fock (Nat.cast_add_one_ne_zero n : ((n : ℂ) + 1) ≠ 0)) ?_
    push_cast at h
    beta_reduce
    rw [← h]
    module

/-- The level of the coefficient of `z^j` is `j`. -/
theorem D_zero_creationCoeff (μ : ℂ) (j : ℤ) :
    D 0 (creationCoeff μ j) = (j : ℂ) • creationCoeff μ j := by
  rcases lt_or_ge j 0 with hj | hj
  · rw [creationCoeff_of_neg μ hj, map_zero, smul_zero]
  lift j to ℕ using hj
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    obtain _ | n := j
    · rw [Nat.cast_zero, creationCoeff_zero, D_one, Int.cast_zero, zero_smul]
    have hrec := creationCoeff_rec μ (m := (n : ℤ) + 1) (N := n + 1) (by simp)
    have h := congrArg (D 0) hrec
    simp only [Derivation.map_smul, map_sum, Derivation.leibniz, smul_eq_mul] at h
    have hterm : ∀ k ∈ Finset.range (n + 1),
        ((k : ℂ) + 1) • (X k * D 0 (creationCoeff μ ((n : ℤ) + 1 - 1 - k)) +
            creationCoeff μ ((n : ℤ) + 1 - 1 - k) * D 0 (X k : Fock)) =
          ((n : ℂ) + 1) • (((k : ℂ) + 1) • (X k * creationCoeff μ ((n : ℤ) + 1 - 1 - k))) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [show ((n : ℤ) + 1 - 1 - k) = ((n - k : ℕ) : ℤ) by omega, ih _ (by omega), D_zero_X,
        mul_smul_comm, mul_smul_comm, mul_comm (creationCoeff μ _) (X k), ← add_smul, smul_comm]
      congr 1
      rw [Int.cast_natCast, Nat.cast_sub (by omega)]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, smul_comm μ, hrec] at h
    refine (smul_right_injective Fock (Nat.cast_add_one_ne_zero n : ((n : ℂ) + 1) ≠ 0)) ?_
    push_cast at h ⊢
    exact h.symm

/-- The substitution `x_{i+1} ↦ x_{i+1} - μ w^{i+1}/(i+1)`, `w = z⁻¹`: the action of
`exp(-μ ∑ k⁻¹ z^{-k} ∂/∂x_k)`. -/
def shiftVariables (μ : ℂ) : Fock →ₐ[ℂ] Polynomial Fock :=
  MvPolynomial.aeval fun i : ℕ =>
    Polynomial.C (X i) - Polynomial.C (C (μ / ((i : ℂ) + 1))) * Polynomial.X ^ (i + 1)

/-- The sum `∑ E_{j+m} P_m` that multiplies a polynomial in `w = z⁻¹` by the exponential and
reads the coefficient of `z^j`. -/
def gatherCoeff (μ : ℂ) (j : ℤ) : Polynomial Fock →ₗ[ℂ] Fock :=
  Polynomial.lsum fun m => LinearMap.mulLeft ℂ (creationCoeff μ (j + m))

/-- The coefficient of `z^j` of the vertex operator of charge `μ`. -/
def vertexCoeff (μ : ℂ) (j : ℤ) : Module.End ℂ Fock :=
  gatherCoeff μ j ∘ₗ (shiftVariables μ).toLinearMap

/-- A monomial in `w` shifts the index. -/
theorem gatherCoeff_C_mul_X_pow (μ : ℂ) (j : ℤ) (k : ℕ) (f : Fock) (P : Polynomial Fock) :
    gatherCoeff μ j (Polynomial.C f * Polynomial.X ^ k * P) = f * gatherCoeff μ (j + k) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq, mul_add]
  | monomial m g =>
    rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.monomial_mul_monomial]
    simp only [gatherCoeff, Polynomial.lsum_apply, Polynomial.sum_monomial_index,
      LinearMap.mulLeft_apply, mul_zero]
    push_cast
    rw [show j + ((k : ℤ) + m) = j + k + m by ring]
    ring

/-- On the vacuum the vertex operator is the exponential. -/
theorem vertexCoeff_one (μ : ℂ) (j : ℤ) : vertexCoeff μ j 1 = creationCoeff μ j := by
  rw [vertexCoeff, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one,
    ← Polynomial.monomial_zero_one, gatherCoeff, Polynomial.lsum_apply,
    Polynomial.sum_monomial_index _ _ (by simp)]
  simp

/-- The vertex operator and multiplication by a variable. -/
theorem vertexCoeff_X_mul (μ : ℂ) (j : ℤ) (i : ℕ) (p : Fock) :
    vertexCoeff μ j (X i * p) =
      X i * vertexCoeff μ j p - (μ / ((i : ℂ) + 1)) • vertexCoeff μ (j + ((i : ℤ) + 1)) p := by
  simp only [vertexCoeff, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
  rw [show shiftVariables μ (X i) = Polynomial.C (X i) * Polynomial.X ^ 0 -
      Polynomial.C (C (μ / ((i : ℂ) + 1))) * Polynomial.X ^ (i + 1) by simp [shiftVariables],
    sub_mul, map_sub, gatherCoeff_C_mul_X_pow, gatherCoeff_C_mul_X_pow, smul_eq_C_mul]
  simp

/-- The vertex operator and a constant. -/
theorem vertexCoeff_C (μ : ℂ) (j : ℤ) (c : ℂ) :
    vertexCoeff μ j (C c) = c • creationCoeff μ j := by
  rw [show (C c : Fock) = c • (1 : Fock) by rw [smul_eq_C_mul, mul_one], map_smul, vertexCoeff_one]

/-- `[∂/∂x_k, V(z)] = μ z^k V(z)`. -/
theorem pderiv_vertexCoeff (μ : ℂ) (i : ℕ) (j : ℤ) (p : Fock) :
    pderiv i (vertexCoeff μ j p) =
      vertexCoeff μ j (pderiv i p) + μ • vertexCoeff μ (j - ((i : ℤ) + 1)) p := by
  induction p using MvPolynomial.induction_on generalizing j with
  | C c =>
    rw [vertexCoeff_C, vertexCoeff_C, pderiv_C, map_zero, zero_add, Derivation.map_smul,
      pderiv_creationCoeff, smul_comm]
  | add p q hp hq => simp only [map_add, hp, hq, smul_add]; abel
  | mul_X p k hp =>
    rw [mul_comm p, vertexCoeff_X_mul, vertexCoeff_X_mul, map_sub, Derivation.map_smul,
      Derivation.leibniz, Derivation.leibniz, hp, hp, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_add, vertexCoeff_X_mul,
      show j + ((k : ℤ) + 1) - ((i : ℤ) + 1) = j - ((i : ℤ) + 1) + ((k : ℤ) + 1) by ring,
      pderiv_X]
    by_cases hki : k = i
    · subst hki
      rw [Pi.single_eq_same, mul_one, mul_one, mul_add, mul_smul_comm]
      module
    · rw [Pi.single_eq_of_ne hki, mul_zero, mul_zero, map_zero, mul_add, mul_smul_comm]
      module

/-- `[a k, V(z)] = μ z^k V(z)` between the momenta `ν` and `ν + μ`. -/
theorem a_vertexCoeff (μ ν : ℂ) (k j : ℤ) (p : Fock) :
    a (ν + μ) k (vertexCoeff μ j p) =
      vertexCoeff μ j (a ν k p) + μ • vertexCoeff μ (j - k) p := by
  rcases eq_zero_or_natCast_add_one k with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [a_zero_apply, a_zero_apply, map_smul, sub_zero, add_smul]
  · rw [a_natCast_add_one, a_natCast_add_one, pderiv_vertexCoeff]
  · rw [a_neg_natCast_add_one, a_neg_natCast_add_one, map_smul, vertexCoeff_X_mul, smul_sub,
      smul_smul, mul_div_cancel₀ _ (Nat.cast_add_one_ne_zero i), sub_neg_eq_add, sub_add_cancel]

/-- The coefficient of `z^j` raises the level by `j`. -/
theorem D_zero_vertexCoeff (μ : ℂ) (j : ℤ) (p : Fock) :
    D 0 (vertexCoeff μ j p) = vertexCoeff μ j (D 0 p) + (j : ℂ) • vertexCoeff μ j p := by
  induction p using MvPolynomial.induction_on generalizing j with
  | C c =>
    rw [vertexCoeff_C, Derivation.map_smul, D_zero_creationCoeff,
      show D 0 (C c : Fock) = 0 from derivation_C _ c, map_zero, zero_add, smul_comm]
  | add p q hp hq => simp only [map_add, hp, hq, smul_add]; abel
  | mul_X p k hp =>
    rw [mul_comm p, vertexCoeff_X_mul, map_sub, Derivation.map_smul, Derivation.leibniz,
      Derivation.leibniz, hp, hp, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add,
      D_zero_X, vertexCoeff_X_mul, mul_smul_comm, mul_smul_comm, map_smul, mul_comm p,
      vertexCoeff_X_mul, mul_add, mul_smul_comm, mul_comm (vertexCoeff μ j p) (X k)]
    push_cast
    module

/-- `L n` lowers the level by `n`. -/
theorem D_zero_L (μ : ℂ) (n : ℤ) (p : Fock) :
    D 0 (L μ n p) = L μ n (D 0 p) - (n : ℂ) • L μ n p := by
  have h := congrArg (fun T : Module.End ℂ Fock => T p) (lie_L_zero_L μ n)
  simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
    LinearMap.smul_apply, L_zero, LinearMap.add_apply, Module.End.one_apply,
    Derivation.coeFn_coe, map_add, map_smul] at h
  rw [sub_eq_iff_eq_add] at h
  refine add_right_cancel (b := (μ ^ 2 / 2) • L μ n p) ?_
  rw [h]
  module

/-- A polynomial with all derivatives zero is constant. -/
theorem eq_C_of_forall_pderiv {p : Fock} (h : ∀ i, pderiv i p = 0) : p = C (coeff 0 p) := by
  classical
  ext s
  rw [coeff_C]
  split_ifs with hs
  · rw [hs]
  · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 (Ne.symm hs)
    have h1 := congrArg (coeff (s - Finsupp.single i 1)) (h i)
    rw [coeff_pderiv, coeff_zero, Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.1 hi),
      mul_eq_zero] at h1
    exact h1.resolve_right (Nat.cast_add_one_ne_zero _)

/-- The pairing of a variable times a polynomial with the exponential. -/
theorem form_x_mul_creationCoeff (μ : ℂ) {k : ℤ} (hk : 0 < k) (m : ℤ) (f : Fock) :
    form (x k * f) (creationCoeff μ m) = μ / k * form f (creationCoeff μ (m - k)) := by
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, k = (i : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
  rw [x_natCast_add_one, form_X_mul, pderiv_creationCoeff, map_smul, smul_eq_mul]
  push_cast
  ring

/-- The constant term of the vertex operator after a variable. -/
theorem coeff_zero_vertexCoeff_x_mul (μ : ℂ) {k : ℤ} (hk : 0 < k) (j : ℤ) (f : Fock) :
    coeff 0 (vertexCoeff μ j (x k * f)) = -(μ / k) * coeff 0 (vertexCoeff μ (j + k) f) := by
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, k = (i : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
  rw [x_natCast_add_one, vertexCoeff_X_mul, coeff_sub, coeff_smul, coeff_X_mul',
    if_neg (by simp), smul_eq_mul]
  push_cast
  ring

/-- The failure of the commutator rule of `L n`, at the power `j`. -/
def wardDefect (μ ν : ℂ) (n j : ℤ) (p : Fock) : Fock :=
  L (ν + μ) n (vertexCoeff μ j p) - vertexCoeff μ j (L ν n p) -
    (((j - n : ℤ) : ℂ) + μ * ν + ((n : ℂ) + 1) * μ ^ 2 / 2) • vertexCoeff μ (j - n) p

/-- The failure commutes with the Heisenberg operators as the vertex operator does. -/
theorem wardDefect_a (μ ν : ℂ) (n j k : ℤ) (p : Fock) :
    wardDefect μ ν n j (a ν k p) =
      a (ν + μ) k (wardDefect μ ν n j p) - μ • wardDefect μ ν n (j - k) p := by
  have hT : ∀ (i k : ℤ) (p : Fock), vertexCoeff μ i (a ν k p) =
      a (ν + μ) k (vertexCoeff μ i p) - μ • vertexCoeff μ (i - k) p := fun i k p => by
    rw [a_vertexCoeff]; abel
  simp only [wardDefect, hT, L_a_apply, map_sub, map_smul]
  rw [show j - (n + k) = j - n - k by ring, show j - k - n = j - n - k by ring]
  push_cast
  module

/-- The failure vanishes on the vacuum, at the power `n`. -/
theorem coeff_zero_wardDefect_one (μ ν : ℂ) (n : ℤ) :
    coeff 0 (wardDefect μ ν n n 1) = 0 := by
  rw [wardDefect, vertexCoeff_one, vertexCoeff_one, sub_self, creationCoeff_zero, coeff_sub,
    coeff_sub, coeff_smul, coeff_zero_one, smul_eq_mul, mul_one, ← form_one_left,
    form_comm, form_L_left, form_comm, Int.cast_zero, zero_add]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [creationCoeff_of_neg μ hn, map_zero, L_apply_one, if_neg hn.ne, add_zero, map_add,
      coeff_add, map_smul, coeff_smul]
    have hx : coeff 0 (vertexCoeff μ n (x (-n))) = μ / n := by
      rw [← mul_one (x (-n)), coeff_zero_vertexCoeff_x_mul μ (by omega), vertexCoeff_one,
        add_neg_cancel, creationCoeff_zero, coeff_zero_one, Int.cast_neg, div_neg, neg_neg,
        mul_one]
    have hq : coeff 0 (vertexCoeff μ n (q n)) = ((-n - 1 : ℤ) : ℂ) * (μ ^ 2 / 2) := by
      rw [q, map_smul, map_sum, coeff_smul, coeff_sum,
        Finset.sum_congr rfl (g := fun _ => μ ^ 2) fun j hj => by
          rw [Finset.mem_Ioo] at hj
          rw [map_smul, coeff_smul, coeff_zero_vertexCoeff_x_mul μ hj.1,
            ← mul_one (x (-n - j)), coeff_zero_vertexCoeff_x_mul μ (by omega), vertexCoeff_one,
            show n + j + (-n - j) = 0 by ring, creationCoeff_zero, coeff_zero_one, smul_eq_mul]
          have h1 : (j : ℂ) ≠ 0 := by exact_mod_cast hj.1.ne'
          have h2 : (((-n - j : ℤ)) : ℂ) ≠ 0 := by exact_mod_cast (show -n - j ≠ 0 by omega)
          push_cast at h2 ⊢
          field_simp,
        Finset.sum_const, Int.card_Ioo, nsmul_eq_mul, smul_eq_mul]
      rw [← Int.cast_natCast (R := ℂ), Int.toNat_of_nonneg (by omega)]
      push_cast
      ring
    rw [hx, hq, smul_eq_mul]
    have h0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne
    push_cast
    field_simp
    ring
  · rw [creationCoeff_zero, neg_zero, form_comm, form_one_left, coeff_zero_L_one, if_pos rfl,
      L_zero_apply_one, map_smul, vertexCoeff_one, creationCoeff_zero, coeff_smul, coeff_zero_one,
      smul_eq_mul]
    push_cast
    ring
  · rw [L_apply_one_of_pos ν hn, map_zero, coeff_zero, L_apply_one, if_neg (by omega), add_zero,
      map_add, neg_neg, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    have hx : form (x n) (creationCoeff μ n) = μ / n := by
      rw [← mul_one (x n), form_x_mul_creationCoeff μ hn, sub_self, creationCoeff_zero,
        form_one_left, coeff_zero_one, mul_one]
    have hq : form (q (-n)) (creationCoeff μ n) = ((n - 1 : ℤ) : ℂ) * (μ ^ 2 / 2) := by
      rw [q, neg_neg, map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply,
        Finset.sum_congr rfl (g := fun _ => μ ^ 2) fun j hj => by
          rw [Finset.mem_Ioo] at hj
          rw [map_smul, LinearMap.smul_apply, form_x_mul_creationCoeff μ hj.1,
            ← mul_one (x (n - j)), form_x_mul_creationCoeff μ (by omega), sub_self,
            creationCoeff_zero, form_one_left, coeff_zero_one, smul_eq_mul]
          have h1 : (j : ℂ) ≠ 0 := by exact_mod_cast hj.1.ne'
          have h2 : (((n - j : ℤ)) : ℂ) ≠ 0 := by exact_mod_cast (show n - j ≠ 0 by omega)
          push_cast at h2 ⊢
          field_simp,
        Finset.sum_const, Int.card_Ioo, nsmul_eq_mul, smul_eq_mul]
      rw [← Int.cast_natCast (R := ℂ), Int.toNat_of_nonneg (by omega)]
      push_cast
      ring
    rw [hx, hq, smul_eq_mul]
    have h0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast
    field_simp
    ring

/-- The failure vanishes on the vacuum. -/
theorem wardDefect_one (μ ν : ℂ) (n j : ℤ) : wardDefect μ ν n j 1 = 0 := by
  have hlev : ∀ j : ℤ, D 0 (wardDefect μ ν n j 1) =
      ((j - n : ℤ) : ℂ) • wardDefect μ ν n j 1 := fun j => by
    simp only [wardDefect, map_sub, Derivation.map_smul, D_zero_L, D_zero_vertexCoeff, D_one,
      map_smul, map_zero, zero_add, zero_sub, map_neg]
    push_cast
    module
  have hder : ∀ (j : ℤ) (i : ℕ), pderiv i (wardDefect μ ν n j 1) =
      μ • wardDefect μ ν n (j - ((i : ℤ) + 1)) 1 := fun j i => by
    have h := wardDefect_a μ ν n j ((i : ℤ) + 1) 1
    rw [a_natCast_add_one, a_natCast_add_one, pderiv_one] at h
    have h0 : wardDefect μ ν n j 0 = 0 := by simp [wardDefect]
    rw [h0] at h
    exact sub_eq_zero.1 h.symm
  have hzero : ∀ (j : ℤ) (s : ℕ →₀ ℕ), (level s : ℤ) ≠ j - n →
      coeff s (wardDefect μ ν n j 1) = 0 := fun j s hs => by
    have h := congrArg (coeff s) (hlev j)
    rw [coeff_D_zero, coeff_smul, smul_eq_mul] at h
    exact (mul_eq_mul_right_iff.1 h).resolve_left (by exact_mod_cast hs)
  suffices ∀ (d : ℕ) (j : ℤ), j - n < d → wardDefect μ ν n j 1 = 0 from
    this ((j - n).toNat + 1) j (by omega)
  intro d
  induction d with
  | zero =>
    intro j hj
    refine MvPolynomial.ext _ _ fun s => ?_
    rw [coeff_zero]
    exact hzero j s (by omega)
  | succ d ih =>
    intro j hj
    rw [eq_C_of_forall_pderiv (p := wardDefect μ ν n j 1) fun i => by
      rw [hder, ih _ (by omega), smul_zero]]
    by_cases hjn : j = n
    · rw [hjn, coeff_zero_wardDefect_one, map_zero]
    · rw [hzero j 0 (by simp [level]; omega), map_zero]

/-- The vertex operator is primary of weight `μ²/2`: the commutator with `L n` between the
momenta `ν` and `ν + μ`, the powers of `z` being shifted by `μν`. -/
theorem L_vertexCoeff (μ ν : ℂ) (n j : ℤ) (p : Fock) :
    L (ν + μ) n (vertexCoeff μ j p) - vertexCoeff μ j (L ν n p) =
      (((j - n : ℤ) : ℂ) + μ * ν + ((n : ℂ) + 1) * μ ^ 2 / 2) • vertexCoeff μ (j - n) p := by
  have hlin : ∀ (j : ℤ) (c : ℂ) (f g : Fock),
      wardDefect μ ν n j (c • f + g) = c • wardDefect μ ν n j f + wardDefect μ ν n j g :=
    fun j c f g => by
      simp only [wardDefect, map_add, map_smul]
      module
  refine sub_eq_zero.1 ?_
  change wardDefect μ ν n j p = 0
  induction p using MvPolynomial.induction_on generalizing j with
  | C c =>
    rw [show (C c : Fock) = c • (1 : Fock) + 0 by rw [add_zero, smul_eq_C_mul, mul_one], hlin,
      wardDefect_one]
    simp [wardDefect]
  | add p q hp hq =>
    rw [show p + q = (1 : ℂ) • p + q by rw [one_smul], hlin, hp, hq, smul_zero, add_zero]
  | mul_X p i hp =>
    rw [show p * X i = ((i : ℂ) + 1)⁻¹ • a ν (-((i : ℤ) + 1)) p + 0 by
      rw [a_neg_natCast_add_one, smul_smul, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero i),
        one_smul, add_zero, mul_comm], hlin, wardDefect_a, hp, hp]
    simp [wardDefect]

/-- `L (-1)` moves the exponential one step: `E_{j+1} = L (-1) E_j / (j + 1)`. -/
theorem L_neg_one_creationCoeff (μ : ℂ) (j : ℤ) :
    L μ (-1) (creationCoeff μ j) = ((j : ℂ) + 1) • creationCoeff μ (j + 1) := by
  have h := L_vertexCoeff μ 0 (-1) j 1
  rw [zero_add, L_neg_one_apply_one, zero_smul, map_zero, sub_zero, vertexCoeff_one,
    vertexCoeff_one, sub_neg_eq_add] at h
  rw [h]
  congr 1
  push_cast
  ring

end Virasoro.Oscillator

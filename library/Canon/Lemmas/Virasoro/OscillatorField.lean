import Canon.Lemmas.Virasoro.Oscillator
import Mathlib.Algebra.Vertex.VertexOperator

/-!
# The stress–energy field of the free boson

The oscillator operators `L μ n` on the Fock space `ℂ[x₁, x₂, …]` kill every polynomial for
large `n`, so they are the coefficients of a field `T(z) = ∑ L μ n z^{-n-2}`.  Its coefficients
satisfy the Virasoro relations with central charge `1`.
-/

noncomputable section

open MvPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Virasoro.Oscillator

/-- The annihilators `a μ k` kill a given polynomial for large `k`. -/
theorem exists_forall_lt_a_apply_eq_zero (μ : ℂ) (p : Fock) :
    ∃ N : ℤ, ∀ k : ℤ, N < k → a μ k p = 0 := by
  refine ⟨(p.vars.sup id : ℕ) + 1, fun k hk => ?_⟩
  have hk0 : 0 < k := by omega
  have hmem : (k - 1).toNat ∉ p.vars := fun h => by
    have := Finset.le_sup (f := id) h
    simp only [id] at this
    omega
  rw [a, x_of_nonpos (by omega), if_neg hk0.ne', M_zero, smul_zero, add_zero, add_zero,
    Derivation.coeFn_coe, d, if_pos hk0]
  exact pderiv_eq_zero_of_notMem_vars hmem

/-- The commutator of `L μ n` with multiplication by a variable. -/
theorem L_apply_mul_X (μ : ℂ) (n : ℤ) (p : Fock) (i : ℕ) :
    L μ n (p * X i) = X i * L μ n p + a μ (n - ((i : ℤ) + 1)) p := by
  have h := congrArg (fun T : Module.End ℂ Fock => T p)
    (lie_L_M_x μ n ((i : ℤ) + 1) (by omega))
  simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
    M_apply, x_natCast_add_one] at h
  rw [mul_comm p (X i), ← h]
  ring

/-- The operators `L μ n` kill a given polynomial for large `n`. -/
theorem exists_forall_lt_L_apply_eq_zero (μ : ℂ) (p : Fock) :
    ∃ N : ℤ, ∀ n : ℤ, N < n → L μ n p = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, fun n hn => ?_⟩
    have hc : (C c : Fock) = c • (1 : Fock) := by rw [smul_eq_C_mul, mul_one]
    rw [hc, map_smul, L_apply_one_of_pos μ hn, smul_zero]
  | add p q hp hq =>
    obtain ⟨N, hN⟩ := hp
    obtain ⟨N', hN'⟩ := hq
    refine ⟨max N N', fun n hn => ?_⟩
    rw [map_add, hN n (lt_of_le_of_lt (le_max_left _ _) hn),
      hN' n (lt_of_le_of_lt (le_max_right _ _) hn), add_zero]
  | mul_X p i hp =>
    obtain ⟨N, hN⟩ := hp
    obtain ⟨N', hN'⟩ := exists_forall_lt_a_apply_eq_zero μ p
    refine ⟨max N (N' + ((i : ℤ) + 1)), fun n hn => ?_⟩
    have h1 : N < n := lt_of_le_of_lt (le_max_left _ _) hn
    have h2 : N' + ((i : ℤ) + 1) < n := lt_of_le_of_lt (le_max_right _ _) hn
    rw [L_apply_mul_X, hN n h1, hN' _ (by omega), mul_zero, add_zero]

/-- The stress–energy field of the free boson with momentum `μ`: the field
`T(z) = ∑ L μ n z^{-n-2}` on the Fock space. -/
def field (μ : ℂ) : VertexOperator ℂ Fock :=
  VertexOperator.of_coeff (fun k : ℤ => L μ (-k - 2)) fun p => by
    obtain ⟨N, hN⟩ := exists_forall_lt_L_apply_eq_zero μ p
    refine ⟨-N - 2, fun k hk => ?_⟩
    by_contra hlt
    exact hk (hN (-k - 2) (by omega))

/-- The coefficient of `z^{-n-2}` in the stress–energy field of the free boson is `L μ n`. -/
theorem ncoeff_field (μ : ℂ) (n : ℤ) : VertexOperator.ncoeff (field μ) (n + 1) = L μ n := by
  rw [field, VertexOperator.ncoeff_of_coeff]
  congr 1
  ring

/-- The coefficients of the stress–energy field of the free boson satisfy the Virasoro relations
with central charge `1`. -/
theorem ncoeff_field_mul_sub (μ : ℂ) (m n : ℤ) :
    VertexOperator.ncoeff (field μ) (m + 1) * VertexOperator.ncoeff (field μ) (n + 1) -
        VertexOperator.ncoeff (field μ) (n + 1) * VertexOperator.ncoeff (field μ) (m + 1) =
      ((m - n : ℤ) : ℂ) • VertexOperator.ncoeff (field μ) (m + n + 1) +
        (if m + n = 0 then (1 : ℂ) / 12 * ((m ^ 3 - m : ℤ) : ℂ) else 0) •
          (1 : Module.End ℂ Fock) := by
  rw [ncoeff_field, ncoeff_field, ncoeff_field, ← LieRing.of_associative_ring_bracket, lie_L]
  congr 2
  split_ifs <;> ring

/-- The Virasoro relations of the oscillator operators, written with products of operators. -/
theorem L_mul_sub (μ : ℂ) (m n : ℤ) :
    L μ m * L μ n - L μ n * L μ m = ((m - n : ℤ) : ℂ) • L μ (m + n) +
      (if m + n = 0 then ((m ^ 3 - m : ℤ) : ℂ) / 12 else 0) • (1 : Module.End ℂ Fock) := by
  rw [← LieRing.of_associative_ring_bracket, lie_L]

/-- Distinct numbers give distinct multiples of the identity operator of the Fock space. -/
theorem smul_one_end_injective :
    Function.Injective fun c : ℂ => c • (1 : Module.End ℂ Fock) := by
  intro c c' h
  have h1 := congrArg (fun A : Module.End ℂ Fock => A 1) h
  exact smul_one_injective h1

/-- A variable of the Fock space is not a constant. -/
theorem smul_one_ne_X_zero (c : ℂ) : c • (1 : Fock) ≠ X 0 := by
  intro h
  have h8 := congrArg (MvPolynomial.coeff (Finsupp.single 0 1)) h
  have hne : (0 : ℕ →₀ ℕ) ≠ Finsupp.single 0 1 := fun h0 => by
    have := congrArg (fun g : ℕ →₀ ℕ => g 0) h0
    simp at this
  rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_one, if_neg hne, smul_zero,
    MvPolynomial.coeff_X, if_pos rfl] at h8
  exact zero_ne_one h8

/-- `L_1 x₂ = x₁`. -/
theorem L_one_apply_X_one (μ : ℂ) : L μ 1 (X 1 : Fock) = X 0 := by
  have e2 : x 2 = (X 1 : Fock) := by simpa using x_natCast_add_one 1
  have e1 : x 1 = (X 0 : Fock) := by simpa using x_natCast_add_one 0
  have h := L_apply_x_of_pos μ (n := 1) (k := 2) one_pos two_pos
  norm_num at h
  rw [← e2, h, e1]

/-- `L_2 x₂ = μ`. -/
theorem L_two_apply_X_one (μ : ℂ) : L μ 2 (X 1 : Fock) = μ • (1 : Fock) := by
  have e2 : x 2 = (X 1 : Fock) := by simpa using x_natCast_add_one 1
  have h := L_apply_x_of_pos μ (n := 2) (k := 2) two_pos two_pos
  norm_num at h
  rw [← e2, h]

end Virasoro.Oscillator

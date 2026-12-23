import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic.LinearCombination

/-!
# Polynomials over those symmetric in two variables

For two distinct variables `x_i`, `x_j` the polynomial ring is free on `1, x_i` over the
subalgebra of polynomials fixed by the exchange of `x_i` and `x_j`, compatibly with the grading.
-/

universe u

open MvPolynomial

namespace Canon.Lemmas.LinkHomology

variable {k : Type u} [CommRing k] {σ : Type*} [DecidableEq σ] {i j : σ}

omit [DecidableEq σ] in
theorem mul_X_eq_zero (p : MvPolynomial σ k) (h : p * X i = 0) : p = 0 := by
  ext m
  simpa [h] using (coeff_mul_X m i p).symm

theorem mul_X_sub_X_eq_zero (hij : i ≠ j) (p : MvPolynomial σ k) (h : p * (X i - X j) = 0) :
    p = 0 := by
  let φ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
    aeval (Function.update X i (X i + X j))
  let ψ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
    aeval (Function.update X i (X i - X j))
  have hψφ : ψ.comp φ = AlgHom.id k _ := by
    refine algHom_ext fun l ↦ ?_
    by_cases hl : l = i
    · subst hl; simp [φ, ψ, hij.symm]
    · simp [φ, ψ, hl]
  have h' : φ p * X i = 0 := by
    have := congrArg φ h
    simpa [φ, map_mul, map_sub, hij.symm] using this
  have := congrArg ψ (mul_X_eq_zero _ h')
  rwa [← AlgHom.comp_apply, hψφ, map_zero, AlgHom.id_apply] at this

theorem rename_swap_X_add_X (i j : σ) :
    rename (Equiv.swap i j) (X i + X j : MvPolynomial σ k) = X i + X j := by
  simp [add_comm]

theorem rename_swap_X_mul_X (i j : σ) :
    rename (Equiv.swap i j) (X i * X j : MvPolynomial σ k) = X i * X j := by
  simp [mul_comm]

/-- Uniqueness of the coefficients of `1` and `x_i`. -/
theorem eq_zero_of_add_mul_X (hij : i ≠ j) {a b : MvPolynomial σ k}
    (ha : rename (Equiv.swap i j) a = a) (hb : rename (Equiv.swap i j) b = b)
    (h : a + b * X i = 0) : a = 0 ∧ b = 0 := by
  have h' : a + b * X j = 0 := by
    have := congrArg (rename (Equiv.swap i j)) h
    simpa [ha, hb] using this
  have hb0 : b = 0 := by
    refine mul_X_sub_X_eq_zero hij b ?_
    linear_combination h - h'
  exact ⟨by simpa [hb0] using h, hb0⟩

/-- Existence of coefficients of `1` and `x_i`, of the expected degrees. -/
theorem exists_add_mul_X (hij : i ≠ j) {e : ℤ} {r : MvPolynomial σ k}
    (hr : r ∈ weightedHomogeneousSubmodule k (fun _ ↦ (2 : ℤ)) e) :
    ∃ a b, rename (Equiv.swap i j) a = a ∧ rename (Equiv.swap i j) b = b ∧
      a ∈ weightedHomogeneousSubmodule k (fun _ ↦ (2 : ℤ)) e ∧
      b ∈ weightedHomogeneousSubmodule k (fun _ ↦ (2 : ℤ)) (e - 2) ∧ r = a + b * X i := by
  let P : ℤ → MvPolynomial σ k → Prop := fun e r ↦
    ∃ a b, rename (Equiv.swap i j) a = a ∧ rename (Equiv.swap i j) b = b ∧
      a ∈ weightedHomogeneousSubmodule k (fun _ ↦ (2 : ℤ)) e ∧
      b ∈ weightedHomogeneousSubmodule k (fun _ ↦ (2 : ℤ)) (e - 2) ∧ r = a + b * X i
  have hzero : ∀ e, P e 0 := fun e ↦
    ⟨0, 0, map_zero _, map_zero _, Submodule.zero_mem _, Submodule.zero_mem _, by simp⟩
  have hadd : ∀ e r s, P e r → P e s → P e (r + s) := by
    rintro e r s ⟨a, b, ha, hb, hae, hbe, rfl⟩ ⟨a', b', ha', hb', hae', hbe', rfl⟩
    exact ⟨a + a', b + b', by rw [map_add, ha, ha'], by rw [map_add, hb, hb'],
      Submodule.add_mem _ hae hae', Submodule.add_mem _ hbe hbe', by ring⟩
  have hX : ∀ l, IsWeightedHomogeneous (fun _ : σ ↦ (2 : ℤ)) (X l : MvPolynomial σ k) 2 :=
    fun l ↦ isWeightedHomogeneous_X k _ l
  have hmul : ∀ e l r, P e r → P (e + 2) (r * X l) := by
    rintro e l r ⟨a, b, ha, hb, hae, hbe, rfl⟩
    have e₁ : e - 2 + 2 = e := by ring
    have e₂ : e + 2 - 2 = e := by ring
    by_cases hli : l = i
    · subst hli
      refine ⟨-(b * (X l * X j)), a + b * (X l + X j), ?_, ?_, ?_, ?_, by ring⟩
      · rw [map_neg, map_mul, hb, rename_swap_X_mul_X]
      · rw [map_add, map_mul, ha, hb, rename_swap_X_add_X]
      · refine Submodule.neg_mem _ ?_
        have := IsWeightedHomogeneous.mul hbe ((hX l).mul (hX j))
        rwa [show e - 2 + (2 + 2) = e + 2 by ring] at this
      · rw [e₂]
        refine Submodule.add_mem _ hae ?_
        have := IsWeightedHomogeneous.mul hbe ((hX l).add (hX j))
        rwa [e₁] at this
    by_cases hlj : l = j
    · subst hlj
      refine ⟨a * (X i + X l) + b * (X i * X l), -a, ?_, ?_, ?_, ?_, by ring⟩
      · rw [map_add, map_mul, map_mul _ b, ha, hb, rename_swap_X_add_X, rename_swap_X_mul_X]
      · rw [map_neg, ha]
      · refine Submodule.add_mem _ (IsWeightedHomogeneous.mul hae ((hX i).add (hX l))) ?_
        have := IsWeightedHomogeneous.mul hbe ((hX i).mul (hX l))
        rwa [show e - 2 + (2 + 2) = e + 2 by ring] at this
      · rw [e₂]
        exact Submodule.neg_mem _ hae
    · refine ⟨a * X l, b * X l, ?_, ?_, IsWeightedHomogeneous.mul hae (hX l), ?_, by ring⟩
      · rw [map_mul, ha, rename_X, Equiv.swap_apply_of_ne_of_ne hli hlj]
      · rw [map_mul, hb, rename_X, Equiv.swap_apply_of_ne_of_ne hli hlj]
      · rw [e₂]
        have := IsWeightedHomogeneous.mul hbe (hX l)
        rwa [e₁] at this
  have hmono : ∀ (s : σ →₀ ℕ) (c : k),
      P (Finsupp.weight (fun _ ↦ (2 : ℤ)) s) (monomial s c) := by
    intro s
    induction s using Finsupp.induction with
    | zero =>
      intro c
      refine ⟨C c, 0, rename_C _ c, map_zero _, ?_, Submodule.zero_mem _, by simp⟩
      simpa using isWeightedHomogeneous_C (fun _ ↦ (2 : ℤ)) c
    | single_add l m f _ _ ih =>
      intro c
      clear * - ih hmul
      induction m with
      | zero => simpa using ih c
      | succ m ihm =>
        have := hmul _ l _ ihm
        rw [X, monomial_mul, mul_one] at this
        convert this using 2
        · rw [Finsupp.single_add, map_add, map_add, map_add, Finsupp.weight_single (r := 1),
            one_smul]
          ring
        · rw [Finsupp.single_add, add_right_comm]
  rw [← r.support_sum_monomial_coeff]
  refine Finset.sum_induction (fun s ↦ monomial s (coeff s r)) (P e) (hadd e) (hzero e) ?_
  intro s hs
  have := hmono s (coeff s r)
  rwa [hr (mem_support_iff.1 hs)] at this

end Canon.Lemmas.LinkHomology

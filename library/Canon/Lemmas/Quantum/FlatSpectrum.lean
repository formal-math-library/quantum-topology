import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Spectra of reduced density matrices with a known Schmidt decomposition

A Hermitian matrix that is written `U * diagonal p * Uᴴ`, with the columns of `U` orthonormal, has
the numbers `p` as its nonzero eigenvalues, with multiplicity. The reduced density matrix of a
state with amplitudes `M a z` is the Gram matrix `∑ z, M a z * conj (M a' z)` of its rows; when the
rows fall into classes of equal size, equal inner products inside a class and orthogonal rows
across classes, this matrix is a multiple of a projection.

## Main results

* `Matrix.IsHermitian.sum_eigenvalues_eq_of_eq_mul_diagonal_mul`: the sum of a function vanishing
  at zero over the eigenvalues of `U * diagonal p * Uᴴ` is its sum over `p`.
* `Matrix.IsHermitian.card_eigenvalues_ne_zero_of_eq_mul_diagonal_mul`: the count of its nonzero
  eigenvalues.
* `Quantum.FlatSpectrum.exists_eq_mul_diagonal_mul`: the decomposition of a Gram matrix with flat
  blocks.
* `Quantum.FlatSpectrum.sum_negMulLog_eigenvalues`: its entropy is the logarithm of the number
  of blocks.
* `Quantum.FlatSpectrum.card_eigenvalues_ne_zero`, `Quantum.FlatSpectrum.eigenvalue_eq`: the
  number of its nonzero eigenvalues and their common value.
-/

open Matrix Polynomial
open scoped ComplexConjugate

namespace Matrix.IsHermitian

variable {n K : Type*} [Fintype n] [DecidableEq n] [Fintype K] [DecidableEq K]

/-- The eigenvalues of `U * diagonal p * Uᴴ`, for `U` with orthonormal columns, are the numbers
`p`, up to zeros. -/
theorem map_eigenvalues_add_replicate {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (U : Matrix n K ℂ) (p : K → ℝ) (hU : Uᴴ * U = 1)
    (h : A = U * diagonal (fun k => (p k : ℂ)) * Uᴴ) :
    Multiset.replicate (Fintype.card K) (0 : ℝ) + Finset.univ.val.map hA.eigenvalues =
      Multiset.replicate (Fintype.card n) (0 : ℝ) + Finset.univ.val.map p := by
  have key := charpoly_mul_comm' U (diagonal (fun k => (p k : ℂ)) * Uᴴ)
  rw [← Matrix.mul_assoc, ← h, Matrix.mul_assoc, hU, Matrix.mul_one, charpoly_diagonal] at key
  have hr := congrArg Polynomial.roots key
  have hne : (∏ k : K, (X - C (p k : ℂ))) ≠ 0 :=
    (monic_prod_of_monic _ _ fun k _ => monic_X_sub_C _).ne_zero
  rw [roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (charpoly_monic A).ne_zero),
    roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hne), roots_X_pow, roots_X_pow,
    hA.roots_charpoly_eq_eigenvalues,
    roots_prod _ _ hne] at hr
  simp only [roots_X_sub_C, Multiset.bind_singleton] at hr
  have hr' := congrArg (Multiset.map Complex.re) hr
  simpa [Multiset.nsmul_singleton, Multiset.map_add, Multiset.map_replicate, Multiset.map_map,
    Function.comp_def] using hr'

/-- A function that vanishes at zero has the same sum over the eigenvalues of
`U * diagonal p * Uᴴ` as over `p`, for `U` with orthonormal columns. -/
theorem sum_eigenvalues_eq_of_eq_mul_diagonal_mul {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (U : Matrix n K ℂ) (p : K → ℝ) (hU : Uᴴ * U = 1)
    (h : A = U * diagonal (fun k => (p k : ℂ)) * Uᴴ) {β : Type*} [AddCommMonoid β] {f : ℝ → β}
    (hf : f 0 = 0) : ∑ i, f (hA.eigenvalues i) = ∑ k, f (p k) := by
  have h' := congrArg (fun s => (s.map f).sum) (map_eigenvalues_add_replicate hA U p hU h)
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
    hf, smul_zero, zero_add, Multiset.map_map] at h'
  exact h'

/-- The number of nonzero eigenvalues of `U * diagonal p * Uᴴ`, for `U` with orthonormal columns,
is the number of nonzero entries of `p`. -/
theorem card_eigenvalues_ne_zero_of_eq_mul_diagonal_mul {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (U : Matrix n K ℂ) (p : K → ℝ) (hU : Uᴴ * U = 1)
    (h : A = U * diagonal (fun k => (p k : ℂ)) * Uᴴ) :
    Nat.card {i // hA.eigenvalues i ≠ 0} = Nat.card {k // p k ≠ 0} := by
  have h' := sum_eigenvalues_eq_of_eq_mul_diagonal_mul hA U p hU h
    (f := fun x : ℝ => if x ≠ 0 then (1 : ℕ) else 0) (by simp)
  simp only [Finset.sum_boole, Nat.cast_id] at h'
  simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using h'

/-- Every nonzero eigenvalue of `U * diagonal p * Uᴴ`, for `U` with orthonormal columns, is one of
the numbers `p`. -/
theorem exists_eq_of_eq_mul_diagonal_mul {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (U : Matrix n K ℂ) (p : K → ℝ) (hU : Uᴴ * U = 1)
    (h : A = U * diagonal (fun k => (p k : ℂ)) * Uᴴ) {i : n} (hi : hA.eigenvalues i ≠ 0) :
    ∃ k, p k = hA.eigenvalues i := by
  have hmem : hA.eigenvalues i ∈
      Multiset.replicate (Fintype.card n) (0 : ℝ) + Finset.univ.val.map p := by
    rw [← map_eigenvalues_add_replicate hA U p hU h]
    exact Multiset.mem_add.2 (Or.inr (Multiset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩))
  rcases Multiset.mem_add.1 hmem with h0 | h0
  · exact absurd (Multiset.eq_of_mem_replicate h0) hi
  · obtain ⟨k, -, hk⟩ := Multiset.mem_map.1 h0
    exact ⟨k, hk⟩

end Matrix.IsHermitian

namespace Quantum.FlatSpectrum

variable {A Z K : Type*} [Fintype A] [DecidableEq A] [Fintype Z] [Fintype K] [DecidableEq K]
  (M : A → Z → ℂ) (S : Finset A) (f : A → K) (m : ℕ) (N : ℂ)

/-- A Gram matrix of rows supported on `S`, with the inner product `N` inside each class of `f`
and `0` across classes, the classes having `m` rows each and the total squared norm being `1`, is
`U * diagonal (1 / card K) * Uᴴ` for a matrix `U` with orthonormal columns. -/
theorem exists_eq_mul_diagonal_mul (ρ : Matrix A A ℂ)
    (hρ : ∀ a a', ρ a a' = ∑ z, M a z * conj (M a' z))
    (hsupp : ∀ a, a ∉ S → ∀ z, M a z = 0) (hm : 0 < m)
    (hfib : ∀ k, (S.filter fun a => f a = k).card = m)
    (hgram : ∀ a ∈ S, ∀ a' ∈ S, ∑ z, M a z * conj (M a' z) = if f a = f a' then N else 0)
    (hnorm : ∑ a, ∑ z, M a z * conj (M a z) = 1) :
    ∃ U : Matrix A K ℂ, Uᴴ * U = 1 ∧
      ρ = U * diagonal (fun _ => (((Fintype.card K : ℝ)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
  have hcard : S.card = Fintype.card K * m := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) fun a _ => Finset.mem_univ _]
    simp [hfib]
  have hN : N * ((Fintype.card K : ℂ) * m) = 1 := by
    rw [← hnorm, ← Finset.sum_subset (Finset.subset_univ S) (fun a _ ha => by simp [hsupp a ha]),
      Finset.sum_congr rfl fun a ha => hgram a ha a ha]
    simp [hcard, mul_comm]
  set s : ℝ := (Real.sqrt m)⁻¹ with hs
  have hss : (s : ℂ) * s = (m : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, hs, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg m)]
    simp
  refine ⟨Matrix.of fun a k => if a ∈ S ∧ f a = k then (s : ℂ) else 0, ?_, ?_⟩
  · ext k k'
    simp only [mul_apply, conjTranspose_apply, of_apply, one_apply]
    by_cases hk : k = k'
    · subst hk
      rw [if_pos rfl, ← Finset.sum_subset (Finset.subset_univ (S.filter fun a => f a = k))
        (fun a _ ha => by simp [show ¬(a ∈ S ∧ f a = k) from fun h => ha (by simp [h.1, h.2])])]
      rw [Finset.sum_eq_card_nsmul fun a ha => by
        rw [Finset.mem_filter] at ha
        rw [if_pos ha, Complex.star_def, Complex.conj_ofReal, hss], hfib, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hm.ne')
    · rw [if_neg hk]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases h1 : a ∈ S ∧ f a = k
      · rw [if_neg (show ¬(a ∈ S ∧ f a = k') from fun h => hk (h1.2.symm.trans h.2)), mul_zero]
      · rw [if_neg h1, star_zero, zero_mul]
  · ext a a'
    rw [hρ, mul_apply]
    simp only [mul_diagonal, conjTranspose_apply, of_apply]
    by_cases ha : a ∈ S
    · by_cases ha' : a' ∈ S
      · rw [hgram a ha a' ha']
        simp only [ha, ha', true_and, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          if_true]
        by_cases hf : f a = f a'
        · rw [if_pos hf, if_pos hf.symm, Complex.star_def, Complex.conj_ofReal, mul_right_comm, hss,
            Complex.ofReal_inv, Complex.ofReal_natCast, ← mul_inv]
          exact eq_inv_of_mul_eq_one_left (by rw [mul_comm (m : ℂ)]; exact hN)
        · rw [if_neg hf, if_neg (Ne.symm hf)]
          simp
      · simp [hsupp a' ha', ha']
    · simp [hsupp a ha, ha]

variable {ρ : Matrix A A ℂ} (hA : ρ.IsHermitian)
  (hρ : ∀ a a', ρ a a' = ∑ z, M a z * conj (M a' z))
  (hsupp : ∀ a, a ∉ S → ∀ z, M a z = 0) (hm : 0 < m)
  (hfib : ∀ k, (S.filter fun a => f a = k).card = m)
  (hgram : ∀ a ∈ S, ∀ a' ∈ S, ∑ z, M a z * conj (M a' z) = if f a = f a' then N else 0)
  (hnorm : ∑ a, ∑ z, M a z * conj (M a z) = 1)

include hρ hsupp hm hfib hgram hnorm

/-- The entropy of a reduced density matrix with flat blocks is the logarithm of the number of
blocks. -/
theorem sum_negMulLog_eigenvalues :
    ∑ i, Real.negMulLog (hA.eigenvalues i) = Real.log (Fintype.card K) := by
  obtain ⟨U, hU, h⟩ := exists_eq_mul_diagonal_mul M S f m N ρ hρ hsupp hm hfib hgram hnorm
  rw [hA.sum_eigenvalues_eq_of_eq_mul_diagonal_mul U _ hU h Real.negMulLog_zero]
  rcases (Fintype.card K).eq_zero_or_pos with h0 | h0
  · simp [h0]
  · have : (Fintype.card K : ℝ) ≠ 0 := by positivity
    simp [Real.negMulLog, Real.log_inv, this]

/-- A reduced density matrix with flat blocks has as many nonzero eigenvalues as blocks. -/
theorem card_eigenvalues_ne_zero :
    Nat.card {i // hA.eigenvalues i ≠ 0} = Fintype.card K := by
  obtain ⟨U, hU, h⟩ := exists_eq_mul_diagonal_mul M S f m N ρ hρ hsupp hm hfib hgram hnorm
  rw [hA.card_eigenvalues_ne_zero_of_eq_mul_diagonal_mul U _ hU h]
  rcases isEmpty_or_nonempty K with hK | hK
  · simp
  · have : (Fintype.card K : ℝ)⁻¹ ≠ 0 := by positivity
    simp [this]

/-- The nonzero eigenvalues of a reduced density matrix with flat blocks are all equal to the
inverse of the number of blocks. -/
theorem eigenvalue_eq {i : A} (hi : hA.eigenvalues i ≠ 0) :
    hA.eigenvalues i = (Fintype.card K : ℝ)⁻¹ := by
  obtain ⟨U, hU, h⟩ := exists_eq_mul_diagonal_mul M S f m N ρ hρ hsupp hm hfib hgram hnorm
  obtain ⟨k, hk⟩ := hA.exists_eq_of_eq_mul_diagonal_mul U _ hU h hi
  exact hk.symm

end Quantum.FlatSpectrum

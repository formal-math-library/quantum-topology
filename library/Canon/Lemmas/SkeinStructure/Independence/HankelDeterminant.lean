/-
Hankel determinants of power sums.
-/
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Hankel determinants of weighted power sums

The sequence `k ↦ ∑ i, w i * γ i ^ k` of `N` geometric terms has the Hankel determinant
`(∏ i, w i * γ i ^ M) * det (vandermonde γ) ^ 2` of size `N` from the index `M` on, which vanishes
when there are fewer than `N` terms.

## Main results

* `SkeinStructure.hankel_det_sum_pow`: the value.
* `SkeinStructure.hankel_det_sum_pow_eq_zero`: fewer terms give zero.
-/

namespace SkeinStructure

open Matrix

variable {R : Type*} [CommRing R]

/-- The Hankel determinant of a sum of `N` geometric sequences. -/
theorem hankel_det_sum_pow {N : ℕ} (M : ℕ) (w γ : Fin N → R) :
    (Matrix.of fun r c : Fin N => ∑ i, w i * γ i ^ (M + r + c)).det =
      (∏ i, w i * γ i ^ M) * (vandermonde γ).det ^ 2 := by
  have h : (Matrix.of fun r c : Fin N => ∑ i, w i * γ i ^ (M + r + c)) =
      (vandermonde γ)ᵀ * diagonal (fun i => w i * γ i ^ M) * vandermonde γ := by
    ext r c
    simp only [Matrix.of_apply, Matrix.mul_apply (N := vandermonde γ), mul_diagonal,
      transpose_apply, vandermonde_apply, pow_add]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, det_mul, det_mul, det_transpose, det_diagonal]
  ring

/-- The Hankel determinant of size `N` of fewer than `N` geometric sequences vanishes. -/
theorem hankel_det_sum_pow_eq_zero {ι : Type*} [Fintype ι] {N : ℕ} (h : Fintype.card ι < N)
    (M : ℕ) (w γ : ι → R) :
    (Matrix.of fun r c : Fin N => ∑ i, w i * γ i ^ (M + r + c)).det = 0 := by
  classical
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h.le)
  obtain ⟨o, ho⟩ : ∃ o, o ∉ Set.range e := by
    by_contra! hh
    have hc := Fintype.card_le_of_surjective e hh
    simp at hc
    omega
  have hs : ∀ k : ℕ, ∑ i, w i * γ i ^ k =
      ∑ o, Function.extend e w 0 o * Function.extend e γ 0 o ^ k := fun k =>
    Fintype.sum_of_injective e e.injective _ _
      (fun o ho => by rw [Function.extend_apply' _ _ _ ho]; simp)
      (fun i => by rw [e.injective.extend_apply, e.injective.extend_apply])
  simp only [hs]
  rw [hankel_det_sum_pow, Finset.prod_eq_zero (Finset.mem_univ o), zero_mul]
  rw [Function.extend_apply' _ _ _ ho, Pi.zero_apply, zero_mul]

end SkeinStructure

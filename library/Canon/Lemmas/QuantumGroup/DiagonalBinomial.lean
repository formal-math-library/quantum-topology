/-
Gaussian binomials of diagonal matrices.
-/
import Canon.Lemmas.Tilting.IntegralLattice
import Canon.QuantumGroup.RestrictedWeight

/-!
# Gaussian binomials of diagonal matrices

On diagonal matrices of powers of `v` the elements `[K; c choose t]` are diagonal, with Gaussian
binomial coefficients (`QuantumGroup.kBinom_diagonal`).
-/

namespace QuantumGroup

namespace Sl3Vector

open Matrix

/-- The generic parameter `X` satisfies `X - X⁻¹ ≠ 0`. -/
theorem genericParameter_sub_inv_ne_zero :
    ((genericParameter ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
      (((genericParameter ℚ)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ≠ 0 := by
  have h := genericParameter_pow_sub_inv_ne_zero ℚ (d := 1) one_ne_zero
  rwa [pow_one] at h

section KBinom

variable {k : Type*} [Field k] {v : kˣ}

/-- On the diagonal matrices `diag (v ^ m_j)` and `diag (v ^ (-m_j))` the element
`[K; c choose t]` is the diagonal matrix of the Gaussian binomial coefficients
`[m_j + c choose t]`, when `v` is not a root of unity. -/
theorem kBinom_diagonal (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) {n : Type*} [Fintype n]
    [DecidableEq n] (m : n → ℤ) (c : ℤ) (t : ℕ) :
    kBinom v (Matrix.diagonal fun j => ((v ^ m j : kˣ) : k))
        (Matrix.diagonal fun j => ((v ^ (-m j) : kˣ) : k)) c t =
      Matrix.diagonal fun j => qBinomialInt v (m j + c) t := by
  have h1 := map_kBinom (Matrix.diagonalAlgHom k : (n → k) →ₐ[k] Matrix n n k) v
    (fun j => ((v ^ m j : kˣ) : k)) (fun j => ((v ^ (-m j) : kˣ) : k)) c t
  rw [Matrix.diagonalAlgHom_apply, Matrix.diagonalAlgHom_apply, Matrix.diagonalAlgHom_apply] at h1
  rw [← h1]
  congr 1
  funext j
  have h2 := map_kBinom (Pi.evalAlgHom k (fun _ : n => k) j) v
    (fun j => ((v ^ m j : kˣ) : k)) (fun j => ((v ^ (-m j) : kˣ) : k)) c t
  rw [Pi.evalAlgHom_apply, Pi.evalAlgHom_apply, Pi.evalAlgHom_apply] at h2
  rw [h2]
  have h3 := KBinomial.kBinom_smul_eq hv (K := ((v ^ m j : kˣ) : k))
    (K' := ((v ^ (-m j) : kˣ) : k)) (x := (1 : k)) (m j)
    (by rw [Units.val_zpow_eq_zpow_val]) (by rw [Units.val_zpow_eq_zpow_val]) c t
  rw [smul_eq_mul, mul_one, smul_eq_mul, mul_one] at h3
  rw [h3, KBinomial.prod_qInt_eq_ite hv (m j + c) t]
  rfl

end KBinom

end Sl3Vector

end QuantumGroup

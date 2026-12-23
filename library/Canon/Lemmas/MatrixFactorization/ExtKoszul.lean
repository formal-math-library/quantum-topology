import Canon.MatrixFactorization.Ext

/-!
# Null-homotopic multiplications on a factorization of rank one

On a factorization with one basis element in each parity, whose differential multiplies the even
basis element by `a` and the odd one by `b`, such as the Koszul factorization `{a, b}`, the
multiplication by `b` is a coboundary of the complex `Hom_R` of `Canon.MatrixFactorization.Ext`:
it is homotopic to zero.
-/

namespace MatrixFactorization

namespace GradedFactorization

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}

/-- Let `M` have exactly two basis elements, `g₀` of parity `0` and `g₁` of parity `1`, with
`d g₀ = a g₁` and `d g₁ = b g₀`. Then the multiplication by `b` on `M` is a coboundary of the
complex `Hom_R(M, M)`, of the map that takes `g₀` to `g₁` and `g₁` to `0`. -/
theorem smul_id_mem_range_homDifferential_of_two {M : GradedFactorization ι n w} (g₀ g₁ : M.Gen)
    (hg : ∀ g, g = g₀ ∨ g = g₁) (h01 : g₀ ≠ g₁) (p₀ : M.parity g₀ = 0) (p₁ : M.parity g₁ = 1)
    (a b : MvPolynomial ι ℚ) (d₀ : M.d (M.basis g₀) = a • M.basis g₁)
    (d₁ : M.d (M.basis g₁) = b • M.basis g₀) :
    (b • LinearMap.id : M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier)
      ∈ LinearMap.range (homDifferential M M) := by
  classical
  have p₁' : M.parity g₁ ≠ 0 := by
    rw [p₁]
    decide
  have h0 : (M.basis.constr ℕ fun g => if g = g₀ then M.basis g₁ else 0 :
      M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier) (M.basis g₀) = M.basis g₁ := by
    rw [Module.Basis.constr_basis, if_pos rfl]
  have h1 : (M.basis.constr ℕ fun g => if g = g₀ then M.basis g₁ else 0 :
      M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier) (M.basis g₁) = 0 := by
    rw [Module.Basis.constr_basis, if_neg h01.symm]
  have s0 : M.paritySign (M.basis g₀) = M.basis g₀ := by rw [paritySign_basis, if_pos p₀]
  have s1 : M.paritySign (M.basis g₁) = -M.basis g₁ := by rw [paritySign_basis, if_neg p₁']
  refine ⟨M.basis.constr ℕ fun g => if g = g₀ then M.basis g₁ else 0, M.basis.ext fun g => ?_⟩
  rw [homDifferential_apply]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
  rcases hg g with rfl | rfl
  · rw [d₀, map_smul, s1, smul_neg, map_neg, map_smul, h1, smul_zero, neg_zero, map_zero,
      sub_zero, h0, d₁]
  · rw [h1, map_zero, zero_sub, d₁, map_smul, s0, map_smul, h0, map_smul, s1, smul_neg, neg_neg]

/-- Let `M` have exactly two basis elements, `g₀` of parity `0` and `g₁` of parity `1`, with
`d g₀ = a g₁` and `d g₁ = b g₀`. Then the multiplication by `a` on `M` is a coboundary of the
complex `Hom_R(M, M)`, of the map that takes `g₁` to `g₀` and `g₀` to `0`. -/
theorem smul_id_mem_range_homDifferential_of_two' {M : GradedFactorization ι n w} (g₀ g₁ : M.Gen)
    (hg : ∀ g, g = g₀ ∨ g = g₁) (h01 : g₀ ≠ g₁) (p₀ : M.parity g₀ = 0) (p₁ : M.parity g₁ = 1)
    (a b : MvPolynomial ι ℚ) (d₀ : M.d (M.basis g₀) = a • M.basis g₁)
    (d₁ : M.d (M.basis g₁) = b • M.basis g₀) :
    (a • LinearMap.id : M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier)
      ∈ LinearMap.range (homDifferential M M) := by
  classical
  have p₁' : M.parity g₁ ≠ 0 := by
    rw [p₁]
    decide
  have h0 : (M.basis.constr ℕ fun g => if g = g₁ then M.basis g₀ else 0 :
      M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier) (M.basis g₀) = 0 := by
    rw [Module.Basis.constr_basis, if_neg h01]
  have h1 : (M.basis.constr ℕ fun g => if g = g₁ then M.basis g₀ else 0 :
      M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier) (M.basis g₁) = M.basis g₀ := by
    rw [Module.Basis.constr_basis, if_pos rfl]
  have s0 : M.paritySign (M.basis g₀) = M.basis g₀ := by rw [paritySign_basis, if_pos p₀]
  have s1 : M.paritySign (M.basis g₁) = -M.basis g₁ := by rw [paritySign_basis, if_neg p₁']
  refine ⟨M.basis.constr ℕ fun g => if g = g₁ then M.basis g₀ else 0, M.basis.ext fun g => ?_⟩
  rw [homDifferential_apply]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
  rcases hg g with rfl | rfl
  · rw [h0, map_zero, zero_sub, d₀, map_smul, s1, smul_neg, map_neg, map_smul, h1, map_neg,
      map_smul, s0, neg_neg]
  · rw [h1, d₀, d₁, map_smul, s0, map_smul, h0, smul_zero, map_zero, sub_zero]

end GradedFactorization

end MatrixFactorization

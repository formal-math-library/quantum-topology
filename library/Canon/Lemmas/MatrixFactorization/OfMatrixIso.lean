import Canon.MatrixFactorization.OfMatrix

/-!
# Isomorphisms of factorizations given by matrices

Two graded factorizations given by matrices are isomorphic when there are invertible matrices
with homogeneous entries, one for the even parts and one for the odd parts, which intertwine
the matrices of the two factorizations:
`MatrixFactorization.GradedFactorization.ofMatrixIso`.
-/

open CategoryTheory Matrix

namespace MatrixFactorization

variable {κ : Type} {n : ℕ}

/-- The isomorphism between two factorizations given by matrices that is itself given by two
invertible matrices, one for the even parts and one for the odd parts, with homogeneous entries
and intertwining the matrices of the two factorizations. -/
noncomputable def GradedFactorization.ofMatrixIso {w : MvPolynomial κ ℚ} {G₀ G₁ H₀ H₁ : Type}
    [Fintype G₀] [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁] [Fintype H₀] [DecidableEq H₀]
    [Fintype H₁] [DecidableEq H₁]
    {deg₀ : G₀ → ℤ} {deg₁ : G₁ → ℤ} {D₀ : Matrix G₁ G₀ (MvPolynomial κ ℚ)}
    {D₁ : Matrix G₀ G₁ (MvPolynomial κ ℚ)}
    {h₀ : ∀ i j, HasDegree (D₀ i j) (deg₀ j + (n + 1) - deg₁ i)}
    {h₁ : ∀ i j, HasDegree (D₁ i j) (deg₁ j + (n + 1) - deg₀ i)}
    {h₁₀ : D₁ * D₀ = w • (1 : Matrix G₀ G₀ (MvPolynomial κ ℚ))}
    {h₀₁ : D₀ * D₁ = w • (1 : Matrix G₁ G₁ (MvPolynomial κ ℚ))}
    {deg₀' : H₀ → ℤ} {deg₁' : H₁ → ℤ} {D₀' : Matrix H₁ H₀ (MvPolynomial κ ℚ)}
    {D₁' : Matrix H₀ H₁ (MvPolynomial κ ℚ)}
    {h₀' : ∀ i j, HasDegree (D₀' i j) (deg₀' j + (n + 1) - deg₁' i)}
    {h₁' : ∀ i j, HasDegree (D₁' i j) (deg₁' j + (n + 1) - deg₀' i)}
    {h₁₀' : D₁' * D₀' = w • (1 : Matrix H₀ H₀ (MvPolynomial κ ℚ))}
    {h₀₁' : D₀' * D₁' = w • (1 : Matrix H₁ H₁ (MvPolynomial κ ℚ))}
    (F₀ : Matrix H₀ G₀ (MvPolynomial κ ℚ)) (F₀' : Matrix G₀ H₀ (MvPolynomial κ ℚ))
    (F₁ : Matrix H₁ G₁ (MvPolynomial κ ℚ)) (F₁' : Matrix G₁ H₁ (MvPolynomial κ ℚ))
    (hF₀ : ∀ i j, HasDegree (F₀ i j) (deg₀ j - deg₀' i))
    (hF₀' : ∀ i j, HasDegree (F₀' i j) (deg₀' j - deg₀ i))
    (hF₁ : ∀ i j, HasDegree (F₁ i j) (deg₁ j - deg₁' i))
    (hF₁' : ∀ i j, HasDegree (F₁' i j) (deg₁' j - deg₁ i))
    (e₀ : F₀' * F₀ = 1) (e₀' : F₀ * F₀' = 1) (e₁ : F₁' * F₁ = 1) (e₁' : F₁ * F₁' = 1)
    (c₀ : F₁ * D₀ = D₀' * F₀) (c₁ : F₀ * D₁ = D₁' * F₁) :
    ofMatrix (n := n) (w := w) deg₀ deg₁ D₀ D₁ h₀ h₁ h₁₀ h₀₁
      ≅ ofMatrix (n := n) (w := w) deg₀' deg₁' D₀' D₁' h₀' h₁' h₁₀' h₀₁' where
  hom := homOfMatrix F₀ F₁ hF₀ hF₁ c₀ c₁
  inv := homOfMatrix F₀' F₁' hF₀' hF₁'
    (by
      calc F₁' * D₀' = F₁' * (D₀' * F₀) * F₀' := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, e₀', Matrix.mul_one]
        _ = D₀ * F₀' := by
            rw [← c₀, ← Matrix.mul_assoc, e₁, Matrix.one_mul])
    (by
      calc F₀' * D₁' = F₀' * (D₁' * F₁) * F₁' := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, e₁', Matrix.mul_one]
        _ = D₁ * F₁' := by
            rw [← c₁, ← Matrix.mul_assoc, e₀, Matrix.one_mul])
  hom_inv_id := Subtype.ext (by
    show Matrix.toLin' (Matrix.fromBlocks F₀' 0 0 F₁')
        ∘ₗ Matrix.toLin' (Matrix.fromBlocks F₀ 0 0 F₁) = LinearMap.id
    rw [← Matrix.toLin'_mul, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, e₀, e₁,
      Matrix.fromBlocks_one, Matrix.toLin'_one])
  inv_hom_id := Subtype.ext (by
    show Matrix.toLin' (Matrix.fromBlocks F₀ 0 0 F₁)
        ∘ₗ Matrix.toLin' (Matrix.fromBlocks F₀' 0 0 F₁') = LinearMap.id
    rw [← Matrix.toLin'_mul, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, e₀', e₁',
      Matrix.fromBlocks_one, Matrix.toLin'_one])

end MatrixFactorization

import Canon.MatrixFactorization.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.Matrix.Block

/-!
# Graded factorizations and their homomorphisms from matrices

A graded factorization of finite rank is given by two matrices of homogeneous polynomials, one
from the even part to the odd part and one back, whose two products are the potential times the
identity; a homomorphism between two such factorizations is given by two matrices, one for the
even parts and one for the odd parts, that intertwine the matrices of the factorizations.
-/

open CategoryTheory

namespace MatrixFactorization

variable {ι : Type}

/-- For free modules of functions on finite sets, with their standard bases, the linear map of a
matrix is graded exactly when its entries vanish outside the blocks allowed by the parities and
are homogeneous of the degrees prescribed by the degrees of the basis elements. -/
theorem isGradedMap_matrix_iff {G H : Type} [Fintype G] [DecidableEq G] [Fintype H]
    [DecidableEq H] (pG : G → ZMod 2) (dG : G → ℤ) (pH : H → ZMod 2) (dH : H → ℤ)
    (F : Matrix H G (MvPolynomial ι ℚ)) (ε : ZMod 2) (k : ℤ) :
    IsGradedMap (Pi.basisFun (MvPolynomial ι ℚ) G) pG dG (Pi.basisFun (MvPolynomial ι ℚ) H) pH dH
        (Matrix.toLin' F) ε k
      ↔ ∀ g h, (pH h ≠ pG g + ε → F h g = 0) ∧ HasDegree (F h g) (dG g + k - dH h) := by
  have key : ∀ g h, (Pi.basisFun (MvPolynomial ι ℚ) H).repr
      (Matrix.toLin' F ((Pi.basisFun (MvPolynomial ι ℚ) G) g)) h = F h g := by
    intro g h
    simp [Matrix.toLin'_apply]
  unfold IsGradedMap
  simp only [key]

/-- The linear map of a block diagonal matrix, between free modules of functions on disjoint
unions of two finite sets whose first summands have parity `0` and second summands parity `1`,
preserves parity and has degree `0` as soon as the entries of both blocks are homogeneous of the
degrees prescribed by the degrees of the basis elements. -/
theorem isGradedMap_toLin'_fromBlocks {G₀ G₁ H₀ H₁ : Type} [Fintype G₀] [DecidableEq G₀]
    [Fintype G₁] [DecidableEq G₁] [Fintype H₀] [DecidableEq H₀] [Fintype H₁] [DecidableEq H₁]
    (dG : G₀ ⊕ G₁ → ℤ) (dH : H₀ ⊕ H₁ → ℤ) (F₀ : Matrix H₀ G₀ (MvPolynomial ι ℚ))
    (F₁ : Matrix H₁ G₁ (MvPolynomial ι ℚ))
    (hF₀ : ∀ i j, HasDegree (F₀ i j) (dG (Sum.inl j) - dH (Sum.inl i)))
    (hF₁ : ∀ i j, HasDegree (F₁ i j) (dG (Sum.inr j) - dH (Sum.inr i))) :
    IsGradedMap (Pi.basisFun (MvPolynomial ι ℚ) (G₀ ⊕ G₁)) (Sum.elim (fun _ => 0) (fun _ => 1)) dG
      (Pi.basisFun (MvPolynomial ι ℚ) (H₀ ⊕ H₁)) (Sum.elim (fun _ => 0) (fun _ => 1)) dH
      (Matrix.toLin' (Matrix.fromBlocks F₀ 0 0 F₁)) 0 0 := by
  rw [isGradedMap_matrix_iff]
  rintro (g | g) (h | h)
  · exact ⟨fun hne => absurd (add_zero 0).symm hne, by simpa using hF₀ h g⟩
  · exact ⟨fun _ => rfl, HasDegree.zero _⟩
  · exact ⟨fun _ => rfl, HasDegree.zero _⟩
  · exact ⟨fun hne => absurd (add_zero 1).symm hne, by simpa using hF₁ h g⟩

/-- The linear map of a block diagonal matrix intertwines the linear maps of two block
antidiagonal matrices as soon as its blocks intertwine their blocks. -/
theorem toLin'_fromBlocks_comp {G₀ G₁ H₀ H₁ : Type} [Fintype G₀] [DecidableEq G₀]
    [Fintype G₁] [DecidableEq G₁] [Fintype H₀] [DecidableEq H₀] [Fintype H₁] [DecidableEq H₁]
    {D₀ : Matrix G₁ G₀ (MvPolynomial ι ℚ)} {D₁ : Matrix G₀ G₁ (MvPolynomial ι ℚ)}
    {D₀' : Matrix H₁ H₀ (MvPolynomial ι ℚ)} {D₁' : Matrix H₀ H₁ (MvPolynomial ι ℚ)}
    {F₀ : Matrix H₀ G₀ (MvPolynomial ι ℚ)} {F₁ : Matrix H₁ G₁ (MvPolynomial ι ℚ)}
    (c₀ : F₁ * D₀ = D₀' * F₀) (c₁ : F₀ * D₁ = D₁' * F₁) :
    Matrix.toLin' (Matrix.fromBlocks F₀ 0 0 F₁) ∘ₗ Matrix.toLin' (Matrix.fromBlocks 0 D₁ D₀ 0)
      = Matrix.toLin' (Matrix.fromBlocks 0 D₁' D₀' 0)
        ∘ₗ Matrix.toLin' (Matrix.fromBlocks F₀ 0 0 F₁) := by
  rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, c₀, c₁]

namespace GradedFactorization

variable {n : ℕ} {w : MvPolynomial ι ℚ}

/-- The graded factorization of `w` of finite rank given by two matrices: `D₀` from the even part,
with basis indexed by `G₀`, to the odd part, with basis indexed by `G₁`, and `D₁` back. The basis
elements have the degrees `deg₀` and `deg₁`, the entries are homogeneous so that both matrices
have degree `n + 1`, and both products are `w` times the identity. The module is that of
functions on the disjoint union of `G₀` and `G₁`, with its standard basis. -/
noncomputable def ofMatrix {G₀ G₁ : Type} [Fintype G₀] [DecidableEq G₀] [Fintype G₁]
    [DecidableEq G₁] (deg₀ : G₀ → ℤ) (deg₁ : G₁ → ℤ) (D₀ : Matrix G₁ G₀ (MvPolynomial ι ℚ))
    (D₁ : Matrix G₀ G₁ (MvPolynomial ι ℚ))
    (h₀ : ∀ i j, HasDegree (D₀ i j) (deg₀ j + (n + 1) - deg₁ i))
    (h₁ : ∀ i j, HasDegree (D₁ i j) (deg₁ j + (n + 1) - deg₀ i))
    (h₁₀ : D₁ * D₀ = w • (1 : Matrix G₀ G₀ (MvPolynomial ι ℚ)))
    (h₀₁ : D₀ * D₁ = w • (1 : Matrix G₁ G₁ (MvPolynomial ι ℚ))) : GradedFactorization ι n w where
  carrier := G₀ ⊕ G₁ → MvPolynomial ι ℚ
  Gen := G₀ ⊕ G₁
  basis := Pi.basisFun (MvPolynomial ι ℚ) (G₀ ⊕ G₁)
  parity := Sum.elim (fun _ => 0) (fun _ => 1)
  deg := Sum.elim deg₀ deg₁
  d := Matrix.toLin' (Matrix.fromBlocks 0 D₁ D₀ 0)
  d_graded := by
    rw [isGradedMap_matrix_iff]
    rintro (g | g) (h | h)
    · exact ⟨fun _ => rfl, HasDegree.zero _⟩
    · exact ⟨fun hne => absurd (zero_add 1).symm hne, h₀ h g⟩
    · exact ⟨fun hne => absurd (show (0 : ZMod 2) = 1 + 1 by decide) hne, h₁ h g⟩
    · exact ⟨fun _ => rfl, HasDegree.zero _⟩
  d_sq m := by
    have e : Matrix.fromBlocks (w • (1 : Matrix G₀ G₀ (MvPolynomial ι ℚ))) 0 0
        (w • (1 : Matrix G₁ G₁ (MvPolynomial ι ℚ)))
          = w • (1 : Matrix (G₀ ⊕ G₁) (G₀ ⊕ G₁) (MvPolynomial ι ℚ)) := by
      rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero, smul_zero]
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, h₁₀, h₀₁]
    rw [e, Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- The homomorphism between two factorizations given by matrices that is itself given by two
matrices: `F₀` between the even parts and `F₁` between the odd parts, with homogeneous entries so
that both have degree `0`, intertwining the matrices of the two factorizations. -/
noncomputable def homOfMatrix {G₀ G₁ H₀ H₁ : Type} [Fintype G₀] [DecidableEq G₀] [Fintype G₁]
    [DecidableEq G₁] [Fintype H₀] [DecidableEq H₀] [Fintype H₁] [DecidableEq H₁]
    {deg₀ : G₀ → ℤ} {deg₁ : G₁ → ℤ} {D₀ : Matrix G₁ G₀ (MvPolynomial ι ℚ)}
    {D₁ : Matrix G₀ G₁ (MvPolynomial ι ℚ)}
    {h₀ : ∀ i j, HasDegree (D₀ i j) (deg₀ j + (n + 1) - deg₁ i)}
    {h₁ : ∀ i j, HasDegree (D₁ i j) (deg₁ j + (n + 1) - deg₀ i)}
    {h₁₀ : D₁ * D₀ = w • (1 : Matrix G₀ G₀ (MvPolynomial ι ℚ))}
    {h₀₁ : D₀ * D₁ = w • (1 : Matrix G₁ G₁ (MvPolynomial ι ℚ))}
    {deg₀' : H₀ → ℤ} {deg₁' : H₁ → ℤ} {D₀' : Matrix H₁ H₀ (MvPolynomial ι ℚ)}
    {D₁' : Matrix H₀ H₁ (MvPolynomial ι ℚ)}
    {h₀' : ∀ i j, HasDegree (D₀' i j) (deg₀' j + (n + 1) - deg₁' i)}
    {h₁' : ∀ i j, HasDegree (D₁' i j) (deg₁' j + (n + 1) - deg₀' i)}
    {h₁₀' : D₁' * D₀' = w • (1 : Matrix H₀ H₀ (MvPolynomial ι ℚ))}
    {h₀₁' : D₀' * D₁' = w • (1 : Matrix H₁ H₁ (MvPolynomial ι ℚ))}
    (F₀ : Matrix H₀ G₀ (MvPolynomial ι ℚ)) (F₁ : Matrix H₁ G₁ (MvPolynomial ι ℚ))
    (hF₀ : ∀ i j, HasDegree (F₀ i j) (deg₀ j - deg₀' i))
    (hF₁ : ∀ i j, HasDegree (F₁ i j) (deg₁ j - deg₁' i))
    (c₀ : F₁ * D₀ = D₀' * F₀) (c₁ : F₀ * D₁ = D₁' * F₁) :
    ofMatrix (n := n) (w := w) deg₀ deg₁ D₀ D₁ h₀ h₁ h₁₀ h₀₁
      ⟶ ofMatrix (n := n) (w := w) deg₀' deg₁' D₀' D₁' h₀' h₁' h₁₀' h₀₁' :=
  ⟨Matrix.toLin' (Matrix.fromBlocks F₀ 0 0 F₁),
    isGradedMap_toLin'_fromBlocks (Sum.elim deg₀ deg₁) (Sum.elim deg₀' deg₁') F₀ F₁ hF₀ hF₁,
    toLin'_fromBlocks_comp c₀ c₁⟩

end GradedFactorization

end MatrixFactorization

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Set.Card
import Mathlib.Data.Real.Basic

/-!
# Product expansion of a pair of local codes

Codes of length `ι` over a field are given by check matrices. The interface between the existence
of product-expanding pairs and the analysis of quantum Tanner codes consists of two predicates.

## Main definitions

* `Quantum.NLTS.IsDualPair`: two check matrices whose codes are orthogonal complements.
* `Quantum.NLTS.IsProductExpanding`: product expansion of the codes of two check matrices.
-/

open Matrix

namespace Quantum.NLTS

variable {F : Type*} [Field F] {ρ ρ' ι : Type*} [Fintype ρ] [Fintype ρ'] [Fintype ι]

/-- The codes with check matrices `H` and `H'` are orthogonal complements of each other: the rows
are orthogonal, and the kernel of each matrix is spanned by the rows of the other. -/
structure IsDualPair (H : Matrix ρ ι F) (H' : Matrix ρ' ι F) : Prop where
  /-- The rows of the two matrices are orthogonal. -/
  mul_transpose : H * H'ᵀ = 0
  /-- The kernel of the first matrix is spanned by the rows of the second. -/
  exists_of_mulVec_eq_zero : ∀ v, H *ᵥ v = 0 → ∃ y, H'ᵀ *ᵥ y = v
  /-- The kernel of the second matrix is spanned by the rows of the first. -/
  exists_of_mulVec_eq_zero' : ∀ v, H' *ᵥ v = 0 → ∃ y, Hᵀ *ᵥ y = v

omit [Fintype ρ] [Fintype ρ'] in
/-- The rows of the second matrix of a pair with orthogonal rows are orthogonal to the first. -/
theorem mul_transpose_comm {H : Matrix ρ ι F} {H' : Matrix ρ' ι F} (h : H * H'ᵀ = 0) :
    H' * Hᵀ = 0 := by
  simpa using congrArg transpose h

/-- The codes `ker H` and `ker G` are `κ`-product-expanding: a matrix annihilated by `H ⊗ G` is a
sum of a matrix with columns in `ker H` and one with rows in `ker G` such that `κ |ι|` times the
number of nonzero columns of the first plus nonzero rows of the second is at most the number of
nonzero entries of the matrix. -/
def IsProductExpanding (κ : ℝ) (H : Matrix ρ ι F) (G : Matrix ρ' ι F) : Prop :=
  ∀ c : Matrix ι ι F, H * c * Gᵀ = 0 → ∃ X Y : Matrix ι ι F,
    c = X + Y ∧ H * X = 0 ∧ Y * Gᵀ = 0 ∧
      κ * Fintype.card ι * (({j | ∃ i, X i j ≠ 0} : Set ι).ncard +
          ({i | ∃ j, Y i j ≠ 0} : Set ι).ncard : ℕ) ≤
        (({s | c s.1 s.2 ≠ 0} : Set (ι × ι)).ncard : ℕ)

end Quantum.NLTS

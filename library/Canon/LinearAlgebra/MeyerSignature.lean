import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Data.Real.Basic

/-!
# Meyer's signature of two symplectic matrices

For two real symplectic matrices `A`, `B` Meyer's form lives on the pairs of vectors `(x, y)`
with `(A⁻¹ - 1) x + (B - 1) y = 0`.  Its signature is the value at `(A, B)` of the signature
cocycle of the symplectic group.

## Main definitions

* `Matrix.meyerSignature A B`: the signature of Meyer's form.
-/

noncomputable section

namespace Matrix

variable {l : Type*} [Fintype l] [DecidableEq l]

/-- The standard symplectic form on `ℝ^l × ℝ^l`: `(u, v) ↦ ∑ i, (u' i * v'' i - u'' i * v' i)`,
where `u'` and `u''` are the two halves of `u`.  It is `1` on the `i`-th vectors of the first and
of the second half, in this order. -/
def meyerSymplecticForm (l : Type*) [Fintype l] [DecidableEq l] :
    LinearMap.BilinForm ℝ (l ⊕ l → ℝ) :=
  Matrix.toBilin' (-Matrix.J l ℝ)

/-- The space `V_{A,B}` of the pairs `(x, y)` with `(A⁻¹ - 1) x + (B - 1) y = 0`. -/
def meyerDomain (A B : GL (l ⊕ l) ℝ) : Submodule ℝ ((l ⊕ l → ℝ) × (l ⊕ l → ℝ)) :=
  LinearMap.ker
    ((((A⁻¹ : GL (l ⊕ l) ℝ) : Matrix (l ⊕ l) (l ⊕ l) ℝ) - 1).mulVecLin ∘ₗ LinearMap.fst ℝ _ _ +
      ((B : Matrix (l ⊕ l) (l ⊕ l) ℝ) - 1).mulVecLin ∘ₗ LinearMap.snd ℝ _ _)

/-- The form `((x₁, y₁), (x₂, y₂)) ↦ J(x₁ + y₁, (1 - B) y₂)` on `V_{A,B}`. -/
def meyerPairing (A B : GL (l ⊕ l) ℝ) : LinearMap.BilinForm ℝ (meyerDomain A B) :=
  (meyerSymplecticForm l).compl₁₂
    ((LinearMap.fst ℝ _ _ + LinearMap.snd ℝ _ _) ∘ₗ (meyerDomain A B).subtype)
    ((1 - (B : Matrix (l ⊕ l) (l ⊕ l) ℝ)).mulVecLin ∘ₗ
      LinearMap.snd ℝ _ _ ∘ₗ (meyerDomain A B).subtype)

/-- A symplectic matrix as an invertible matrix. -/
def symplecticToGL (l : Type*) [Fintype l] [DecidableEq l] :
    symplecticGroup l ℝ →* GL (l ⊕ l) ℝ :=
  (symplecticGroup l ℝ).subtype.toHomUnits

/-- **Meyer's signature** `τ(A, B)` of two real symplectic matrices `A`, `B` of size `2g`.  On the
space `V_{A,B} = {(x, y) | (A⁻¹ - 1) x + (B - 1) y = 0}` the bilinear form
`⟨(x₁, y₁), (x₂, y₂)⟩ = J(x₁ + y₁, (1 - B) y₂)` is symmetric, and `τ(A, B)` is its signature: the
positive index of inertia minus the negative one, that is, the largest dimension of a subspace
on which the form is positive definite minus the largest of one on which it is negative definite.

Original citation: Meyer, Die Signatur von Flächenbündeln.
See more: Kuno, Meyer functions and the signatures of fibered 4-manifolds, arXiv:1204.1701, Section 2.2
(after Meyer, 1973); Kuno, Sato, The Meyer function on the handlebody group, arXiv:1904.00203,
Section 2.2
Convention: `J(a_i, b_i) = 1`, minus Mathlib's `Matrix.J`; this is Meyer's own function of two symplectic matrices, in which no lagrangian enters; the signature is Mathlib's `sigPos - sigNeg` of the quadratic form `p ↦ ⟨p, p⟩` of the symmetric form. -/
def meyerSignature (A B : symplecticGroup l ℝ) : ℤ :=
  (sigPos (meyerPairing (symplecticToGL l A) (symplecticToGL l B)).toQuadraticMap : ℤ) -
    (sigNeg (meyerPairing (symplecticToGL l A) (symplecticToGL l B)).toQuadraticMap : ℤ)

end Matrix

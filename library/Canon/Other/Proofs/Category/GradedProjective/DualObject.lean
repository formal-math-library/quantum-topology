import Canon.Other.Proofs.Category.GradedProjective.Shift
import Mathlib.Algebra.Opposites
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The dual of a graded projective module along an antiautomorphism

An antiautomorphism `θ` of a graded algebra that preserves degrees turns the dual `HOM(P, A)` of a
projective left module, a right module, into a left module again.

## Main definitions

* `Canon.GradedProjective.dualObj θ hθ X`: the dual of `X`.
-/

noncomputable section

namespace Canon.GradedProjective

open MulOpposite

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [SetLike.GradedMonoid 𝒜] (θ : A →ₐ[k] Aᵐᵒᵖ)
  (hθ : ∀ ⦃n : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 n → (θ a).unop ∈ 𝒜 n)

/-- The transpose of a matrix with the antiautomorphism applied to its entries. -/
def dualMatrix {l m : Type*} (M : Matrix l m A) : Matrix m l A :=
  Matrix.of fun j i => (θ (M i j)).unop

@[simp] lemma dualMatrix_apply {l m : Type*} (M : Matrix l m A) (i : l) (j : m) :
    dualMatrix θ M j i = (θ (M i j)).unop := rfl

lemma dualMatrix_mul {l m n : Type*} [Fintype m] (M : Matrix l m A) (N : Matrix m n A) :
    dualMatrix θ (M * N) = dualMatrix θ N * dualMatrix θ M := by
  ext j i
  simp [Matrix.mul_apply]

/-- The dual `HOM(P, A)` of a projective module, a right module, made a left module through an
antiendomorphism `θ` that keeps degrees. On presentations the shifts change sign and the
idempotent `E` becomes the transpose of `θ(E)`. When `θ` is an involution its rows of degree `-a`
are the images under `θ` of the maps `P → A{a}`, so it is `HOM(P, A)` with the action twisted by
`θ`.


-/
@[simps index deg idem]
def dualObj (X : GradedProjective 𝒜) : GradedProjective 𝒜 where
  index := X.index
  deg i := -X.deg i
  idem := dualMatrix θ X.idem
  idem_mem i j := by rw [neg_sub_neg]; exact hθ (X.idem_mem j i)
  idem_mul_idem := by rw [← dualMatrix_mul, X.idem_mul_idem]

end Canon.GradedProjective

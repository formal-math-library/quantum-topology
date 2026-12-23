/-
The adjunction bijections of a tensor product and the twisted cyclicity of the left trace.
-/
import Canon.Lemmas.SquaredNorm.Involution
import Canon.Lemmas.Semisimple.Fusion

/-!
# The adjunction bijections and the traces

Let `A'`, `B'`, `S'` be two-sided duals of `A`, `B`, `S`. The exact pairings `(A', A)` and
`(A, A')` give bijections `(A ⊗ B ⟶ S) ≃ (B ⟶ A' ⊗ S)` and `(S ⟶ A ⊗ B) ≃ (A' ⊗ S ⟶ B)`.
`SquaredNorm.leftTrace_tensorLeftHomEquiv` compares the pairing
`(f, g) ↦ tr (twist f ≫ g)` of `S ⟶ A ⊗ B` with `A ⊗ B ⟶ S` and the pairing
`(g', f') ↦ tr (g' ≫ f')` of their images. For members of a frame with normalised duals this is
an identity of scalars, `SquaredNorm.coeff_tensorLeftHomEquiv_mul`.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace SquaredNorm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section

variable (A A' B B' S S' : C) [ExactPairing A A'] [ExactPairing A' A] [ExactPairing B B']
  [ExactPairing B' B] [ExactPairing S S'] [ExactPairing S' S]

/-- For `f : S ⟶ A ⊗ B` and `g : A ⊗ B ⟶ S`, the left trace on `B` of the composite of the
adjoint `B ⟶ A' ⊗ S` of `g` with the adjoint `A' ⊗ S ⟶ B` of `f` is the left trace on `S`
of the double mate of `f` followed by `g`. -/
theorem leftTrace_tensorLeftHomEquiv (f : S ⟶ A ⊗ B) (g : A ⊗ B ⟶ S) :
    Pivotal.leftTrace B B' (tensorLeftHomEquiv B A' A S g ≫ (tensorLeftHomEquiv S A A' B).symm f) =
      Pivotal.leftTrace S S' (twist S S' (A ⊗ B) (B' ⊗ A') f ≫ g) := by
  rw [← leftTrace_comp S S' (A ⊗ B) (B' ⊗ A') f g, Pivotal.leftTrace_tensor A A' (g ≫ f)]
  congr 1
  simp [tensorLeftHomEquiv, Pivotal.leftPartialTrace]

end

end SquaredNorm

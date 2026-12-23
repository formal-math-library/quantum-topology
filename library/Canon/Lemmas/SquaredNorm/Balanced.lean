/-
Normalised two-sided duals of split objects: the two traces agree on tensor products.
-/
import Canon.Lemmas.SquaredNorm.Twist
import Canon.Lemmas.SquaredNorm.Scalar

/-!
# Normalised two-sided duals

A two-sided dual `A'` of `A` is normalised when the two traces of `𝟙 A` agree, that is when
`η_ A A' ≫ ε_ A' A = η_ A' A ≫ ε_ A A'`. For a split object this forces the two traces to
agree on all endomorphisms of `A`.

The main lemma `SquaredNorm.rightTrace_tensor_eq_leftTrace` says that for split objects `A`,
`B` with normalised two-sided duals the two traces agree on every endomorphism of `A ⊗ B`,
taken with the tensor pairings. No monoidal compatibility of the duals is assumed, so this is
the planar half of the statement that the fourth dual of a fusion category is trivial.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace SquaredNorm

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- A two-sided dual `A'` of `A` is normalised when the left and the right trace of `𝟙 A`
agree. -/
def IsNormalized (A A' : C) [ExactPairing A A'] [ExactPairing A' A] : Prop :=
  Pivotal.rightTrace A A' (𝟙 A) = Pivotal.leftTrace A A' (𝟙 A)

variable (A A' B B' : C) [ExactPairing A A'] [ExactPairing A' A] [ExactPairing B B']
  [ExactPairing B' B]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- If `A'` is a normalised two-sided dual of `A`, then `A` is one of `A'`. -/
theorem IsNormalized.symm (h : IsNormalized A A') : IsNormalized A' A := by
  unfold IsNormalized Pivotal.rightTrace Pivotal.leftTrace at h ⊢
  simpa using h.symm

variable {A A' B B'}

/-- On a split object with a normalised two-sided dual the two traces agree. -/
theorem rightTrace_eq_leftTrace (hA : IsSplit k A) (hn : IsNormalized A A') (f : A ⟶ A) :
    Pivotal.rightTrace A A' f = Pivotal.leftTrace A A' f := by
  rw [hA.eq_smul f, Pivotal.rightTrace_smul, Pivotal.leftTrace_smul, hn]

/-- For split objects `A`, `B` with normalised two-sided duals, the left and the right trace
of an endomorphism of `A ⊗ B`, for the tensor pairings, agree. -/
theorem rightTrace_tensor_eq_leftTrace (hA : IsSplit k A) (hB : IsSplit k B)
    (hnA : IsNormalized A A') (hnB : IsNormalized B B') (f : A ⊗ B ⟶ A ⊗ B) :
    Pivotal.rightTrace (A ⊗ B) (B' ⊗ A') f = Pivotal.leftTrace (A ⊗ B) (B' ⊗ A') f := by
  rw [Pivotal.rightTrace_tensor B B' f, rightTrace_eq_leftTrace hA hnA,
    ← Pivotal.rightTrace_leftPartialTrace A A' B B' f, rightTrace_eq_leftTrace hB hnB,
    ← Pivotal.leftTrace_tensor A A' f]

end SquaredNorm

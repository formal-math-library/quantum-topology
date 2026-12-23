import Canon.Other.Proofs.Category.FiniteLengthComplex
import Canon.Other.Proofs.Category.MultiadditiveTensor

/-!
# Tensor products of complexes of finite length

A multiadditive functor of several variables takes a family of complexes of finite length of
formal direct sums to one.
-/

namespace CategoryTheory

universe v u v' u'

namespace FiniteLengthComplex

variable {d : ℕ} {C : Fin d → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
  {E : Type u'} [Category.{v'} E] [Preadditive E]

/-- The tensor product of complexes of finite length along a multiadditive functor, as a complex
of finite length.

-/
noncomputable def tensor (F : (∀ i, C i) ⥤ E) [F.IsMultiadditive]
    (K : ∀ i, FiniteLengthComplex (C i)) : FiniteLengthComplex E :=
  haveI := fun i => (K i).property
  ⟨F.tensorComplex fun i => (K i).obj, inferInstance⟩

end FiniteLengthComplex

end CategoryTheory

import Canon.Other.Proofs.Category.Semisimple
import Canon.Other.Proofs.Lemmas.Category.GradedVect
import Canon.Other.Proofs.Lemmas.Category.Rigidity.Equivalence
import Canon.Other.Proofs.Lemmas.Category.Splitting.Inverse
import Mathlib.CategoryTheory.Abelian.Transfer

/-!
# Abelian categories from splitting families

A linear category with finite biproducts that is split by a finite family is equivalent to based
graded vector spaces, so it is abelian.

## Main results

* `Canon.IsSplittingFamily.abelian_exists`: the kernels, cokernels and normality.
-/

open CategoryTheory CategoryTheory.Limits

namespace Canon

universe v u

variable {k : Type} [Field k] {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q]

/-- A category split by a finite family and with finite biproducts has kernels and cokernels, and
all its monomorphisms and epimorphisms are normal. -/
theorem IsSplittingFamily.abelian_exists [HasFiniteBiproducts Q] {ι : Type} [Fintype ι]
    {s : ι → Q} (h : IsSplittingFamily k s) :
    HasKernels Q ∧ HasCokernels Q ∧ IsNormalMonoCategory Q ∧ IsNormalEpiCategory Q := by
  classical
  obtain ⟨G, hGa, -, hGe, -⟩ := h.exists_equivalence (Q := GradedVect k ι)
    GradedVect.isSplittingFamily_single
  let A : Abelian Q := abelianOfEquivalence G
  exact ⟨A.has_kernels, A.has_cokernels, A.toIsNormalMonoCategory, A.toIsNormalEpiCategory⟩

end Canon

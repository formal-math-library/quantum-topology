import Canon.Lemmas.FoundationalLemmas.Hochschild.FreeFlat
import Canon.Lemmas.FoundationalLemmas.Hochschild.KoszulValues

/-!
# Graded rings as algebras over the integers

A graded ring is a graded bimodule over itself, and a free module over the integers is flat by
equations.
-/

namespace ComplementaryLemmas.GradedHochschildCohomology

open Algebra.GradedHochschildHomology

/-- A graded ring is a graded bimodule over itself: the right multiplication by an element of degree
`i` raises the degree by `i`. -/
theorem gradedSMul_op_self {A σA : Type*} [Ring A] [SetLike σA A] [AddSubgroupClass σA A]
    (𝒜 : ℤ → σA) [SetLike.GradedMul 𝒜] : SetLike.GradedSMul (opGrading 𝒜) 𝒜 where
  smul_mem := by
    intro i j a m ha hm
    rw [vadd_eq_add, add_comm]
    exact SetLike.GradedMul.mul_mem (A := 𝒜) hm ha

/-- A free module over the integers is flat by equations. -/
theorem isFlatByEquations_int (A : Type*) [AddCommGroup A] [Module.Free ℤ A] :
    IsFlatByEquations ℤ A :=
  FoundationalLemmas.HochschildKoszul.isFlatByEquations_of_basis (Module.Free.chooseBasis ℤ A)

end ComplementaryLemmas.GradedHochschildCohomology

import Canon.Other.Proofs.FiniteType.GradedCompletion
import Canon.Other.Proofs.FiniteType.Jacobi.Product
import Canon.Other.Proofs.FiniteType.Wheeling.ModifiedBernoulli
import Canon.Other.Proofs.FiniteType.Wheeling.Wheel

/-!
# The wheels element

The exponential of the series of wheels weighted by the modified Bernoulli numbers, in the degree
completion of the algebra of open diagrams with the disjoint union.

## Main definitions

* `Canon.FiniteType.OpenJacobiSeries`: the completion of `B` by degree.
* `Canon.FiniteType.wheelsElement`: the element `Ω`.
-/

noncomputable section

namespace Canon.FiniteType

open JacobiDiagram

variable (R : Type*) [CommRing R]

/-- The degree completion of the algebra of open diagrams with legs coloured by `C`, the product
being the disjoint union.


-/
abbrev OpenJacobiSeries (C : Type*) : Type _ :=
  gradedCompletion (JacobiModule.degreePart R
    fun D : JacobiDiagram (Skeleton.strands 0) C ↦ D.HasNoClosedComponent)

variable [Algebra ℚ R]

/-- The series `∑ b_n w_n` of wheels weighted by the modified Bernoulli numbers. -/
def wheelsLogSeries : OpenJacobiSeries R Unit :=
  GradedCompletion.mk
    (fun n ↦ algebraMap ℚ R (modifiedBernoulli n) •
      (JacobiModule.mk (wheel n) (hasNoClosedComponent_wheel n) : OpenJacobiSpace R Unit))
    fun n ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨wheel n, hasNoClosedComponent_wheel n, degree_wheel n, rfl⟩)

theorem component_zero_wheelsLogSeries :
    GradedCompletion.component 0 (wheelsLogSeries R) = 0 := by
  rw [wheelsLogSeries, GradedCompletion.component_mk]
  simp [modifiedBernoulli]

/-- The wheels element `Ω`: the exponential, for the disjoint union, of the series `∑ b_n w_n`,
where `b_n` are the modified Bernoulli numbers and `w_n` is the wheel with `n` spokes.


-/
def wheelsElement : OpenJacobiSeries R Unit :=
  GradedCompletion.exp (wheelsLogSeries R) (component_zero_wheelsLogSeries R)

end Canon.FiniteType

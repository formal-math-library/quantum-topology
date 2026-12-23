import Canon.NumberTheory.LocalField.Unramified
import Canon.RepresentationTheory.Homological.GroupCohomology.CupProduct
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Valuation.RamificationGroup

namespace IntermediateField

variable (R K Ks : Type*) [CommRing R] [Field K] [Field Ks] [Algebra R K] [Algebra K Ks]
  [Algebra R Ks] [IsScalarTower R K Ks]

/-- Not the library's main version. `R^un`: the integral closure of `R` in the maximal
unramified extension `K^un` of `K = Frac R` inside `Ks` (`K^un` is
`IntermediateField.maxUnramified R K Ks`). -/
def maxUnramifiedIntegersOld : Subalgebra R (maxUnramified R K Ks) :=
  integralClosure R (maxUnramified R K Ks)

end IntermediateField

/-- As it stood:
`R^un ∩ K = R` for `R` integrally closed with fraction field `K`. -/
theorem maxUnramifiedIntegers_algebraMap_mem_iff_old (R K Ks : Type*) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K] [Field Ks] [Algebra K Ks]
    [Algebra R Ks] [IsScalarTower R K Ks] (x : K) :
    algebraMap K (IntermediateField.maxUnramified R K Ks) x ∈
        IntermediateField.maxUnramifiedIntegersOld R K Ks ↔ ∃ y : R, algebraMap R K y = x := by
  rw [IntermediateField.maxUnramifiedIntegersOld, mem_integralClosure_iff,
    isIntegral_algebraMap_iff (algebraMap K _).injective, IsIntegrallyClosed.isIntegral_iff]

/-- As it stood:
Degenerate case `R = K` a field: `R^un = K^un`. -/
theorem maxUnramifiedIntegers_self_eq_top_old (K Ks : Type*) [Field K] [Field Ks] [Algebra K Ks]
    [IsSepClosure K Ks] : IntermediateField.maxUnramifiedIntegersOld K K Ks = ⊤ := by
  rw [eq_top_iff]
  intro y _
  exact Algebra.IsIntegral.isIntegral y

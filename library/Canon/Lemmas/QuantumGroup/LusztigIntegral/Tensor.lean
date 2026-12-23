/-
The tensor powers of Lusztig's integral form of `f` embed in those of `f`.
-/
import Canon.Lemmas.Crystal.Global.NegativeFormFree
import Canon.Lemmas.Hopf.SubalgebraHopf
import Canon.Lemmas.QuantumGroup.LusztigRep.TensorRep

/-!
# Tensor powers of the integral form of `f`

Lusztig's integral form `A_f` of the algebra `f` is free over `A = ℤ[q, q⁻¹]`, whose field of
fractions is `ℚ(q)`.  Hence the canonical maps `A_f ⊗ A_f → f ⊗ f` and
`A_f ⊗ (A_f ⊗ A_f) → f ⊗ (f ⊗ f)`, from tensor products over `A` to tensor products over `ℚ(q)`,
are injective.

## Main results

* `QuantumGroup.LusztigAlgebraB.tensorVal_integralForm_injective`
* `QuantumGroup.LusztigAlgebraB.tensorVal₃_integralForm_injective`
-/

open scoped TensorProduct

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- Lusztig's integral form of `f` is flat over `ℤ[q, q⁻¹]`. -/
theorem flat_integralForm : Module.Flat (laurentSubalgebra ℤ ℚ) (integralForm C) :=
  haveI := free_integralForm C
  inferInstance

/-- The canonical map `A_f ⊗ A_f → f ⊗ f` is injective. -/
theorem tensorVal_integralForm_injective :
    Function.Injective ((integralForm C).tensorVal (K := RatFunc ℚ)) :=
  haveI := flat_integralForm C
  Subalgebra.tensorVal_injective (integralForm C)

/-- The canonical map `A_f ⊗ (A_f ⊗ A_f) → f ⊗ (f ⊗ f)` is injective. -/
theorem tensorVal₃_integralForm_injective :
    Function.Injective ((integralForm C).tensorVal₃ (K := RatFunc ℚ)) :=
  haveI := flat_integralForm C
  Subalgebra.tensorVal₃_injective (integralForm C)

end LusztigAlgebraB

end QuantumGroup

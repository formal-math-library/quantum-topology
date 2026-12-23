/-
The weight spaces of Lusztig's algebra: finite dimension and nondegeneracy of the form.
-/
import Canon.Lemmas.QuantumGroup.WeightGrading
import Canon.Lemmas.QuantumGroup.VermaRelations
import Canon.Lemmas.Crystal.Loop.Singular
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Lusztig's form on a weight space of `f`

The weight space `f_ν = QuantumGroup.LusztigAlgebraB.weightSpace C ν` has finite dimension
(`QuantumGroup.LusztigAlgebraB.finite_weightSpace`, an instance).  Distinct weight spaces are
orthogonal for Lusztig's form and `f` is their sum, so the restriction of the form to `f_ν` is
nondegenerate (`QuantumGroup.LusztigAlgebraB.nondegenerate_form_weightSpace`).
-/

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- The weight spaces of `f` have finite dimension, as an instance. -/
instance finite_weightSpace (ν : I →₀ ℕ) : Module.Finite (RatFunc ℚ) (weightSpace C ν) :=
  finiteDimensional_weightSpace C ν

/-- An element of `f_ν` that is orthogonal to `f_ν` for Lusztig's form is zero. -/
theorem eq_zero_of_form_eq_zero_of_mem_weightSpace {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ weightSpace C ν) (h : ∀ y ∈ weightSpace C ν, form C x y = 0) : x = 0 := by
  refine eq_zero_of_form_eq_zero C fun y => ?_
  have hy : y ∈ ⨆ μ : I →₀ ℕ, weightSpace C μ := by
    rw [iSup_weightSpace]
    trivial
  induction hy using Submodule.iSup_induction' with
  | mem μ y hy =>
    by_cases hμ : ν = μ
    · subst hμ
      exact h y hy
    · exact form_eq_zero_of_mem_weightSpace C hμ hx hy
  | zero => rw [map_zero]
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]

/-- The restriction of Lusztig's form to the weight space `f_ν` is nondegenerate. -/
theorem nondegenerate_form_weightSpace (ν : I →₀ ℕ) :
    LinearMap.BilinForm.Nondegenerate
      ((form C).domRestrict₁₂ (weightSpace C ν) (weightSpace C ν)) := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · refine Subtype.ext (eq_zero_of_form_eq_zero_of_mem_weightSpace C x.2 fun y hy => ?_)
    exact hx ⟨y, hy⟩
  · refine Subtype.ext (eq_zero_of_form_eq_zero_of_mem_weightSpace C y.2 fun x hx' => ?_)
    rw [form_symm]
    exact hy ⟨x, hx'⟩

end LusztigAlgebraB

end QuantumGroup

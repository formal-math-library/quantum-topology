/-
A number field inside the complex numbers and an algebraic number lie in a larger number field.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.NumberField.Basic

/-!
# Enlarging a number field inside `ℂ` by an algebraic number

## Main statements

* `Graph.exists_numberField_ge_mem`: a subfield of `ℂ` that is a number field and a complex
  number integral over `ℚ` lie in a subfield of `ℂ` that is again a number field.
-/

namespace Graph

/-- A number field `K` inside `ℂ` and a complex number `z` that is integral over `ℚ` lie in a
number field `M` inside `ℂ`: the compositum of `K` and `ℚ(z)`, which is finite over `ℚ`. -/
theorem exists_numberField_ge_mem (K : Subfield ℂ) [NumberField K] {z : ℂ}
    (hz : IsIntegral ℚ z) : ∃ M : Subfield ℂ, NumberField M ∧ K ≤ M ∧ z ∈ M := by
  let K' : IntermediateField ℚ ℂ := K.toIntermediateField fun q => by
    rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem K q
  let F : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {z}
  have hK : FiniteDimensional ℚ K' := (inferInstance : FiniteDimensional ℚ K)
  have hF : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional hz
  have hsup : FiniteDimensional ℚ (K' ⊔ F : IntermediateField ℚ ℂ) :=
    IntermediateField.finiteDimensional_sup K' F
  refine ⟨(K' ⊔ F).toSubfield, ?_, ?_, ?_⟩
  · exact { to_charZero := inferInstance, to_finiteDimensional := hsup }
  · intro x hx
    exact (le_sup_left : K' ≤ K' ⊔ F) hx
  · exact (le_sup_right : F ≤ K' ⊔ F) (IntermediateField.mem_adjoin_simple_self ℚ z)

end Graph

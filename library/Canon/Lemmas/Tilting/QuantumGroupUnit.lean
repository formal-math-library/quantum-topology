/-
The unit object of the category of a quantum group is not zero.
-/
import Canon.Tilting.QuantumGroupCategory
import Canon.Lemmas.Tilting.QuantumGroupNegligible
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.QuantumGroup.RestrictedHopf

/-!
# The unit object of the category of a quantum group

The quantum trace of the identity of the trivial representation is `1`, so the unit object of
`Tilting.quantumGroupCategory C ζ` is not a zero object: its identity is not zero.
-/

universe v u

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type v} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

/-- The quantum trace of the identity of the unit object is `1`. -/
theorem quantumGroupCategory.trace_id_unit :
    quantumGroupCategory.trace C ζ (𝟙_ (quantumGroupCategory.tilting C ζ).FullSubcategory)
      (𝟙 _) = 1 := by
  change Hopf.quantumTraceB (Hopf.trivialRep k _) _ LinearMap.id = 1
  rw [Hopf.quantumTrace_trivialRep, RestrictedUq.counit_K, LinearMap.id_apply, mul_one]

/-- The identity of the unit object of the category of the quantum group is not zero. -/
theorem quantumGroupCategory.id_unit_ne_zero : 𝟙 (𝟙_ (quantumGroupCategory C ζ)) ≠ 0 := fun h =>
  quantumGroupCategory.not_isZero_obj_of_trace_ne_zero C ζ
    (X := 𝟙_ (quantumGroupCategory.tilting C ζ).FullSubcategory)
    (by rw [quantumGroupCategory.trace_id_unit]; exact one_ne_zero)
    ((Limits.IsZero.iff_id_eq_zero _).2 h)

end Tilting

import Canon.Lemmas.QuantumGroup.Positivity.Objects.Laws
import Canon.Lemmas.QuantumGroup.Positivity.Operators.Form
import Canon.Lemmas.QuantumGroup.Positivity.Operators.Restriction

/-!
# The laws of the operators

The graded operators of a symmetric datum satisfy the laws that the basis of `f` needs.

* `QuantumGroup.PositivityRoute.operatorLaws`: the laws.
-/

namespace QuantumGroup

namespace PositivityRoute

variable {I : Type} [Fintype I] [LinearOrder I] (C : CartanDatum I)

/-- The graded operators of a symmetric datum satisfy the laws used for the basis of `f`. -/
theorem operatorLaws (hC : ∀ i, C.pairing i i = 2) : OperatorLaws C where
  pairing_self := hC
  finite _ u v N := finiteDimensional_gradedOperators C hC u v N
  coeff_form _ u v N := form_word_word C hC u v N
  exists_restriction ν' ν'' w := by
    obtain ⟨B⟩ := nonempty_restrictionBasis C hC w
    refine ⟨B.index, B.fintype, fun k => (B.word k).1, fun k => (B.word k).2, B.degree, B.map,
      B.terms_eq, B.map_mem, fun x y N f hf => ?_⟩
    obtain ⟨X, hX, hfX⟩ := B.exists_eq_sum (x, y) N f hf
    refine ⟨X, ⟨hX, hfX⟩, fun Y hY => ?_⟩
    refine sub_eq_zero.1 (B.eq_zero_of_sum (x, y) (Y - X) (fun k => ?_) ?_)
    · exact sub_mem (juxtHom_le_juxtOperators C _ _ _ (hY.1 k))
        (juxtHom_le_juxtOperators C _ _ _ (hX k))
    · simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [← hY.2, ← hfX, sub_self]

end PositivityRoute

end QuantumGroup

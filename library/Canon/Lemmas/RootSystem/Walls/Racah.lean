/-
Lengths of the dominant weights below a dominant weight of a Cartan datum of finite type.
-/
import Canon.Lemmas.RootSystem.TensorMultiplicityOne
import Canon.Lemmas.Tilting.General.WeylWeights

/-!
# Dominant weights below a dominant weight are not longer

Let `C` be a Cartan datum of finite type.  The square length of a weight `x` is measured by
the integer `C.scaledWeightForm x x`, the value of the invariant form multiplied by the
determinant of the Cartan matrix; it is invariant under the Weyl group
(`CartanDatum.scaledWeightForm_apply_apply`).

* `CartanDatum.IsFiniteType.scaledWeightForm_le_of_sub_mem_closure`: a dominant weight below a
  dominant weight `γ` is not longer than `γ`.

The other facts on lengths and on the classical Racah sum `C.tensorMultiplicity` are in
`Canon.Lemmas.RootSystem.TensorMultiplicityOne`: the weights of the Weyl character of a dominant
weight `γ` are not longer than `γ`
(`CartanDatum.IsFiniteType.scaledWeightForm_le_of_coeff_weylCharacter_ne_zero`); if the
multiplicity of `x` in the product of `γ` and `a` is not zero, then `x - a` is not longer than
`γ` (`CartanDatum.IsFiniteType.scaledWeightForm_sub_le_of_tensorMultiplicity_ne_zero`); and this
multiplicity is `1` when `x - a` is conjugate to `γ`
(`CartanDatum.IsFiniteType.tensorMultiplicity_eq_one_of_apply_eq_sub`).
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- A dominant weight below a dominant weight `γ` of a Cartan datum of finite type is not
longer than `γ`: the difference of the square lengths is `(γ - γ', γ + γ')`, the form of a sum
of simple roots with a dominant weight. -/
theorem IsFiniteType.scaledWeightForm_le_of_sub_mem_closure [DecidableEq I]
    (hC : C.IsFiniteType) {γ γ' : I → ℤ} (hγ : C.IsDominant γ) (hγ' : C.IsDominant γ')
    (h : γ - γ' ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) :
    C.scaledWeightForm γ' γ' ≤ C.scaledWeightForm γ γ := by
  obtain ⟨β, hβ, hβeq⟩ := exists_toWeight_eq_of_mem_closure h
  have hkey : C.scaledWeightForm γ γ - C.scaledWeightForm γ' γ' =
      C.index * C.form β (γ + γ') := by
    rw [← scaledWeightForm_toWeight_left, hβeq]
    simp only [sub_eq_add_neg, scaledWeightForm_add_left, scaledWeightForm_add_right,
      scaledWeightForm_neg_left]
    rw [C.scaledWeightForm_comm γ' γ]
    ring
  have hnonneg : 0 ≤ C.form β (γ + γ') :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hβ i)
      (mul_nonneg (Int.natCast_nonneg _) (add_nonneg (hγ i) (hγ' i)))
  have := mul_nonneg (C.index_pos hC).le hnonneg
  linarith

end QuantumGroup.CartanDatum

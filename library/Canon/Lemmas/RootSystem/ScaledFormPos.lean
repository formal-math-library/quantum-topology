/-
The integer numerator of the invariant form on the weights of a Cartan datum of finite type is
not negative.
-/
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.Lemmas.RootSystem.CartanDet
import Canon.Lemmas.RootSystem.FiniteType
import Canon.Lemmas.RootSystem.SmallRank

/-!
# The form on the weight lattice is not negative

For a Cartan datum `C` of finite type the integer `C.scaledWeightForm x x`, which is `D (x, x)`
for the determinant `D` of the Cartan matrix, is not negative for every weight `x`: the weight
`D x` is the image `∑ i, β i • α_i` of the element `β = adj x` of the root lattice, `adj` being
the adjugate of the Cartan matrix, and `D (D x, D x) = D (β, β)`.  So
`C.scaledWeightForm (x - a) (x - a)` is a square distance on the weight lattice, with values in
the natural numbers.

* `QuantumGroup.CartanDatum.IsFiniteType.scaledWeightForm_self_nonneg`
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The determinant of the Cartan matrix times a weight `x` is the image of the element
`adj x` of the root lattice, for the adjugate `adj` of the Cartan matrix. -/
theorem toWeight_adjugate_mulVec (C : CartanDatum I) (x : I → ℤ) :
    C.toWeight (C.cartan.adjugate.mulVec x) = C.index • x := by
  rw [toWeight_eq_mulVec, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  rfl

/-- The determinant of the Cartan matrix times the integer numerator of the square length of a
weight `x` is the square length of the element `adj x` of the root lattice. -/
theorem index_mul_scaledWeightForm_self (C : CartanDatum I) (x : I → ℤ) :
    C.index * C.scaledWeightForm x x = C.rootNorm (C.cartan.adjugate.mulVec x) := by
  have h := C.scaledWeightForm_toWeight_left (C.cartan.adjugate.mulVec x) x
  rw [toWeight_adjugate_mulVec, scaledWeightForm_smul_left] at h
  have h' : C.rootNorm (C.cartan.adjugate.mulVec x) =
      C.form (C.cartan.adjugate.mulVec x) (C.index • x) := by
    rw [← toWeight_adjugate_mulVec]
    rfl
  rw [h', form_smul_right]
  exact h

/-- The integer numerator of the square length of a weight of a Cartan datum of finite type is
not negative. -/
theorem IsFiniteType.scaledWeightForm_self_nonneg (hC : C.IsFiniteType) (x : I → ℤ) :
    0 ≤ C.scaledWeightForm x x := by
  have hD : 0 < C.index := hC.det_cartan_pos
  have h := C.index_mul_scaledWeightForm_self x
  have h1 := hC.rootNorm_nonneg (C.cartan.adjugate.mulVec x)
  rw [← h] at h1
  exact nonneg_of_mul_nonneg_right h1 hD

end CartanDatum

end QuantumGroup

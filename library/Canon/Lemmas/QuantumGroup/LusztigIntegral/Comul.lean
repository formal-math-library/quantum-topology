/-
The comultiplication of Lusztig's integral form of `f`.
-/
import Canon.Lemmas.QuantumGroup.LusztigIntegral.Tensor
import Canon.Lemmas.QuantumGroup.LusztigIntegralWords

/-!
# The comultiplication of the integral form of `f`

Lusztig's map `r : f → f ⊗ f` carries the integral form `A_f` into the image of
`A_f ⊗ A_f`, tensor product over `A = ℤ[q, q⁻¹]`, and this image is a copy of `A_f ⊗ A_f`,
because `A_f` is free over `A`.  So `r` restricts to an `A`-linear map
`A_f → A_f ⊗ A_f`, the comultiplication of `A_f`.

## Main definitions and results

* `Subalgebra.tensorVal_list_sum`, `Subalgebra.tensorVal₃_list_sum`: the canonical maps
  `S ⊗ S → H ⊗ H` and `S ⊗ (S ⊗ S) → H ⊗ (H ⊗ H)` on a sum of pure tensors.
* `QuantumGroup.LusztigAlgebraB.comulInt C`: the comultiplication of `A_f`.
* `QuantumGroup.LusztigAlgebraB.tensorVal_comulInt`: it is carried to `r`.
* `QuantumGroup.LusztigAlgebraB.comulInt_eq_sum_iff`: `Δ (x) = ∑ y ⊗ z` in `A_f ⊗ A_f` exactly
  when `r (x) = ∑ y ⊗ z` in `f ⊗ f`.
* `QuantumGroup.LusztigAlgebraB.exists_comulInt_eq_sum`: the existence statement in the form
  used for the Grothendieck ring of the Khovanov–Lauda–Rouquier algebras.
-/

open scoped TensorProduct

namespace Subalgebra

variable {A K H : Type*} [CommRing A] [Field K] [Algebra A K]
  [Ring H] [Algebra K H] [Algebra A H] [IsScalarTower A K H] (S : Subalgebra A H)

/-- The canonical map `S ⊗[A] S → H ⊗[K] H` on a sum of pure tensors. -/
theorem tensorVal_list_sum (l : List (S × S)) :
    S.tensorVal (K := K) (l.map fun p => p.1 ⊗ₜ[A] p.2).sum =
      (l.map fun p => (p.1 : H) ⊗ₜ[K] (p.2 : H)).sum := by
  induction l with
  | nil => rw [List.map_nil, List.sum_nil, List.map_nil, List.sum_nil, map_zero]
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons, map_add, ih, List.map_cons, List.sum_cons, tensorVal_tmul]

/-- The canonical map `S ⊗[A] (S ⊗[A] S) → H ⊗[K] (H ⊗[K] H)` on a sum of pure tensors. -/
theorem tensorVal₃_list_sum (l : List (S × S × S)) :
    S.tensorVal₃ (K := K) (l.map fun p => p.1 ⊗ₜ[A] (p.2.1 ⊗ₜ[A] p.2.2)).sum =
      (l.map fun p => (p.1 : H) ⊗ₜ[K] ((p.2.1 : H) ⊗ₜ[K] (p.2.2 : H))).sum := by
  induction l with
  | nil => rw [List.map_nil, List.sum_nil, List.map_nil, List.sum_nil, map_zero]
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons, map_add, ih, List.map_cons, List.sum_cons, tensorVal₃_tmul,
      tensorVal_tmul]

end Subalgebra

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- The map `r` carries the integral form `A_f` into the image of `A_f ⊗ A_f`. -/
theorem comul_mem_range_tensorVal (x : integralForm C) :
    comul C (x : LusztigAlgebraB C) ∈
      LinearMap.range ((integralForm C).tensorVal (K := RatFunc ℚ)).toLinearMap := by
  obtain ⟨l, -, hl⟩ := exists_comul_eq_sum_of_mem_integralForm C x.2
  exact ⟨(l.map fun p => p.1 ⊗ₜ[laurentSubalgebra ℤ ℚ] p.2).sum, by
    rw [AlgHom.toLinearMap_apply, Subalgebra.tensorVal_list_sum, hl]⟩

/-- The comultiplication of Lusztig's integral form `A_f`: the map
`A_f → A_f ⊗ A_f`, linear over `ℤ[q, q⁻¹]`, that the inclusion of `A_f ⊗ A_f` in `f ⊗ f`
carries to Lusztig's map `r`. -/
noncomputable def comulInt :
    integralForm C →ₗ[laurentSubalgebra ℤ ℚ]
      integralForm C ⊗[laurentSubalgebra ℤ ℚ] integralForm C :=
  (LinearEquiv.ofInjective ((integralForm C).tensorVal (K := RatFunc ℚ)).toLinearMap
      (tensorVal_integralForm_injective C)).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict _
      ((comul C).restrictScalars (laurentSubalgebra ℤ ℚ) ∘ₗ (integralForm C).val.toLinearMap)
      (comul_mem_range_tensorVal C)

/-- The inclusion of `A_f ⊗ A_f` in `f ⊗ f` carries the comultiplication of `A_f` to `r`. -/
theorem tensorVal_comulInt (x : integralForm C) :
    (integralForm C).tensorVal (K := RatFunc ℚ) (comulInt C x) =
      comul C (x : LusztigAlgebraB C) := by
  have h := (LinearEquiv.ofInjective ((integralForm C).tensorVal (K := RatFunc ℚ)).toLinearMap
    (tensorVal_integralForm_injective C)).apply_symm_apply
      (LinearMap.codRestrict _
        ((comul C).restrictScalars (laurentSubalgebra ℤ ℚ) ∘ₗ (integralForm C).val.toLinearMap)
        (comul_mem_range_tensorVal C) x)
  exact congrArg Subtype.val h

/-- In `A_f ⊗ A_f` the comultiplication of `x` is the sum of the tensors `y ⊗ z` of a list
exactly when `r (x)` is the sum of the same tensors in `f ⊗ f`. -/
theorem comulInt_eq_sum_iff (x : integralForm C) (l : List (integralForm C × integralForm C)) :
    comulInt C x = (l.map fun p => p.1 ⊗ₜ[laurentSubalgebra ℤ ℚ] p.2).sum ↔
      comul C (x : LusztigAlgebraB C) = (l.map fun p =>
        (p.1 : LusztigAlgebraB C) ⊗ₜ[RatFunc ℚ] (p.2 : LusztigAlgebraB C)).sum := by
  rw [← tensorVal_comulInt, ← Subalgebra.tensorVal_list_sum]
  exact ⟨fun h => congrArg _ h, fun h => tensorVal_integralForm_injective C h⟩

/-- **The comultiplication `r` of `f` restricts to the integral form `A_f`**: there is a map
`Δ' : A_f → A_f ⊗ A_f`, linear over `ℤ[q, q⁻¹]`, such that every `Δ' (x)` is the sum of the
tensors `y ⊗ z` of a list that also gives `r (x)` in `f ⊗ f`. -/
theorem exists_comulInt_eq_sum :
    ∃ Δ' : integralForm C →ₗ[laurentSubalgebra ℤ ℚ]
        integralForm C ⊗[laurentSubalgebra ℤ ℚ] integralForm C,
      ∀ x : integralForm C, ∃ l : List (integralForm C × integralForm C),
        Δ' x = (l.map fun p => p.1 ⊗ₜ[laurentSubalgebra ℤ ℚ] p.2).sum ∧
        comul C (x : LusztigAlgebraB C) = (l.map fun p =>
          (p.1 : LusztigAlgebraB C) ⊗ₜ[RatFunc ℚ] (p.2 : LusztigAlgebraB C)).sum := by
  refine ⟨comulInt C, fun x => ?_⟩
  obtain ⟨l, -, hl⟩ := exists_comul_eq_sum_of_mem_integralForm C x.2
  exact ⟨l, (comulInt_eq_sum_iff C x l).2 hl, hl⟩

end LusztigAlgebraB

end QuantumGroup

/-
The bar-conjugate of the quasi-R-matrix on a tensor product of integrable highest weight modules:
lemmas.
-/
import Canon.Lemmas.QuantumGroup.CanonicalSnoc
import Canon.Lemmas.QuantumGroup.QuasiRBar
import Canon.Lemmas.QuantumGroup.TensorPure

/-!
# Lemmas on the bar-conjugate `Θ̄^(ℓ)` of the quasi-R-matrix

* `quasiRBarCoeff_zero`, `quasiRBarCoeff_single_mul`: the coefficients of the terms of weight `0`
  and `α_i`; the term of weight `α_i` is `(q_i - q_i⁻¹) F_i ⊗ E_i`.
* `quasiRBar_two_apply`: the operator `Θ̄^(ℓ)` of two factors is `Θ̄_{12}`.
* `quasiRBar_snocTensor_vector`: `Θ̄^(ℓ+1) (x ⊗ v) = Θ̄^(ℓ) x ⊗ v`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I)

/-- The coefficient of the term of weight `0` is `1`. -/
theorem quasiRBarCoeff_zero : Carrier.quasiRBarCoeff C 0 = 1 := by
  rw [Carrier.quasiRBarCoeff, Finsupp.sum_zero_index, Finsupp.sum_zero_index, pow_zero, pow_zero,
    inv_one, one_mul]

/-- The coefficient of the term of weight `α_i` is `-q_i⁻¹`, and the term is
`(q_i - q_i⁻¹) F_i ⊗ E_i`. -/
theorem quasiRBarCoeff_single_mul (i : I) :
    Carrier.quasiRBarCoeff C (Finsupp.single i 1) * (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) =
      (RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ := by
  have hX : ((RatFunc.X : RatFunc ℚ) ^ C.d i) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  rw [Carrier.quasiRBarCoeff, Finsupp.sum_single_index rfl, Finsupp.sum_single_index (zero_mul _),
    one_mul, pow_one]
  field_simp
  ring

/-- On two factors `Θ̄^(2)` is the single factor `Θ̄_{12}`, applied after the trivial factor of the
first place. -/
theorem quasiRBar_two_apply (lam : Fin 2 → I → ℕ)
    (w : ⨂[RatFunc ℚ] m : Fin 2, IntegrableModule.RootForm C (lam m)) :
    Carrier.quasiRBar C lam w = canonicalSum C lam 1 (Carrier.quasiRBarCoeff C) w := by
  have h2 : Carrier.quasiRBar C lam =
      canonicalSum C lam 0 (Carrier.quasiRBarCoeff C) *
        canonicalSum C lam 1 (Carrier.quasiRBarCoeff C) := by
    rw [Carrier.quasiRBar, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_cons, List.prod_nil, mul_one]
    rfl
  rw [h2, Module.End.mul_apply, canonicalSum_of_val_eq_zero C lam 0 _ rfl, quasiRBarCoeff_zero,
    one_smul, Module.End.one_apply]

/-- The operator `Θ̄^(ℓ)` of `l + 1` factors sends `x ⊗ v`, for the highest weight vector `v` of the
last factor, to `Θ̄^(l) x ⊗ v`. -/
theorem quasiRBar_snocTensor_vector {l : ℕ} (lam : Fin (l + 1) → I → ℕ)
    (x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc)) :
    Carrier.quasiRBar C lam
        (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x
          (vector C (lam (Fin.last l)))) =
      PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m))
        (Carrier.quasiRBar C (fun m => lam m.castSucc) x) (vector C (lam (Fin.last l))) := by
  have key : ∀ (L : List (Fin l))
      (z : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc)),
      (L.map fun m => canonicalSum C lam m.castSucc (Carrier.quasiRBarCoeff C)).prod
          (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) z
            (vector C (lam (Fin.last l)))) =
        PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m))
          ((L.map fun m =>
              canonicalSum C (fun m => lam m.castSucc) m (Carrier.quasiRBarCoeff C)).prod z)
          (vector C (lam (Fin.last l))) := by
    intro L
    induction L with
    | nil => intro z; rfl
    | cons m L ih =>
      intro z
      simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, ih,
        canonicalSum_castSucc_snocTensor]
  rw [Carrier.quasiRBar, Carrier.quasiRBar, List.ofFn_succ', List.concat_eq_append,
    List.prod_append, List.prod_singleton, Module.End.mul_apply,
    canonicalSum_last_snocTensor_vector, quasiRBarCoeff_zero, one_smul, List.ofFn_eq_map,
    List.ofFn_eq_map]
  exact key _ x

end IntegrableModule.RootForm

end QuantumGroup

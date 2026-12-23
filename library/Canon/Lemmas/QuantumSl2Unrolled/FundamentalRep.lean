/-
The fundamental representation of the restricted unrolled quantum group of `sl(2)`, and the
square of the antipode on the generator `E`.
-/
import Canon.Lemmas.QuantumSl2Unrolled.FundamentalMatrices
import Canon.Lemmas.QuantumSl2Unrolled.RestrictedHopf

/-!
# The fundamental representation of the restricted unrolled quantum group of `sl(2)`

For `r ≥ 2` and `q ^ 2 ≠ 1` the algebra `QuantumSl2.Restricted k q r` acts on `k ^ 2`, with `E`
and `F` the two matrix units, `K = diag (q, q⁻¹)` and `H = diag (1, -1)`. The representation
shows that `E` is not zero, which makes the scalar in `S² E = q² E` well defined.

## Main statements

* `QuantumSl2.Restricted.fundamentalRep`: the representation, with its values
  `QuantumSl2.Restricted.fundamentalRep_gen` on the generators.
* `QuantumSl2.Restricted.gen_E_ne_zero`: `E ≠ 0`.
* `QuantumSl2.Restricted.HopfStructure.antipode_antipode_E`: `S (S E) = q² E` for every Hopf
  structure with the values of Costantino, Geer and Patureau-Mirand on the generators.
* `QuantumSl2.Restricted.smul_gen_E_injective`: `a E = b E` forces `a = b`.
* `QuantumSl2.Restricted.one_tmul_gen_E_add_ne_flip`: `1 ⊗ E + E ⊗ K ≠ E ⊗ 1 + K ⊗ E`.
-/

universe u

open scoped TensorProduct

namespace QuantumSl2

namespace Restricted

variable {k : Type u} [Field k] {q : kˣ} {r : ℕ}

/-- The matrices of the five generators in the fundamental representation. -/
def fundamentalMatrix (q : kˣ) : GeneratorH → Matrix (Fin 2) (Fin 2) k
  | .E => !![0, 1; 0, 0]
  | .F => !![0, 0; 1, 0]
  | .K => !![(q : k), 0; 0, (q : k)⁻¹]
  | .Kinv => !![(q : k)⁻¹, 0; 0, (q : k)]
  | .H => !![1, 0; 0, -1]

/-- The matrices of the fundamental representation satisfy the defining relations of the
restricted quantum group, for `r ≥ 2` and `q ^ 2 ≠ 1`. -/
theorem lift_fundamentalMatrix_eq (hr : 2 ≤ r) (hq : (q : k) ^ 2 ≠ 1)
    ⦃a b : FreeAlgebra k GeneratorH⦄ (h : RestrictedRel k q r a b) :
    FreeAlgebra.lift k (fundamentalMatrix q) a = FreeAlgebra.lift k (fundamentalMatrix q) b := by
  cases h
  · simp [fundamentalMatrix]
  · simp [fundamentalMatrix]
  · simpa [fundamentalMatrix] using FundamentalMatrix.H_mul_E_sub (k := k)
  · simpa [fundamentalMatrix] using FundamentalMatrix.H_mul_F_sub (k := k)
  · simpa [fundamentalMatrix] using FundamentalMatrix.K_mul_Kinv q.ne_zero
  · simpa [fundamentalMatrix] using FundamentalMatrix.Kinv_mul_K q.ne_zero
  · simpa [fundamentalMatrix] using FundamentalMatrix.K_mul_E_mul_Kinv (q : k)
  · simpa [fundamentalMatrix] using FundamentalMatrix.K_mul_F_mul_Kinv (q : k)
  · simpa [fundamentalMatrix] using FundamentalMatrix.E_mul_F_sub q.ne_zero hq
  · simpa [fundamentalMatrix] using FundamentalMatrix.E_pow (k := k) hr
  · simpa [fundamentalMatrix] using FundamentalMatrix.F_pow (k := k) hr

/-- The fundamental representation of the restricted quantum group on `k ^ 2`, for `r ≥ 2` and
`q ^ 2 ≠ 1`. -/
noncomputable def fundamentalRep (hr : 2 ≤ r) (hq : (q : k) ^ 2 ≠ 1) :
    Restricted k q r →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  lift (fundamentalMatrix q) (lift_fundamentalMatrix_eq hr hq)

/-- The fundamental representation takes the generators to their matrices. -/
theorem fundamentalRep_gen (hr : 2 ≤ r) (hq : (q : k) ^ 2 ≠ 1) (g : GeneratorH) :
    fundamentalRep hr hq (gen g) = fundamentalMatrix q g :=
  lift_gen _ _ g

/-- For `r ≥ 2` and `q ^ 2 ≠ 1` the generator `E` of the restricted quantum group is not zero:
it acts on `k ^ 2` by a matrix unit. -/
theorem gen_E_ne_zero (hr : 2 ≤ r) (hq : (q : k) ^ 2 ≠ 1) : (gen .E : Restricted k q r) ≠ 0 := by
  intro h
  have h1 := fundamentalRep_gen hr hq .E
  rw [h, map_zero] at h1
  simpa [fundamentalMatrix] using congrFun (congrFun h1 0) 1

/-- For `r ≥ 2` and `q ^ 2 ≠ 1` a scalar is determined by its multiple of `E`. -/
theorem smul_gen_E_injective (hr : 2 ≤ r) (hq : (q : k) ^ 2 ≠ 1) :
    Function.Injective fun c : k => c • (gen .E : Restricted k q r) :=
  smul_left_injective k (gen_E_ne_zero hr hq)

/-- For `r ≥ 2` and `q ^ 2 ≠ 1` the tensor `1 ⊗ E + E ⊗ K` is not its flip `E ⊗ 1 + K ⊗ E`: the
coproduct of Costantino, Geer and Patureau-Mirand is not cocommutative. The functional that reads
the entry `(0, 1)` of the fundamental representation, applied to the left factor, separates
them: it gives `K` on the first and `1` on the second. -/
theorem one_tmul_gen_E_add_ne_flip (hr : 2 ≤ r) (hq : (q : k) ^ 2 ≠ 1) :
    (1 ⊗ₜ[k] gen .E + gen .E ⊗ₜ[k] gen .K : Restricted k q r ⊗[k] Restricted k q r) ≠
      gen .E ⊗ₜ[k] 1 + gen .K ⊗ₜ[k] gen .E := by
  intro h
  have h' := congrArg ((TensorProduct.lid k (Restricted k q r)).toLinearMap ∘ₗ
    (Matrix.entryLinearMap k k (0 : Fin 2) (1 : Fin 2) ∘ₗ
      (fundamentalRep hr hq).toLinearMap).rTensor (Restricted k q r)) h
  simp only [LinearMap.comp_apply, map_add, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.lid_tmul, AlgHom.toLinearMap_apply, Matrix.entryLinearMap_apply, map_one,
    fundamentalRep_gen] at h'
  simp only [fundamentalMatrix, Matrix.one_apply_ne (zero_ne_one' (Fin 2)), zero_smul, zero_add,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_smul, add_zero] at h'
  have h1 := congrArg (fun m => m 0 0) ((fundamentalRep_gen hr hq .K).symm.trans
    ((congrArg (fundamentalRep hr hq) h').trans (map_one _)))
  simp only [fundamentalMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.one_apply_eq] at h1
  exact hq (by rw [h1, one_pow])

/-- The square of the antipode on `E`: `S (S E) = K E K⁻¹ = q² E`, for every Hopf structure with
the values of Costantino, Geer and Patureau-Mirand on the generators. -/
theorem HopfStructure.antipode_antipode_E (S : HopfStructure k q r) :
    MulOpposite.unop (S.antipode (MulOpposite.unop (S.antipode (gen .E)))) =
      ((q : k) ^ 2) • gen .E := by
  rw [S.antipode_E, MulOpposite.unop_op, neg_eq_smul, map_smul, map_mul, S.antipode_E,
    S.antipode_Kinv, MulOpposite.unop_smul, MulOpposite.unop_mul, MulOpposite.unop_op,
    MulOpposite.unop_op, neg_eq_smul, mul_smul_comm, smul_smul, ← mul_assoc, KEKinv]
  norm_num

end Restricted

end QuantumSl2

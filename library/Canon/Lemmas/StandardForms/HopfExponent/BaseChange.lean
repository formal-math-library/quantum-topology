/-
Involutivity and periods of the Sweedler powers under extension of the base field.
-/
import Canon.Lemmas.Hopf.ExponentCube
import Canon.Lemmas.Hopf.LarsonRadford
import Canon.Lemmas.Hopf.Maschke
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# Semisimple Hopf algebras over a field with `CharZero`

The theorems of Larson–Radford and the cube bound of Etingof–Gelaki are in the library for an
algebraically closed field. Both descend from the algebraic closure.

* `StandardForms.HopfExponent.isSemisimpleRing_baseChange`: semisimplicity survives an extension
  of the base field, as an integral of counit `1` stays one.
* `StandardForms.HopfExponent.convPow_id_baseChange`: Sweedler powers commute with base change.
* `StandardForms.HopfExponent.isInvolutory_of_isSemisimpleRing`: `S² = id`.
* `StandardForms.HopfExponent.convPow_id_finrank_cube`: the `n ^ 3`-th Sweedler power is trivial.
-/

open Coalgebra HopfAlgebra TensorProduct WithConv

namespace StandardForms.HopfExponent

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (K : Type*) [Field K] [Algebra k K]

/-- An extension of scalars of a semisimple Hopf algebra is semisimple. -/
theorem isSemisimpleRing_baseChange [FiniteDimensional k H] [IsSemisimpleRing H] :
    IsSemisimpleRing (K ⊗[k] H) := by
  obtain ⟨Λ, hl, -, hε⟩ := Hopf.exists_integral_of_isSemisimpleRing (Bialgebra.counitAlgHom k H)
  have h1 : counit (R := k) Λ = 1 := hε
  refine Hopf.isSemisimpleRing_of_integral (k := K) (Λ := (1 : K) ⊗ₜ[k] Λ) (fun x => ?_) ?_
  · induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [add_mul, hx, hy, map_add, add_smul]
    | tmul a h =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, hl h, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', TensorProduct.counit_tmul]
      simp
  · simp [h1]

/-- Sweedler powers commute with extension of scalars. -/
theorem convPow_id_baseChange (n : ℕ) (h : H) :
    (toConv (LinearMap.id (R := K) (M := K ⊗[k] H)) ^ n).ofConv ((1 : K) ⊗ₜ[k] h) =
      (1 : K) ⊗ₜ[k] (toConv (LinearMap.id (R := k) (M := H)) ^ n).ofConv h := by
  induction n generalizing h with
  | zero =>
    rw [pow_zero, pow_zero, LinearMap.convOne_apply, LinearMap.convOne_apply,
      TensorProduct.counit_tmul, CommSemiring.counit_apply, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, smul_assoc, one_smul,
      Algebra.TensorProduct.one_def]
  | succ n ih =>
    rw [pow_succ, pow_succ, LinearMap.convMul_apply, (ℛ k h).convMul_apply, TensorProduct.tmul_sum,
      TensorProduct.comul_tmul, CommSemiring.comul_apply, ← (ℛ k h).eq]
    simp [TensorProduct.tmul_sum, ih]

variable [CharZero k] [FiniteDimensional k H] [IsSemisimpleRing H]

variable (k H) in
/-- **Larson–Radford** over any field with `CharZero`: the antipode of semisimple `H` is an
involution. -/
theorem isInvolutory_of_isSemisimpleRing : Hopf.IsInvolutory k H := by
  let K := AlgebraicClosure k
  have := isSemisimpleRing_baseChange (k := k) (H := H) K
  intro x
  refine (Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective) ?_
  simpa [Algebra.TensorProduct.includeRight_apply] using
    Hopf.isInvolutory_of_isSemisimpleRing K (K ⊗[k] H) ((1 : K) ⊗ₜ[k] x)

variable (k H) in
/-- The Sweedler power with index the cube of the dimension is trivial on semisimple `H` over
any field with `CharZero`. -/
theorem convPow_id_finrank_cube :
    toConv (LinearMap.id : H →ₗ[k] H) ^ (Module.finrank k H ^ 3) = 1 := by
  let K := AlgebraicClosure k
  have := isSemisimpleRing_baseChange (k := k) (H := H) K
  have hK := Hopf.convPow_id_finrank_cube
    (Hopf.isInvolutory_of_isSemisimpleRing K (K ⊗[k] H))
  rw [Module.finrank_baseChange] at hK
  refine (Hopf.convPow_id_eq_one_iff _).2 fun x => ?_
  refine (Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective) ?_
  have hx := (Hopf.convPow_id_eq_one_iff _).1 hK ((1 : K) ⊗ₜ[k] x)
  rw [convPow_id_baseChange] at hx
  simp only [Algebra.TensorProduct.includeRight_apply, hx, TensorProduct.counit_tmul,
    CommSemiring.counit_apply, smul_assoc, one_smul, TensorProduct.tmul_smul,
    Algebra.TensorProduct.one_def]

end StandardForms.HopfExponent

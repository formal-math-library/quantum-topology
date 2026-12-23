/-
Tests for the tensor powers of a module.
-/
import Canon.LinearAlgebra.TensorPower.Module
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Tests for tensor powers

The carrier of `A^n` is Mathlib's `⨂[k]^n A`. Values: `A^0` is `k`, `A^1` is `A`, `A^2` is
`A ⊗ A`, and `A^m ⊗ A^n` is `A^(m + n)` by concatenation of pure tensors. Over a field the
dimension of `A^n` is the `n`-th power of the dimension of `A`; the tensor square of `ℚ³` has
dimension nine, so it is not the cartesian square `ℚ³ × ℚ³`. Property: linear maps out of `A^n`
are the same as multilinear maps of `n` variables in `A`.
-/

namespace ModuleCat

namespace TensorPowSanity

universe u v w

open scoped TensorProduct

open PiTensorProduct

variable (k : Type u) [CommRing k] (A : Type v) [AddCommGroup A] [Module k A]

/-- The elements of `A^n` are those of Mathlib's tensor power `⨂[k]^n A`. -/
theorem coe_tensorPow (n : ℕ) : (tensorPow k A n : Type (max v u)) = ⨂[k]^n A :=
  rfl

/-- The zeroth tensor power is the ground ring, the empty tensor being `1`. -/
theorem exists_linearEquiv_tensorPow_zero :
    ∃ e : tensorPow k A 0 ≃ₗ[k] k, ∀ a : Fin 0 → A, e (tprod k a) = 1 :=
  ⟨isEmptyEquiv (Fin 0), fun a => isEmptyEquiv_apply_tprod (Fin 0) a⟩

/-- The first tensor power is `A`. -/
theorem exists_linearEquiv_tensorPow_one :
    ∃ e : tensorPow k A 1 ≃ₗ[k] A, ∀ a : Fin 1 → A, e (tprod k a) = a 0 :=
  ⟨subsingletonEquiv 0, fun a => subsingletonEquiv_apply_tprod 0 a⟩

/-- The tensor product of the `m`-th and the `n`-th power is the `(m + n)`-th power, by
concatenation of pure tensors. -/
theorem exists_linearEquiv_tensorPow_add (m n : ℕ) :
    ∃ e : tensorPow k A m ⊗[k] tensorPow k A n ≃ₗ[k] tensorPow k A (m + n),
      ∀ (a : Fin m → A) (b : Fin n → A), e (tprod k a ⊗ₜ[k] tprod k b) = tprod k (Fin.append a b) :=
  ⟨TensorPower.mulEquiv, fun a b => TensorPower.tprod_mul_tprod k a b⟩

/-- The second tensor power is `A ⊗ A`. -/
theorem exists_linearEquiv_tensorPow_two :
    ∃ e : A ⊗[k] A ≃ₗ[k] tensorPow k A 2, ∀ a b : A, e (a ⊗ₜ[k] b) = tprod k ![a, b] := by
  have key : ∃ e : A ⊗[k] A ≃ₗ[k] ⨂[k]^2 A, ∀ a b : A, e (a ⊗ₜ[k] b) = tprod k ![a, b] := by
    refine ⟨(TensorProduct.congr (subsingletonEquiv (R := k) (s := fun _ : Fin 1 => A) 0).symm
      (subsingletonEquiv (R := k) (s := fun _ : Fin 1 => A) 0).symm).trans
        (TensorPower.mulEquiv (n := 1) (m := 1)), fun a b => ?_⟩
    have ha : (subsingletonEquiv (R := k) (s := fun _ : Fin 1 => A) 0).symm a =
        tprod k fun _ : Fin 1 => a := by
      rw [LinearEquiv.symm_apply_eq, subsingletonEquiv_apply_tprod]
    have hb : (subsingletonEquiv (R := k) (s := fun _ : Fin 1 => A) 0).symm b =
        tprod k fun _ : Fin 1 => b := by
      rw [LinearEquiv.symm_apply_eq, subsingletonEquiv_apply_tprod]
    rw [LinearEquiv.trans_apply, TensorProduct.congr_tmul, ha, hb]
    refine (TensorPower.tprod_mul_tprod k _ _).trans (congrArg (tprod k) ?_)
    funext i
    fin_cases i <;> rfl
  exact key

/-- Linear maps out of `A^n` are the multilinear maps of `n` variables in `A`. -/
theorem existsUnique_linearMap_of_multilinearMap (n : ℕ) {M : Type w} [AddCommGroup M]
    [Module k M] (f : MultilinearMap k (fun _ : Fin n => A) M) :
    ∃! g : tensorPow k A n →ₗ[k] M, ∀ a : Fin n → A, g (tprod k a) = f a :=
  ⟨lift f, fun a => lift.tprod a, fun _ hg => lift.unique hg⟩

/-- Over a field, the dimension of `A^n` is the `n`-th power of the dimension of `A`. -/
theorem finrank_tensorPow (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (n : ℕ) :
    Module.finrank K (tensorPow K V n) = Module.finrank K V ^ n := by
  have h := Module.finrank_eq_card_basis
    (Basis.piTensorProduct fun _ : Fin n => Module.finBasis K V)
  rw [Fintype.card_pi_const, Fintype.card_fin] at h
  exact h

/-- The tensor square of `ℚ³` has dimension nine. -/
theorem finrank_tensorPow_rat : Module.finrank ℚ (tensorPow ℚ (Fin 3 → ℚ) 2) = 9 := by
  rw [finrank_tensorPow, Module.finrank_fin_fun]
  norm_num

/-- The tensor square of `ℚ³` is not the cartesian square `ℚ³ × ℚ³`, which has dimension six. -/
theorem not_nonempty_linearEquiv_pi :
    ¬ Nonempty (tensorPow ℚ (Fin 3 → ℚ) 2 ≃ₗ[ℚ] (Fin 2 → Fin 3 → ℚ)) := by
  rintro ⟨e⟩
  have h := e.finrank_eq
  rw [finrank_tensorPow_rat, Module.finrank_pi_fintype] at h
  simp at h

end TensorPowSanity

end ModuleCat

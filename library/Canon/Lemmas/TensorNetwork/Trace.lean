/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TensorNetwork.Network
import Mathlib.LinearAlgebra.PiTensorProduct.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Trace

/-!
# The endomorphism of a tensor product with given matrix coefficients, and its trace

Let `X t` be finite-dimensional vector spaces indexed by a finite set `T`, and let `W` be a form
that is multilinear in a vector `x t` and a covector `φ t` for every `t`.  There is exactly one
endomorphism `Φ` of the tensor product `⨂ t, X t` whose matrix coefficients between pure tensors
are the values of `W`: `(⨂ φ) (Φ (⨂ x)) = W x φ`.  Its trace is the contraction of `W` along a
basis of every `X t` and its coordinate forms.

* `TensorNetwork.tensorEvalEquiv`: the canonical isomorphism of `⨂ t, X t` with the dual of
  `⨂ t, (X t)^*`, which pairs pure tensors by `(⨂ x, ⨂ φ) ↦ ∏ t, φ t (x t)`.
* `TensorNetwork.formEnd W`: the endomorphism `Φ`.
* `TensorNetwork.tensorEvalEquiv_formEnd_tprod`, `TensorNetwork.dualDistrib_formEnd_tprod`: its
  matrix coefficients.
* `TensorNetwork.trace_formEnd`: its trace.
-/

open scoped TensorProduct

namespace TensorNetwork

open PiTensorProduct

variable {k : Type*} [Field k] {T : Type*} {X : T → Type*}
  [∀ t, AddCommGroup (X t)] [∀ t, Module k (X t)] [∀ t, Module.Finite k (X t)]

/-- The canonical isomorphism of the tensor product of finite-dimensional spaces `X t`, over a
finite set of indices, with the dual of the tensor product of their dual spaces: a pure tensor
`⨂ x` is sent to the linear form whose value at a pure tensor `⨂ φ` of linear forms is the
product of the values `φ t (x t)`. -/
noncomputable def tensorEvalEquiv [Finite T] :
    (⨂[k] t, X t) ≃ₗ[k] Module.Dual k (⨂[k] t, Module.Dual k (X t)) :=
  (PiTensorProduct.congr fun t => Module.evalEquiv k (X t)) ≪≫ₗ PiTensorProduct.dualDistribEquiv

/-- The linear form `tensorEvalEquiv (⨂ₜ[k] t, x t)` sends a pure tensor of linear forms `φ t` to
the product of the values `φ t (x t)`. -/
theorem tensorEvalEquiv_tprod [Fintype T] (x : ∀ t, X t) (φ : ∀ t, Module.Dual k (X t)) :
    tensorEvalEquiv (⨂ₜ[k] t, x t) (⨂ₜ[k] t, φ t) = ∏ t, φ t (x t) := by
  simp only [tensorEvalEquiv, LinearEquiv.trans_apply, PiTensorProduct.congr_tprod,
    PiTensorProduct.dualDistribEquiv, Module.evalEquiv_apply]
  exact PiTensorProduct.dualDistrib_apply (fun t => Module.Dual.eval k (X t) (x t)) φ

/-- The pairing of `TensorNetwork.tensorEvalEquiv` with a pure tensor of linear forms is the
value of the product form of Mathlib, `PiTensorProduct.dualDistrib`. -/
theorem tensorEvalEquiv_apply_tprod [Fintype T] (y : ⨂[k] t, X t)
    (φ : ∀ t, Module.Dual k (X t)) :
    tensorEvalEquiv y (⨂ₜ[k] t, φ t) = PiTensorProduct.dualDistrib (⨂ₜ[k] t, φ t) y := by
  have h : (LinearMap.applyₗ (⨂ₜ[k] t, φ t)) ∘ₗ
      (tensorEvalEquiv (k := k) (X := X)).toLinearMap =
        PiTensorProduct.dualDistrib (⨂ₜ[k] t, φ t) := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
    simp [tensorEvalEquiv_tprod]
  exact congrArg (fun f : (⨂[k] t, X t) →ₗ[k] k => f y) h

/-- The endomorphism of the tensor product `⨂ t, X t` whose matrix coefficients between pure
tensors are the values of the form `W`, multilinear in vectors and in linear forms: the linear
form `⨂ φ` takes the value `W x φ` at the image of `⨂ x`. -/
noncomputable def formEnd [Finite T]
    (W : MultilinearMap k X (MultilinearMap k (fun t => Module.Dual k (X t)) k)) :
    Module.End k (⨂[k] t, X t) :=
  (tensorEvalEquiv (k := k) (X := X)).symm.toLinearMap ∘ₗ
    PiTensorProduct.lift
      ((PiTensorProduct.lift (R := k) (s := fun t => Module.Dual k (X t))
        (E := k)).toLinearMap.compMultilinearMap W)

/-- The matrix coefficients of `TensorNetwork.formEnd W` between pure tensors are the values of
`W`. -/
theorem tensorEvalEquiv_formEnd_tprod [Finite T]
    (W : MultilinearMap k X (MultilinearMap k (fun t => Module.Dual k (X t)) k))
    (x : ∀ t, X t) (φ : ∀ t, Module.Dual k (X t)) :
    tensorEvalEquiv (formEnd W (⨂ₜ[k] t, x t)) (⨂ₜ[k] t, φ t) = W x φ := by
  simp [formEnd]

/-- The matrix coefficients of `TensorNetwork.formEnd W` between pure tensors, in terms of the
product form of Mathlib: the product `⨂ φ` of linear forms takes the value `W x φ` at the image
of the pure tensor `⨂ x`. -/
theorem dualDistrib_formEnd_tprod [Fintype T]
    (W : MultilinearMap k X (MultilinearMap k (fun t => Module.Dual k (X t)) k))
    (x : ∀ t, X t) (φ : ∀ t, Module.Dual k (X t)) :
    PiTensorProduct.dualDistrib (⨂ₜ[k] t, φ t) (formEnd W (⨂ₜ[k] t, x t)) = W x φ := by
  rw [← tensorEvalEquiv_apply_tprod, tensorEvalEquiv_formEnd_tprod]

/-- The coordinates of a tensor in the product of bases of the spaces `X t` are its pairings
with the pure tensors of coordinate forms. -/
theorem piTensorProduct_repr_apply {ι : T → Type*} [Fintype T] [DecidableEq T]
    [∀ t, Fintype (ι t)]
    (b : ∀ t, Module.Basis (ι t) k (X t)) (y : ⨂[k] t, X t) (s : ∀ t, ι t) :
    (Basis.piTensorProduct b).repr y s =
      tensorEvalEquiv y (⨂ₜ[k] t, (b t).coord (s t)) := by
  classical
  have h : ((Basis.piTensorProduct b).coord s : (⨂[k] t, X t) →ₗ[k] k) =
      (LinearMap.applyₗ (⨂ₜ[k] t, (b t).coord (s t))) ∘ₗ
        (tensorEvalEquiv (k := k) (X := X)).toLinearMap := by
    refine (Basis.piTensorProduct b).ext fun q => ?_
    simp [tensorEvalEquiv_tprod, Finsupp.single_apply, Fintype.prod_ite_zero, ← funext_iff]
  exact congrArg (fun f : (⨂[k] t, X t) →ₗ[k] k => f y) h

/-- **The trace of the endomorphism with matrix coefficients `W`.**  In a basis of every space
`X t`, the trace of `TensorNetwork.formEnd W` is the sum, over all choices `s` of a basis vector
for every `t`, of the value of `W` at these basis vectors and their coordinate forms. -/
theorem trace_formEnd {ι : T → Type*} [Fintype T] [DecidableEq T] [∀ t, Fintype (ι t)]
    (b : ∀ t, Module.Basis (ι t) k (X t))
    (W : MultilinearMap k X (MultilinearMap k (fun t => Module.Dual k (X t)) k)) :
    LinearMap.trace k (⨂[k] t, X t) (formEnd W) =
      ∑ s : ∀ t, ι t, W (fun t => b t (s t)) (fun t => (b t).coord (s t)) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace k (Basis.piTensorProduct b), Matrix.trace]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, piTensorProduct_repr_apply,
    Basis.piTensorProduct_apply, tensorEvalEquiv_formEnd_tprod]

end TensorNetwork

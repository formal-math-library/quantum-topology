/-
Operators on tensor powers of a representation, and their traces.
-/
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Operators on tensor powers of a representation

An algebra map `η` from `A` to the endomorphisms of a module `V` gives an algebra map from the
tensor power of `A` indexed by `ι` to the endomorphisms of the tensor power of `V`
(`tensorEnd`); a permutation of `ι` moves the factors (`permEnd`).  Conjugation by the move
permutes the factors of the operators (`permEnd_mul_tensorEnd`).
-/

open scoped TensorProduct

noncomputable section

namespace StrandChord

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {V : Type*} [AddCommGroup V]
  [Module R V] {ι : Type*}

/-- The operators on the tensor power of `V` given by the tensor power of `A`, factor by
factor. -/
def tensorEnd (η : A →ₐ[R] Module.End R V) :
    (⨂[R] _ : ι, A) →ₐ[R] Module.End R (⨂[R] _ : ι, V) :=
  PiTensorProduct.liftAlgHom
    ((PiTensorProduct.piTensorHomMap.compMultilinearMap
      (PiTensorProduct.tprod R (s := fun _ : ι => V →ₗ[R] V))).compLinearMap
        fun _ => η.toLinearMap)
    (PiTensorProduct.ext (MultilinearMap.ext fun v => by simp))
    fun x y => PiTensorProduct.ext (MultilinearMap.ext fun v => by simp)

/-- The operator of a pure tensor acts factor by factor on pure tensors. -/
theorem tensorEnd_tprod (η : A →ₐ[R] Module.End R V) (m : ι → A) (v : ι → V) :
    tensorEnd η (PiTensorProduct.tprod R m) (PiTensorProduct.tprod R v) =
      PiTensorProduct.tprod R fun i => η (m i) (v i) := by
  simp [tensorEnd, PiTensorProduct.liftAlgHom]

/-- The move of the factors by a permutation: the factor `i` goes to the place `σ i`. -/
def permEnd : Equiv.Perm ι →* Module.End R (⨂[R] _ : ι, V) where
  toFun σ := (PiTensorProduct.reindex R (fun _ => V) σ).toLinearMap
  map_one' := by
    rw [Equiv.Perm.one_def, PiTensorProduct.reindex_refl]
    rfl
  map_mul' σ τ := PiTensorProduct.ext (MultilinearMap.ext fun v => by
    simp [Equiv.Perm.mul_def, Module.End.mul_apply]
    rfl)

/-- Conjugation by a move permutes the factors of the operators. -/
theorem permEnd_mul_tensorEnd (η : A →ₐ[R] Module.End R V) (σ : Equiv.Perm ι)
    (x : ⨂[R] _ : ι, A) :
    permEnd σ * tensorEnd η x =
      tensorEnd η (PiTensorProduct.reindex R (fun _ => A) σ x) * permEnd (V := V) σ := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r m =>
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    simp [permEnd, Module.End.mul_apply, tensorEnd_tprod]
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]

end StrandChord

end

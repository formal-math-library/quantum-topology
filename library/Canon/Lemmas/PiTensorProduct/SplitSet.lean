/-
A tensor product of a family, split along a set of indices.
-/
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# A tensor product of a family, split along a set of indices

* `PiTensorProduct.splitSet`: the tensor product of a family is that over the indices with a
  property, times that over the other indices.
* `PiTensorProduct.splitSet_map`: a family of maps splits in the same way.
-/

namespace PiTensorProduct

open scoped TensorProduct

variable (R : Type*) {ι : Type*} [CommSemiring R] (V : ι → Type*) [∀ i, AddCommMonoid (V i)]
  [∀ i, Module R (V i)] (s : ι → Prop) [DecidablePred s]

/-- The tensor product of a family as that over the indices with the property `s`, times that over
the other indices. -/
noncomputable def splitSet :
    (⨂[R] i, V i) ≃ₗ[R] (⨂[R] i : {i // s i}, V i) ⊗[R] (⨂[R] i : {i // ¬ s i}, V i) :=
  reindex R V (Equiv.sumCompl s).symm ≪≫ₗ
    (tmulEquivDep R fun x : {i // s i} ⊕ {i // ¬ s i} => V (Equiv.sumCompl s x)).symm

@[simp]
theorem splitSet_tprod (f : ∀ i, V i) :
    splitSet R V s (⨂ₜ[R] i, f i) =
      (⨂ₜ[R] i : {i // s i}, f i) ⊗ₜ[R] (⨂ₜ[R] i : {i // ¬ s i}, f i) := by
  let W (x : {i // s i} ⊕ {i // ¬ s i}) := V (Equiv.sumCompl s x)
  exact (congrArg (tmulEquivDep R W).symm (reindex_tprod (R := R) (Equiv.sumCompl s).symm f)).trans
    (tmulEquivDep_symm_apply R W _)

/-- A family of maps splits along the indices with the property `s`. -/
theorem splitSet_map (f : ∀ i, V i →ₗ[R] V i) (x : ⨂[R] i, V i) :
    splitSet R V s (map f x) =
      TensorProduct.map (map fun i : {i // s i} => f i) (map fun i : {i // ¬ s i} => f i)
        (splitSet R V s x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r x => simp [map_tprod]
  | add x y hx hy => simp [hx, hy]

end PiTensorProduct

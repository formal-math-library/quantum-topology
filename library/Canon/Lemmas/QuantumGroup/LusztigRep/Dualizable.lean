/-
Objects of `Rep_q(G)` that have a dual are finitely generated projective over the ground ring.
-/
import Canon.Lemmas.LinearAlgebra.ZigzagProjective
import Canon.QuantumGroup.LusztigRepTensor
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Dualizable objects of `Rep_q(G)`

An object `X` of the monoidal category `Rep_q(G)` over a commutative ring `k` that has a right
dual `Y` (an exact pairing, with coevaluation `𝟙 ⟶ X ⊗ Y` and evaluation `Y ⊗ X ⟶ 𝟙`) has an
underlying `k`-module that is finitely generated and projective: one zigzag identity, read on
the underlying modules, is a dual basis.  So the objects that can have duals are those of the
subcategory of finitely generated projective modules, and no others.

* `QuantumGroup.LusztigRep.finite_of_exactPairing`,
  `QuantumGroup.LusztigRep.projective_of_exactPairing`.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

namespace QuantumGroup

namespace LusztigRep

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

/-- The zigzag identity of an exact pairing of `X` and `Y` in `Rep_q(G)`, on the underlying
modules. -/
theorem rid_lTensor_evaluation_assoc_coevaluation (X Y : LusztigRep G k q) [ExactPairing X Y]
    (x : X.V) :
    TensorProduct.rid k X.V (LinearMap.lTensor X.V (ε_ X Y).1
      (TensorProduct.assoc k X.V Y.V X.V ((η_ X Y).1 (1 : k) ⊗ₜ[k] x))) = x := by
  have hz := congrArg (fun f : 𝟙_ (LusztigRep G k q) ⊗ X ⟶ X ⊗ 𝟙_ (LusztigRep G k q) =>
    TensorProduct.rid k X.V (f.1 ((1 : k) ⊗ₜ[k] x)))
    (ExactPairing.evaluation_coevaluation' (X := X) (Y := Y))
  refine Eq.trans ?_ (hz.trans ?_)
  · rfl
  · change TensorProduct.rid k X.V ((TensorProduct.rid k X.V).symm
      (TensorProduct.lid k X.V ((1 : k) ⊗ₜ[k] x))) = x
    rw [LinearEquiv.apply_symm_apply, TensorProduct.lid_tmul, one_smul]

/-- An object of `Rep_q(G)` that has a right dual is finitely generated over the ground ring. -/
theorem finite_of_exactPairing (X Y : LusztigRep G k q) [ExactPairing X Y] :
    Module.Finite k X.V :=
  Module.finite_of_zigzag (N := Y.V) (η_ X Y).1 (ε_ X Y).1
    (rid_lTensor_evaluation_assoc_coevaluation X Y)

/-- An object of `Rep_q(G)` that has a right dual is projective over the ground ring. -/
theorem projective_of_exactPairing (X Y : LusztigRep G k q) [ExactPairing X Y] :
    Module.Projective k X.V :=
  Module.projective_of_zigzag (N := Y.V) (η_ X Y).1 (ε_ X Y).1
    (rid_lTensor_evaluation_assoc_coevaluation X Y)

end LusztigRep

end QuantumGroup

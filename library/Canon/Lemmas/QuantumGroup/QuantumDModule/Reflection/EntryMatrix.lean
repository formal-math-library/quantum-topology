import Canon.Lemmas.QuantumGroup.QuantumDModule.RibbonRMatrix
import Canon.QuantumGroup.QuantumDModule.EllipticDouble.Coefficients
import Mathlib.RingTheory.MatrixAlgebra

/-!
# Matrices over an algebra at a basis

An element of `End E ⊗ X` is a matrix of elements of `X` at a basis of `E`.

## Main definitions

* `Hopf.RibbonCompletion.entryMatrix`: the isomorphism with the algebra of matrices.
-/

open TensorProduct

noncomputable section

namespace Hopf.RibbonCompletion

variable {k : Type*} [Field k] {E F : Type*} [AddCommGroup E] [Module k E] [AddCommGroup F]
  [Module k F] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (b : Module.Basis ι k E) (b' : Module.Basis κ k F) (X : Type*) [Ring X] [Algebra k X]

/-- The matrix of the entries of an element of `End E ⊗ X` at a basis. -/
def entryMatrix : Module.End k E ⊗[k] X ≃ₐ[k] Matrix ι ι X :=
  ((Algebra.TensorProduct.congr (LinearMap.toMatrixAlgEquiv b) AlgEquiv.refl).trans
    (Algebra.TensorProduct.comm k _ _)).trans (matrixEquivTensor ι k X).symm

variable {X}

theorem entryMatrix_tmul (f : Module.End k E) (x : X) (i j : ι) :
    entryMatrix b X (f ⊗ₜ[k] x) i j = b.repr (f (b j)) i • x := by
  refine (congrFun (congrFun (matrixEquivTensor_apply_symm ι k X x
    (LinearMap.toMatrixAlgEquiv b f)) i) j).trans ?_
  rw [Matrix.smul_apply, Matrix.map_apply, LinearMap.toMatrixAlgEquiv_apply, smul_eq_mul,
    Algebra.smul_def, Algebra.commutes]

/-- The entries of the matrix are the entries at the coordinates. -/
theorem entryMatrix_apply (s : Module.End k E ⊗[k] X) (i j : ι) :
    entryMatrix b X s i j = entry X (b.coord i ∘ₗ LinearMap.applyₗ (b j)) s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => rw [map_add, map_add, Matrix.add_apply, hp, hq]
  | tmul f x => rw [entryMatrix_tmul]; rfl

/-- The first leg at the basis of the products. -/
theorem entryMatrix_firstLeg (s : Module.End k E ⊗[k] X) (i j : ι × κ) :
    entryMatrix (b.tensorProduct b') X (firstLeg k E F X s) i j =
      if i.2 = j.2 then entryMatrix b X s i.1 j.1 else 0 := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq =>
    rw [map_add, map_add, map_add, Matrix.add_apply, Matrix.add_apply, hp, hq]
    split_ifs <;> simp
  | tmul f x =>
    obtain ⟨i, i'⟩ := i
    rw [firstLeg_tmul, entryMatrix_tmul, entryMatrix_tmul, Module.Basis.tensorProduct_apply',
      LinearMap.rTensor_tmul, Module.Basis.tensorProduct_repr_tmul_apply]
    simp [Finsupp.single_apply, eq_comm]

/-- The second leg at the basis of the products. -/
theorem entryMatrix_secondLeg (s : Module.End k F ⊗[k] X) (i j : ι × κ) :
    entryMatrix (b.tensorProduct b') X (secondLeg k E F X s) i j =
      if i.1 = j.1 then entryMatrix b' X s i.2 j.2 else 0 := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq =>
    rw [map_add, map_add, map_add, Matrix.add_apply, Matrix.add_apply, hp, hq]
    split_ifs <;> simp
  | tmul f x =>
    obtain ⟨i, i'⟩ := i
    rw [secondLeg_tmul, entryMatrix_tmul, entryMatrix_tmul, Module.Basis.tensorProduct_apply',
      LinearMap.lTensor_tmul, Module.Basis.tensorProduct_repr_tmul_apply]
    simp [Finsupp.single_apply, eq_comm]

end Hopf.RibbonCompletion

end

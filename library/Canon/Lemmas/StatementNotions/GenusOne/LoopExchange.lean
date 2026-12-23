/-
The entries of the two loops of a handle can be multiplied in both orders.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.Vacuum.Spanning

/-!
# The exchange of the two loops of a handle

In the moduli algebra the products of entries of the loop `a i` with entries of the loop `b i` are
those of entries of `b i` with entries of `a i`.

## Main result

* `StatementNotions.GenusOne.loopEntries_mul_comm`: the two loops of a handle.
-/

open TensorProduct QuantumGroup ChainFactorization
open ShortProofs.CharacterVariety.Vacuum

noncomputable section

namespace StatementNotions.GenusOne

/-- The exchange of the factors takes a matrix on one factor to the matrix on the other one. -/
theorem map_conj_comm_mul {V W A : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] [Ring A] [Algebra ℂ A] (X : Module.End ℂ W ⊗[ℂ] A) (Y : Module.End ℂ V ⊗[ℂ] A)
    (S : Module.End ℂ (W ⊗[ℂ] V)) :
    Algebra.TensorProduct.map ((TensorProduct.comm ℂ W V).conjAlgEquiv ℂ).toAlgHom (AlgHom.id ℂ A)
        (leftFactor V X * (S ⊗ₜ[ℂ] (1 : A)) * rightFactor W Y) =
      rightFactor V X * ((TensorProduct.comm ℂ W V).conj S ⊗ₜ[ℂ] (1 : A)) * leftFactor W Y := by
  have h1 : Algebra.TensorProduct.map ((TensorProduct.comm ℂ W V).conjAlgEquiv ℂ).toAlgHom
      (AlgHom.id ℂ A) (leftFactor V X) = rightFactor V X := by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul e a => exact congrArg (· ⊗ₜ[ℂ] a) (TensorProduct.ext' fun v w => rfl)
  have h2 : Algebra.TensorProduct.map ((TensorProduct.comm ℂ W V).conjAlgEquiv ℂ).toAlgHom
      (AlgHom.id ℂ A) (rightFactor W Y) = leftFactor W Y := by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul e a => exact congrArg (· ⊗ₜ[ℂ] a) (TensorProduct.ext' fun v w => rfl)
  rw [map_mul, map_mul, h1, h2]
  rfl

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

/-- **In one handle the entries of `b` can be moved to the right of those of `a`.** -/
theorem entrySpan_mul_handle_le (i : Fin g) (V W : FreeLusztigRep G ℂ q) :
    entrySpan (loopMatrix D g (.b i) W) * entrySpan (loopMatrix D g (.a i) V) ≤
      entrySpan (loopMatrix D g (.a i) V) * entrySpan (loopMatrix D g (.b i) W) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have : Module.Finite ℂ W.obj.V := W.property.1
  have key := map_mk_eq (E := Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V))
    fun ξ => ModuliGenerators.Relator.handle (D := D) i V W ξ
  simp only [map_mul, map_mk_const, map_leftFactor, map_rightFactor] at key
  let A := loopMatrix D g (.a i) V
  let B := loopMatrix D g (.b i) W
  let R := rMatrix D V W
  let S : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) := Ring.inverse R
  have h1 : S ⊗ₜ[ℂ] (1 : moduliAlgebra D g) * R ⊗ₜ[ℂ] 1 = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Ring.inverse_mul_cancel _ (isUnit_rMatrix D V W),
      one_mul, Algebra.TensorProduct.one_def]
  have h2 : R ⊗ₜ[ℂ] (1 : moduliAlgebra D g) * S ⊗ₜ[ℂ] 1 = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Ring.mul_inverse_cancel _ (isUnit_rMatrix D V W),
      one_mul, Algebra.TensorProduct.one_def]
  have h3 : rightFactor V.obj.V B * (rMatrixOp D V W ⊗ₜ[ℂ] (1 : moduliAlgebra D g)) *
      leftFactor W.obj.V A = S ⊗ₜ[ℂ] 1 * (leftFactor W.obj.V A * R ⊗ₜ[ℂ] 1 *
        rightFactor V.obj.V B) * S ⊗ₜ[ℂ] 1 := by
    refine Eq.trans ?_ (congrArg (fun X => S ⊗ₜ[ℂ] 1 * X * S ⊗ₜ[ℂ] 1) key).symm
    simp only [mul_assoc, R, h2, mul_one]
    rw [← mul_assoc (S ⊗ₜ[ℂ] (1 : moduliAlgebra D g)), h1, one_mul]
    rfl
  -- the exchange of the factors does not change the entries
  let c := (TensorProduct.comm ℂ W.obj.V V.obj.V).conjAlgEquiv ℂ
  let X := leftFactor V.obj.V B * (rMatrix D W V ⊗ₜ[ℂ] (1 : moduliAlgebra D g)) *
    rightFactor W.obj.V A
  have h4 : entrySpan X ≤
      entrySpan (Algebra.TensorProduct.map c.toAlgHom (AlgHom.id ℂ _) X) := by
    rintro _ ⟨ξ, rfl⟩
    refine ⟨ξ ∘ₗ c.symm.toLinearMap, ?_⟩
    refine (entriesOf_map_left c.toLinearMap _ _).trans (congrArg (entriesOf _) ?_)
    exact LinearMap.ext fun e => congrArg ξ (c.symm_apply_apply e)
  refine (entrySpan_mul_le_rMatrix W V _ _).trans (h4.trans ?_)
  refine (congrArg entrySpan ((map_conj_comm_mul B A (rMatrix D W V)).trans h3)).le.trans ?_
  refine (entrySpan_mul_const_le _ _).trans ((entrySpan_const_mul_le _ _).trans ?_)
  refine (entrySpan_mul_le _ _).trans (mul_le_mul' ?_ (entrySpan_rightFactor_le _))
  exact (entrySpan_mul_const_le _ _).trans (entrySpan_leftFactor_le _)

/-- **The products of the entries of the two loops of a handle** are the same in both orders. -/
theorem loopEntries_mul_comm (i : Fin g) : loopEntries D g (.a i) * loopEntries D g (.b i) =
    loopEntries D g (.b i) * loopEntries D g (.a i) := by
  refine le_antisymm ?_ ?_ <;>
    simp only [loopEntries, Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff] <;> intro V W
  · exact (entrySpan_handle_le i _ _).trans (le_iSup₂_of_le W V le_rfl)
  · exact (entrySpan_mul_handle_le i _ _).trans (le_iSup₂_of_le W V le_rfl)

end StatementNotions.GenusOne

end

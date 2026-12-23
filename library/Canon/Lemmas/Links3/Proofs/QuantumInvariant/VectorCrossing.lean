/-
The crossing of two vector modules of type `A_n` in the proofs as Jimbo's R-matrix.
-/
import Canon.Lemmas.Hecke.GenericSemisimple
import Canon.Lemmas.Links3.QuantumGroup.WordCoordinates
import Canon.Lemmas.QuantumInvariant.TypeACabling.VectorCharacter
import Canon.Published.Hecke.TensorSpace

/-!
# The crossing of two vector modules

The proofs about the quantum invariants of type `A_n` write the braiding of the vector module as a
matrix `vectorCrossing t`, in a variable `t` with `t ^ (n + 1) = q`, and let the Hecke algebra act
on words of letters by it.  In the basis of `K ^ (n + 1)` numbered backwards, `t` times this matrix
is Jimbo's R-matrix at `q`, and the action on words is Jimbo's representation on tensor powers.

## Main results

* `Published3.Links.VectorCrossing.toMatrix_jimboRMatrix`: the matrix is Jimbo's R-matrix.
* `Published3.Links.VectorCrossing.vectorAct_eq`: the action is Jimbo's representation.
-/

open HeckeAlgebraB QuantumInvariant Published3.WordCoordinates
open Published.Hecke (tensorRep)
open scoped TensorProduct

namespace Published3.Links.VectorCrossing

variable {K : Type*} [Field K] {n : ℕ} (t : Kˣ)

/-- The standard basis of `K ^ (n + 1)`, numbered backwards. -/
noncomputable def reversedBasis (K : Type*) [Field K] (n : ℕ) :
    Module.Basis (Fin (n + 1)) K (Fin (n + 1) → K) :=
  (Pi.basisFun K (Fin (n + 1))).reindex Fin.revPerm

/-- **The crossing of two vector modules is Jimbo's R-matrix.**  In the basis numbered backwards the
matrix of Jimbo's R-matrix at `q = t ^ (n + 1)` is `t` times the crossing in the variable `t`. -/
theorem toMatrix_jimboRMatrix :
    LinearMap.toMatrix ((reversedBasis K n).tensorProduct (reversedBasis K n))
        ((reversedBasis K n).tensorProduct (reversedBasis K n))
        (QuantumGroup.jimboRMatrix (t ^ (n + 1)) (n + 1)) =
      (t : K) • vectorCrossing t := by
  have hb (a b : Fin (n + 1)) (p : Fin (n + 1) × Fin (n + 1)) :
      ((reversedBasis K n).tensorProduct (reversedBasis K n)).repr
        (Pi.basisFun K (Fin (n + 1)) a.rev ⊗ₜ[K] Pi.basisFun K (Fin (n + 1)) b.rev) p =
          if p = (a, b) then 1 else 0 := by
    have h : Pi.basisFun K (Fin (n + 1)) a.rev ⊗ₜ[K] Pi.basisFun K (Fin (n + 1)) b.rev =
        (reversedBasis K n).tensorProduct (reversedBasis K n) (a, b) := by
      simp [reversedBasis]
    rw [h, Module.Basis.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  ext ⟨c, d⟩ ⟨a, b⟩
  have h : (reversedBasis K n).tensorProduct (reversedBasis K n) (a, b) =
      Pi.basisFun K (Fin (n + 1)) a.rev ⊗ₜ[K] Pi.basisFun K (Fin (n + 1)) b.rev := by
    simp [reversedBasis]
  rw [LinearMap.toMatrix_apply, h, jimboRMatrix_basis, Matrix.smul_apply, vectorCrossing,
    Matrix.of_apply]
  rcases lt_trichotomy a b with hab | rfl | hab
  · rw [if_neg (Fin.rev_injective.ne hab.ne), if_pos (Fin.rev_lt_rev.2 hab), map_add,
      Finsupp.add_apply, map_smul, Finsupp.smul_apply, hb, hb]
    simp only [Prod.mk.injEq, smul_eq_mul]
    split_ifs <;> first | (exfalso; omega) | simp [mul_sub]
  · rw [if_pos rfl, map_smul, Finsupp.smul_apply, hb]
    simp only [Prod.mk.injEq, smul_eq_mul]
    split_ifs <;> first | (exfalso; omega) | simp [pow_succ']
  · rw [if_neg (Fin.rev_injective.ne hab.ne'), if_neg (Fin.rev_lt_rev.not.2 hab.not_gt), add_zero,
      hb]
    simp only [Prod.mk.injEq, smul_eq_mul]
    split_ifs <;> first | (exfalso; omega) | simp

/-- The basis of the tensor power that consists of the words in the basis of `K ^ (n + 1)` numbered
backwards. -/
noncomputable def reversedWords (K : Type*) [Field K] (n m : ℕ) :
    Module.Basis (Fin m → Fin (n + 1)) K (⨂[K]^m (Fin (n + 1) → K)) :=
  (wordBasis K (n + 1) m).reindex (Equiv.arrowCongr (Equiv.refl _) Fin.revPerm)

/-- In the words numbered backwards, Jimbo's R-matrix at two neighbouring factors is `t` times the
crossing at these places. -/
theorem toMatrix_adjacentOperator {m : ℕ} (i : Fin (m - 1)) :
    LinearMap.toMatrix (reversedWords K n m) (reversedWords K n m)
        (TensorPower.adjacentOperator K (Fin (n + 1) → K) m i
          (QuantumGroup.jimboRMatrix (t ^ (n + 1)) (n + 1))) =
      (t : K) • IsLinkValue.siteOp i (vectorCrossing t) := by
  classical
  ext f g
  have h := congrFun (Matrix.mulVec_single_one (IsLinkValue.siteOp i (vectorCrossing t)) g) f
  rw [siteOp_vectorCrossing_mulVec] at h
  rw [LinearMap.toMatrix_apply, Matrix.smul_apply]
  change _ = (t : K) • (IsLinkValue.siteOp i (vectorCrossing t)).col g f
  have hrev (w : Fin m → Fin (n + 1)) :
      (Equiv.arrowCongr (Equiv.refl (Fin m)) Fin.revPerm).symm w = Fin.rev ∘ w := rfl
  have hrepr (w : Fin m → Fin (n + 1)) :
      (wordBasis K (n + 1) m).repr (wordBasis K (n + 1) m (Fin.rev ∘ g)) (Fin.rev ∘ w) =
        Pi.single (M := fun _ => K) g 1 w := by
    rw [Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
    exact if_congr ((Fin.rev_injective.comp_left.eq_iff).trans eq_comm) rfl rfl
  rw [← h, reversedWords, Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply, hrev, hrev,
    repr_adjacentOperator, Function.comp_assoc, hrepr, hrepr]
  change (if (f (leftPlace i)).rev = (f (rightPlace i)).rev then _ else _ +
    if (f (rightPlace i)).rev < (f (leftPlace i)).rev then _ else _) = _
  have ht : (t : K) ≠ 0 := t.ne_zero
  rcases lt_trichotomy (f (leftPlace i)) (f (rightPlace i)) with h' | h' | h'
  · rw [if_neg (Fin.rev_injective.ne h'.ne), if_pos (Fin.rev_lt_rev.2 h'), if_neg h'.ne, if_pos h',
      if_neg h'.ne, smul_eq_mul, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ ht,
      one_mul, one_mul, add_comm, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    rfl
  · rw [if_pos (congrArg Fin.rev h'), if_pos h', if_pos h', smul_eq_mul, add_zero, ← mul_assoc,
      ← pow_succ', Units.val_pow_eq_pow_val]
  · rw [if_neg (Fin.rev_injective.ne h'.ne'), if_neg (Fin.rev_lt_rev.not.2 h'.not_gt),
      if_neg h'.ne', if_neg h'.not_gt, if_neg h'.ne', smul_eq_mul, zero_mul, zero_add, ← mul_assoc,
      mul_inv_cancel₀ ht, one_mul, add_zero]
    rfl

/-- **The action of the Hecke algebra on words is Jimbo's representation.**  The generators of the
Hecke algebra of the proofs are `q = t ^ (n + 1)` times those of the Hecke algebra of Jimbo's
representation.  With this change of generators it acts on words, numbered backwards, by that
representation. -/
theorem vectorAct_eq (hybe : IsLinkValue.siteOp (n := 3) 0 (vectorCrossing t (n := n)) *
      IsLinkValue.siteOp (n := 3) 1 (vectorCrossing t) *
      IsLinkValue.siteOp (n := 3) 0 (vectorCrossing t) =
    IsLinkValue.siteOp (n := 3) 1 (vectorCrossing t) *
      IsLinkValue.siteOp (n := 3) 0 (vectorCrossing t) *
      IsLinkValue.siteOp (n := 3) 1 (vectorCrossing t)) (m : ℕ) :
    ∃ e : HeckeAlgebraB K (((t ^ (n + 1) : Kˣ) : K) - (((t ^ (n + 1))⁻¹ : Kˣ) : K)) 1 m ≃ₐ[K]
        HeckeAlgebraB K (((hS t n * hS t n : Kˣ) : K) - 1) ((hS t n * hS t n : Kˣ) : K) m,
      (∀ i, e (T _ _ i) = (((t ^ (n + 1))⁻¹ : Kˣ) : K) • T _ _ i) ∧
      ∀ u, vectorAct t hybe m (e u) =
        LinearMap.toMatrix (reversedWords K n m) (reversedWords K n m)
          (tensorRep (t ^ (n + 1)) (n + 1) m u) := by
  let q := t ^ (n + 1)
  let e := (rescale m q ((q : K) - ((q⁻¹ : Kˣ) : K)) 1).trans
    (congrParam m (show _ = ((q * q : Kˣ) : K) - 1 by rw [mul_sub, Units.mul_inv, Units.val_mul])
      (show _ = ((q * q : Kˣ) : K) by rw [mul_one, sq, Units.val_mul]))
  have he (i) : e (T _ _ i) = (((t ^ (n + 1))⁻¹ : Kˣ) : K) • T _ _ i := by
    refine (congrArg (congrParam m _ _) (rescaleHom_T m _ _ _ i)).trans ?_
    rw [map_smul, congrParam_apply_T]
  refine ⟨e, he, fun u => ?_⟩
  have h : (vectorAct t hybe m).comp e.toAlgHom =
      (LinearMap.toMatrixAlgEquiv (reversedWords K n m)).toAlgHom.comp
        (tensorRep (t ^ (n + 1)) (n + 1) m) := algHom_ext _ _ fun i => by
    refine (congrArg (vectorAct t hybe m) (he i)).trans ?_
    refine Eq.trans ?_ (congrArg (LinearMap.toMatrix (reversedWords K n m) (reversedWords K n m))
      (lift_T _ _ _ _ _ _ i)).symm
    rw [map_smul, vectorAct, heckeAct_T, toMatrix_adjacentOperator, smul_smul, ← Units.val_mul, hX,
      hS, inv_inv, mul_comm t, inv_mul_cancel_left]
  exact DFunLike.congr_fun h u

end Published3.Links.VectorCrossing

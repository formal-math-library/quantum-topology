import Canon.Lemmas.Links3.Proofs.QuantumGroup.LatticeEquiv
import Canon.Lemmas.Links3.QuantumGroup.BarComultiplication
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RMatrix.TensorFamily
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The comultiplication with the Cartan factors inverted

The proofs about R-matrices carry the comultiplication of a quantum group at `q⁻¹` to the parameter
`q`, followed by two representations. For every root datum this is the official conjugate
comultiplication `Published3.QuantumGroup.barComul`.

## Main results

* `Published3.Links.BarComultiplication.barEquiv_quantumGroupEquiv`: the map to the quantum group at
  the inverse parameter.
* `Published3.Links.BarComultiplication.twistedComulPair_eq`: the comultiplication.
* `Published3.Links.BarComultiplication.tensorPi_eq`: the tensor product of two matrix
  representations.
-/

noncomputable section

namespace Published3.Links.BarComultiplication

open Published3.Links.RootDatum Published3.QuantumGroup

open scoped TensorProduct

section General

variable {I X : Type*} [AddCommGroup X] {D : Canon.CartanDatum I} (R : Canon.RootDatum D X)
  {k : Type*} [Field k] (q : kˣ)

/-- **The bar involution.** The map of the proofs to the quantum group at the inverse parameter is
the official bar involution as a linear map. -/
theorem barEquiv_quantumGroupEquiv (x : Canon.QuantumGroup R q) :
    barEquiv k q (latticeDatum R) (quantumGroupEquiv R q x) =
      quantumGroupEquiv R q⁻¹ (Canon.QuantumGroup.invParameter R q q⁻¹ rfl x) := by
  refine DFunLike.congr_fun (f := (barEquiv k q (latticeDatum R)).toAlgHom.comp
      (quantumGroupEquiv R q).toAlgHom)
    (g := (quantumGroupEquiv R q⁻¹).toAlgHom.comp (Canon.QuantumGroup.invParameter R q q⁻¹ rfl))
    (Canon.QuantumGroup.algHom_ext (fun i => ?_) (fun i => ?_) fun γ => ?_) x <;> simp

variable {A : Type*} [Ring A] [Algebra k A] {R q} (π π' : Canon.QuantumGroup R q →ₐ[k] A)
  (hc : ∀ x y, Commute (π x) (π' y))

/-- **The conjugate comultiplication.** The comultiplication of the proofs is the official one,
followed by two representations with commuting images. -/
theorem twistedComulPair_eq (x : Canon.QuantumGroup R q) :
    Canon.QuantumGroup.twistedComulPair π π' hc x =
      Algebra.TensorProduct.lift (π.comp (quantumGroupEquiv R q).symm.toAlgHom)
        (π'.comp (quantumGroupEquiv R q).symm.toAlgHom) (fun _ _ => hc _ _)
        (barComul k q (latticeDatum R) (quantumGroupEquiv R q x)) := by
  have hE (i : I) : (quantumGroupEquiv R q).symm (QuantumGroup.Uq.E k q (latticeDatum R) i) =
      Canon.QuantumGroup.E i := (AlgEquiv.symm_apply_eq _).2 (quantumGroupEquiv_E R q i).symm
  have hF (i : I) : (quantumGroupEquiv R q).symm (QuantumGroup.Uq.F k q (latticeDatum R) i) =
      Canon.QuantumGroup.F i := (AlgEquiv.symm_apply_eq _).2 (quantumGroupEquiv_F R q i).symm
  have hK (γ : X) : (quantumGroupEquiv R q).symm (QuantumGroup.Uq.K k q (latticeDatum R) γ) =
      Canon.QuantumGroup.K γ := (AlgEquiv.symm_apply_eq _).2 (quantumGroupEquiv_K R q γ).symm
  generalize hL : Algebra.TensorProduct.lift (π.comp (quantumGroupEquiv R q).symm.toAlgHom)
    (π'.comp (quantumGroupEquiv R q).symm.toAlgHom) (fun _ _ => hc _ _) = L
  have key (a b : QuantumGroup.Uq k q (latticeDatum R)) : L (a ⊗ₜ[k] b) =
      π ((quantumGroupEquiv R q).symm a) * π' ((quantumGroupEquiv R q).symm b) :=
    hL ▸ Algebra.TensorProduct.lift_tmul _ _ _ a b
  refine DFunLike.congr_fun
    (g := L.comp ((barComul k q (latticeDatum R)).comp (quantumGroupEquiv R q).toAlgHom))
    (Canon.QuantumGroup.algHom_ext (fun i => ?_) (fun i => ?_) fun γ => ?_) x
  · refine Eq.trans ?_ (congrArg L ((congrArg _ (quantumGroupEquiv_E R q i)).trans
      (barComul_E i))).symm
    rw [map_add, key, key, hE, latticeDatum_root, hK]
    simp
  · refine Eq.trans ?_ (congrArg L ((congrArg _ (quantumGroupEquiv_F R q i)).trans
      (barComul_F i))).symm
    rw [map_add, key, key, hF, latticeDatum_root, hK]
    simp [Canon.QuantumGroup.Ki_eq]
  · refine Eq.trans ?_ (congrArg L ((congrArg _ (quantumGroupEquiv_K R q γ)).trans
      (barComul_K γ))).symm
    rw [key, hK]
    simp

end General

section Matrices

open Canon.FormalQuantumGroup

variable {I k Λ : Type*} [Field k] {D : Canon.CartanDatum I} {q : (LaurentSeries k)ˣ}
  {size : Λ → ℕ}

/-- The pairs of indices of two members, as indices of their tensor product. -/
def pairIndex (size : Λ → ℕ) (l : Fin 2 → Λ) :
    Fin (size (l 0)) × Fin (size (l 1)) ≃ Fin (Fintype.card (∀ i, Fin (size (l i)))) :=
  (piFinTwoEquiv fun i => Fin (size (l i))).symm.trans (Fintype.equivFin _)

/-- An entry of a Kronecker product of two matrices, written with matrices placed in the legs. -/
private theorem legMatrix_mul_apply {K : Type*} [CommRing K] {m : Fin 2 → Type*}
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (M : Matrix (m 0) (m 0) K)
    (N : Matrix (m 1) (m 1) K) (x y : ∀ i, m i) :
    (Canon.legMatrix K m 0 M * Canon.legMatrix K m 1 N) x y = M (x 0) (y 0) * N (x 1) (y 1) := by
  rw [Canon.legMatrix, Canon.legMatrix, AlgHom.comp_apply, AlgHom.comp_apply, ← map_mul,
    PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod, Canon.piKronecker_tprod, Fin.prod_univ_two]
  simp

/-- **Tensor products of matrix representations.** The tensor product of two members of a family of
matrix representations is formed with the official conjugate comultiplication and the Kronecker
product of matrices. -/
theorem tensorPi_eq (π : ∀ l, Canon.QuantumGroup D.rootLattice q →ₐ[LaurentSeries k]
      Matrix (Fin (size l)) (Fin (size l)) (LaurentSeries k)) (l : Fin 2 → Λ)
    (x : Canon.QuantumGroup D.rootLattice q) :
    tensorPi π l x = Matrix.reindex (pairIndex size l) (pairIndex size l)
      (TensorProduct.lift (Matrix.kroneckerBilinear.compl₁₂
          ((π (l 0)).comp (quantumGroupEquiv D.rootLattice q).symm.toAlgHom).toLinearMap
          ((π (l 1)).comp (quantumGroupEquiv D.rootLattice q).symm.toAlgHom).toLinearMap)
        (barComul (LaurentSeries k) q (latticeDatum D.rootLattice)
          (quantumGroupEquiv D.rootLattice q x))) := by
  have key (z : QuantumGroup.Uq (LaurentSeries k) q (latticeDatum D.rootLattice) ⊗[LaurentSeries k]
      QuantumGroup.Uq (LaurentSeries k) q (latticeDatum D.rootLattice)) :
      Matrix.reindexAlgEquiv (LaurentSeries k) (LaurentSeries k) (Fintype.equivFin _)
        (Algebra.TensorProduct.lift
          ((legPi π l 0).comp (quantumGroupEquiv D.rootLattice q).symm.toAlgHom)
          ((legPi π l 1).comp (quantumGroupEquiv D.rootLattice q).symm.toAlgHom)
          (fun _ _ => commute_legPi π l (show (0 : Fin 2) ≠ 1 by decide) _ _) z) =
      Matrix.reindex (pairIndex size l) (pairIndex size l)
        (TensorProduct.lift (Matrix.kroneckerBilinear.compl₁₂
          ((π (l 0)).comp (quantumGroupEquiv D.rootLattice q).symm.toAlgHom).toLinearMap
          ((π (l 1)).comp (quantumGroupEquiv D.rootLattice q).symm.toAlgHom).toLinearMap) z) := by
    induction z with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, map_add, map_add, ha, hb]
      rfl
    | tmul a b =>
      refine Matrix.ext fun i j => ?_
      obtain ⟨i, rfl⟩ := (Fintype.equivFin _).surjective i
      obtain ⟨j, rfl⟩ := (Fintype.equivFin _).surjective j
      have hl := Algebra.TensorProduct.lift_tmul
        ((legPi π l 0).comp (quantumGroupEquiv D.rootLattice q).symm.toAlgHom)
        ((legPi π l 1).comp (quantumGroupEquiv D.rootLattice q).symm.toAlgHom)
        (fun _ _ => commute_legPi π l (show (0 : Fin 2) ≠ 1 by decide) _ _) a b
      have hi (i : ∀ p, Fin (size (l p))) :
          (pairIndex size l).symm (Fintype.equivFin _ i) = (i 0, i 1) := by
        simp [pairIndex, piFinTwoEquiv]
      rw [hl, TensorProduct.lift.tmul, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.submatrix_apply, hi, hi,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      refine (legMatrix_mul_apply _ _ i j).trans ?_
      rfl
  exact (congrArg _ (twistedComulPair_eq _ _ _ x)).trans (key _)

end Matrices

end Published3.Links.BarComultiplication

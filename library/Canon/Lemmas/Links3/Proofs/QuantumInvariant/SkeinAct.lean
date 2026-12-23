import Canon.Lemmas.QuantumInvariant.TypeACabling.WordTrace
import Canon.Published3.YangBaxter.HeckeRepresentation
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# The skein algebra of braids acting on words

For an invertible matrix `c` on the words of two letters that satisfies the Yang–Baxter equation
and a quadratic relation, the proofs about cables of type `A` let the skein algebra of braids act
on the rows of a matrix with one column for every word (`QuantumInvariant.skeinAct`).  The matrix
`c`, acting on rows, is an R-matrix on a vector space with a basis of letters, and the action is the
official representation for this R-matrix.

## Main definitions

* `Published3.Links.SkeinAct.rowOperator c hc`: the matrix `c` as an R-matrix.
* `Published3.Links.SkeinAct.rowAction`: matrices acting on the rows of words, as an isomorphism of
  algebras.

## Main results

* `Published3.Links.SkeinAct.skeinRepresentation_eq_skeinAct`
-/

open QuantumInvariant QuantumInvariant.IsLinkValue MulOpposite
open scoped TensorProduct

noncomputable section

namespace Published3.Links.SkeinAct

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The basis of pairs of letters. -/
abbrev pairBasis : Module.Basis (ι × ι) K ((ι → K) ⊗[K] (ι → K)) :=
  (Pi.basisFun K ι).tensorProduct (Pi.basisFun K ι)

/-- Matrices acting on the rows of words of two letters, as an isomorphism of algebras. -/
def pairOperator :
    (Matrix (ι × ι) (ι × ι) K)ᵐᵒᵖ ≃ₐ[K] Module.End K ((ι → K) ⊗[K] (ι → K)) :=
  (Matrix.transposeAlgEquiv (ι × ι) K K).symm.trans (Matrix.toLinAlgEquiv pairBasis)

/-- A pair of letters goes to the combination of pairs in its row. -/
theorem pairOperator_tmul (X : Matrix (ι × ι) (ι × ι) K) (i j : ι) :
    pairOperator (op X) (Pi.single i 1 ⊗ₜ[K] Pi.single j 1) =
      ∑ p : ι × ι, X (i, j) p • ((Pi.single p.1 1 : ι → K) ⊗ₜ[K] (Pi.single p.2 1 : ι → K)) := by
  have h := Matrix.toLin_self pairBasis pairBasis X.transpose (i, j)
  simp only [Module.Basis.tensorProduct_apply', Pi.basisFun_apply, Matrix.transpose_apply] at h
  exact h

/-- An invertible matrix on the words of two letters as an R-matrix: it acts on rows. -/
def rowOperator (c : Matrix (ι × ι) (ι × ι) K) (hc : IsUnit c.det) :
    (ι → K) ⊗[K] (ι → K) ≃ₗ[K] (ι → K) ⊗[K] (ι → K) :=
  LinearEquiv.ofLinearMap (pairOperator (op c)) (pairOperator (op c⁻¹))
    (by rw [← Module.End.mul_eq_comp, ← map_mul, ← op_mul, Matrix.nonsing_inv_mul c hc, op_one,
      map_one, Module.End.one_eq_id])
    (by rw [← Module.End.mul_eq_comp, ← map_mul, ← op_mul, Matrix.mul_nonsing_inv c hc, op_one,
      map_one, Module.End.one_eq_id])

/-- The R-matrix of `c` as an endomorphism. -/
theorem rowOperator_toLinearMap (c : Matrix (ι × ι) (ι × ι) K) (hc : IsUnit c.det) :
    (rowOperator c hc).toLinearMap = pairOperator (op c) :=
  LinearMap.ext fun _ => rfl

/-- The R-matrix of `c` sends a pair of letters to the combination of pairs in the row of `c`. -/
theorem rowOperator_tmul (c : Matrix (ι × ι) (ι × ι) K) (hc : IsUnit c.det) (i j : ι) :
    rowOperator c hc (Pi.single i 1 ⊗ₜ[K] Pi.single j 1) =
      ∑ p : ι × ι, c (i, j) p • ((Pi.single p.1 1 : ι → K) ⊗ₜ[K] (Pi.single p.2 1 : ι → K)) :=
  pairOperator_tmul c i j

/-- Matrices acting on the rows of words, as an isomorphism of algebras. -/
def rowAction (n : ℕ) :
    (Matrix (Fin n → ι) (Fin n → ι) K)ᵐᵒᵖ ≃ₐ[K] Module.End K (⨂[K]^n (ι → K)) :=
  (Matrix.transposeAlgEquiv (Fin n → ι) K K).symm.trans
    (Matrix.toLinAlgEquiv (Basis.piTensorProduct fun _ : Fin n => Pi.basisFun K ι))

/-- A word goes to the combination of words in its row. -/
theorem rowAction_tprod {n : ℕ} (M : Matrix (Fin n → ι) (Fin n → ι) K) (g : Fin n → ι) :
    rowAction n (op M) (PiTensorProduct.tprod K fun j => Pi.single (g j) 1) =
      ∑ f, M g f • PiTensorProduct.tprod K fun j => (Pi.single (f j) 1 : ι → K) := by
  have h := Matrix.toLin_self (Basis.piTensorProduct fun _ : Fin n => Pi.basisFun K ι)
    (Basis.piTensorProduct fun _ : Fin n => Pi.basisFun K ι) M.transpose g
  simp only [Basis.piTensorProduct_apply, Pi.basisFun_apply, Matrix.transpose_apply] at h
  exact h

/-- A matrix on two neighbouring letters acts on the rows as its operator on two neighbouring
factors. -/
theorem rowAction_siteOp {n : ℕ} (i : Fin (n - 1)) (X : Matrix (ι × ι) (ι × ι) K) :
    rowAction n (op (siteOp i X)) =
      TensorPower.adjacentOperator K (ι → K) n i (pairOperator (op X)) := by
  have hi : i.val + 1 < n := Nat.add_lt_of_lt_sub i.isLt
  let a : Fin n := ⟨i.val, Nat.lt_of_succ_lt hi⟩
  let b : Fin n := ⟨i.val + 1, hi⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  refine (Basis.piTensorProduct fun _ : Fin n => Pi.basisFun K ι).ext fun g => ?_
  simp only [Basis.piTensorProduct_apply, Pi.basisFun_apply]
  rw [rowAction_tprod, TensorPower.adjacentOperator_tprod i hab rfl rfl, pairOperator_tmul]
  simp only [map_sum, map_smul, TensorPower.insertTwo_tmul]
  refine (Fintype.sum_of_injective
    (fun p : ι × ι => Function.update (Function.update g a p.1) b p.2) ?_ _ _ ?_ ?_).symm
  · intro p q h
    have h1 := congrFun h a
    have h2 := congrFun h b
    simp only [Function.update_of_ne hab, Function.update_self] at h1 h2
    exact Prod.ext h1 h2
  · intro f hf
    rw [siteOp, Matrix.of_apply, if_neg, zero_smul]
    intro h
    refine hf ⟨(f a, f b), funext fun j => ?_⟩
    by_cases hb : j = b
    · simp [hb]
    by_cases ha : j = a
    · simp [ha, hab]
    · simp only [Function.update_of_ne hb, Function.update_of_ne ha]
      exact h j (fun h => ha (Fin.ext h)) fun h => hb (Fin.ext h)
  · intro p
    have hX : siteOp i X g (Function.update (Function.update g a p.1) b p.2) = X (g a, g b) p := by
      rw [siteOp, Matrix.of_apply, if_pos]
      · change X (g a, g b) (Function.update (Function.update g a p.1) b p.2 a,
          Function.update (Function.update g a p.1) b p.2 b) = _
        simp [hab]
      · intro j h1 h2
        have ha : j ≠ a := fun h => h1 (congrArg Fin.val h)
        have hb : j ≠ b := fun h => h2 (congrArg Fin.val h)
        simp [ha, hb]
    rw [hX]
    congr 2
    funext j
    simp only [Function.update_apply]
    split_ifs <;> rfl

/-- Words of three letters as triples. -/
private def tripleEquiv : ι × ι × ι ≃ (Fin 3 → ι) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun f := (f 0, f 1, f 2)
  left_inv _ := rfl
  right_inv f := by
    funext j
    fin_cases j <;> rfl

/-- The third tensor power as a triple tensor product. -/
private def tripleIso : (ι → K) ⊗[K] ((ι → K) ⊗[K] (ι → K)) ≃ₗ[K] ⨂[K]^3 (ι → K) :=
  ((Pi.basisFun K ι).tensorProduct pairBasis).equiv
    (Basis.piTensorProduct fun _ : Fin 3 => Pi.basisFun K ι) tripleEquiv

private theorem tripleIso_tmul (i j k : ι) :
    tripleIso (Pi.single i 1 ⊗ₜ[K] (Pi.single j 1 ⊗ₜ[K] Pi.single k 1)) =
      PiTensorProduct.tprod K fun l => (Pi.single (![i, j, k] l) 1 : ι → K) := by
  have h := ((Pi.basisFun K ι).tensorProduct (pairBasis (K := K))).equiv_apply (i, j, k)
    (Basis.piTensorProduct fun _ : Fin 3 => Pi.basisFun K ι) tripleEquiv
  simp only [Module.Basis.tensorProduct_apply', Pi.basisFun_apply, Basis.piTensorProduct_apply] at h
  exact h

private theorem tripleIso_rTensor (X : Matrix (ι × ι) (ι × ι) K) :
    tripleIso.toLinearMap ∘ₗ (TensorProduct.assoc K (ι → K) (ι → K) (ι → K)).conj
      ((pairOperator (op X)).rTensor (ι → K)) =
        rowAction 3 (op (siteOp 0 X)) ∘ₗ tripleIso.toLinearMap := by
  refine ((Pi.basisFun K ι).tensorProduct (pairBasis (K := K))).ext fun p => ?_
  obtain ⟨i, j, k⟩ := p
  rw [rowAction_siteOp]
  simp only [Module.Basis.tensorProduct_apply', Pi.basisFun_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.conj_apply, TensorProduct.assoc_symm_tmul,
    LinearMap.rTensor_tmul, pairOperator_tmul, TensorProduct.sum_tmul, ← TensorProduct.smul_tmul',
    map_sum, map_smul, TensorProduct.assoc_tmul, tripleIso_tmul]
  rw [TensorPower.adjacentOperator_tprod (a := 0) (b := 1) 0 (by decide) rfl rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one, pairOperator_tmul]
  simp only [map_sum, map_smul, TensorPower.insertTwo_tmul]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 2
  funext l
  fin_cases l <;> simp

private theorem tripleIso_lTensor (X : Matrix (ι × ι) (ι × ι) K) :
    tripleIso.toLinearMap ∘ₗ (pairOperator (op X)).lTensor (ι → K) =
      rowAction 3 (op (siteOp 1 X)) ∘ₗ tripleIso.toLinearMap := by
  refine ((Pi.basisFun K ι).tensorProduct (pairBasis (K := K))).ext fun p => ?_
  obtain ⟨i, j, k⟩ := p
  rw [rowAction_siteOp]
  simp only [Module.Basis.tensorProduct_apply', Pi.basisFun_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearMap.lTensor_tmul, pairOperator_tmul, TensorProduct.tmul_sum,
    TensorProduct.tmul_smul, map_sum, map_smul, tripleIso_tmul]
  rw [TensorPower.adjacentOperator_tprod (a := 1) (b := 2) 1 (by decide) rfl rfl,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  change _ = TensorPower.insertTwo _ _ (pairOperator (op X) (Pi.single j 1 ⊗ₜ[K] Pi.single k 1))
  rw [pairOperator_tmul]
  simp only [map_sum, map_smul, TensorPower.insertTwo_tmul]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 2
  funext l
  fin_cases l <;> simp

variable (c : Matrix (ι × ι) (ι × ι) K) (hc : IsUnit c.det)
  (hybe : siteOp (n := 3) 0 c * siteOp (n := 3) 1 c * siteOp (n := 3) 0 c =
    siteOp (n := 3) 1 c * siteOp (n := 3) 0 c * siteOp (n := 3) 1 c)
  {x s : Kˣ} (hquad : (x : K)⁻¹ • c - (x : K) • c⁻¹ = ((s : K) - (s : K)⁻¹) • 1)

include hybe in
/-- The R-matrix of `c` satisfies the Yang–Baxter equation. -/
theorem rowOperator_yangBaxter :
    (TensorProduct.assoc K (ι → K) (ι → K) (ι → K)).conj
          ((rowOperator c hc).toLinearMap.rTensor (ι → K)) *
        (rowOperator c hc).toLinearMap.lTensor (ι → K) *
        (TensorProduct.assoc K (ι → K) (ι → K) (ι → K)).conj
          ((rowOperator c hc).toLinearMap.rTensor (ι → K)) =
      (rowOperator c hc).toLinearMap.lTensor (ι → K) *
        (TensorProduct.assoc K (ι → K) (ι → K) (ι → K)).conj
          ((rowOperator c hc).toLinearMap.rTensor (ι → K)) *
        (rowOperator c hc).toLinearMap.lTensor (ι → K) := by
  rw [rowOperator_toLinearMap]
  set A := (TensorProduct.assoc K (ι → K) (ι → K) (ι → K)).conj
    ((pairOperator (op c)).rTensor (ι → K))
  set B := (pairOperator (op c)).lTensor (ι → K)
  have hA : ∀ z, tripleIso (A z) = rowAction 3 (op (siteOp 0 c)) (tripleIso z) := fun z =>
    LinearMap.congr_fun (tripleIso_rTensor c) z
  have hB : ∀ z, tripleIso (B z) = rowAction 3 (op (siteOp 1 c)) (tripleIso z) := fun z =>
    LinearMap.congr_fun (tripleIso_lTensor c) z
  have h := congrArg (rowAction 3) (congrArg op hybe)
  rw [op_mul, op_mul, op_mul, op_mul, map_mul, map_mul, map_mul, map_mul] at h
  generalize rowAction 3 (op (siteOp 0 c)) = P at hA h
  generalize rowAction 3 (op (siteOp 1 c)) = Q at hB h
  refine LinearMap.ext fun z => tripleIso.injective ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply,
    hA, hB, hA, hB, hA, hB]
  exact LinearMap.congr_fun h (tripleIso z)

include hquad in
/-- The R-matrix of `c` satisfies the skein relation. -/
theorem rowOperator_skein :
    ((x⁻¹ : Kˣ) : K) • (rowOperator c hc).toLinearMap -
        ((x⁻¹ : Kˣ) : K)⁻¹ • (rowOperator c hc).symm.toLinearMap =
      ((s : K) - ((s⁻¹ : Kˣ) : K)) • LinearMap.id := by
  have h := congrArg (pairOperator (K := K)) (congrArg op hquad)
  rw [op_sub, op_smul, op_smul, op_smul, op_one, map_sub, map_smul, map_smul, map_smul,
    map_one] at h
  rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, inv_inv]
  exact h

/-- **The skein algebra of braids acting on words.** The action of the proofs, by matrices that act
on rows, is the official representation for the R-matrix `c`. -/
theorem skeinRepresentation_eq_skeinAct (m : ℕ) :
    YangBaxter.skeinRepresentation (rowOperator c hc) (rowOperator_yangBaxter c hc hybe)
        (rowOperator_skein c hc hquad) m =
      (rowAction m).toAlgHom.comp (skeinAct c hc hybe hquad m) := by
  refine Homfly.SkeinAlgebra.algHom_ext _ _ fun i => ?_
  rw [AlgHom.comp_apply, skeinAct, Homfly.SkeinAlgebra.lift_ofBraid, braidOp_σ,
    YangBaxter.skeinRepresentation, Homfly.SkeinAlgebra.lift_ofBraid]
  refine Eq.trans ?_ (rowAction_siteOp i c).symm
  simp only [MonoidHom.comp_apply, BraidGroup.ofArtin_σ]
  exact (YangBaxter.braidGroupRepresentation_sigma (rowOperator c hc) m
    (TuraevBraid.yangBaxterArtin _ (rowOperator_yangBaxter c hc hybe) m) i).1.trans
      (congrArg _ (rowOperator_toLinearMap c hc))

end Published3.Links.SkeinAct

end

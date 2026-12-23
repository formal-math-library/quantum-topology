/-
The braiding on the tensor powers of a strand, and on a vertex.
-/
import Canon.Lemmas.Links3.SLnSkein.StrandPower
import Canon.Lemmas.VerlindeSL.BraidedTilting

/-!
# The braiding on the tensor powers of a strand

* `Published3.SLnVector.VectorCat.braiding_inv_strand_eq`: the inverse of the braiding of two
  strands is `q^(-1/n)` times Jimbo's R-matrix.
* `Published3.SLnVector.VectorCat.braiding_strand_basis`: the braiding of two strands.
* `Published3.SLnVector.VectorCat.gen_inv_ofTensor`: the inverse of the braiding of two neighbouring
  factors.
* `Published3.SLnVector.VectorCat.gen_inv_ofTensor_vertexTensor`: a vertex whose neighbouring legs
  are braided.
-/

open scoped TensorProduct
open CategoryTheory MonoidalCategory QuantumGroup FDComod

namespace Published3.SLnVector.VectorCat

variable (v : ℂˣ) (n : ℕ)

/-- The inverse of the braiding of two strands is `q^(-1/n)` times Jimbo's R-matrix. -/
theorem braiding_inv_strand_eq :
    (FDComod.Hom.toLinearMap (β_ (strand v n) (strand v n)).inv.hom :
      (Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)) =
      (((v ^ 2)⁻¹ : ℂˣ) : ℂ) • jimboRMatrix (v ^ (2 * n)) n := by
  refine ((Pi.basisFun ℂ (Fin n)).tensorProduct (Pi.basisFun ℂ (Fin n))).ext fun x => ?_
  obtain ⟨a, b⟩ := x
  rw [Module.Basis.tensorProduct_apply, LinearMap.smul_apply, WordCoordinates.jimboRMatrix_basis]
  refine ((OqSL.rForm (scale_pow_mul v n)).braidMap_basis (OqSL.vectorComodule _ n)
    (OqSL.vectorComodule _ n) (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n)) a b).trans ?_
  simp only [VerlindeSL.coeff_vectorComodule, OqSL.rForm_form_x, OqSL.rCoeff_apply, OqSL.rRep_x,
    rMat_apply, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, ite_and,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h : a = b
  · subst h
    simp [smul_smul]
  · simp [h, Ne.symm h, smul_smul]

/-- The braiding of two strands on the standard basis. -/
theorem braiding_strand_basis (a b : Fin n) :
    FDComod.Hom.toLinearMap (β_ (strand v n) (strand v n)).hom.hom
      ((Pi.single a 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single b 1 : Fin n → ℂ)) =
      ((v ^ 2 : ℂˣ) : ℂ) •
        if a = b then (((v ^ (2 * n))⁻¹ : ℂˣ) : ℂ) •
          ((Pi.single a 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single b 1 : Fin n → ℂ))
        else (Pi.single b 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single a 1 : Fin n → ℂ) +
          if a < b then ((((v ^ (2 * n))⁻¹ : ℂˣ) : ℂ) - ((v ^ (2 * n) : ℂˣ) : ℂ)) •
            ((Pi.single a 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single b 1 : Fin n → ℂ)) else 0 := by
  let e : Fin n → (Fin n → ℂ) := fun a => Pi.single a 1
  let f : (Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ) :=
    FDComod.Hom.toLinearMap (β_ (strand v n) (strand v n)).hom.hom
  let g : (Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ) :=
    FDComod.Hom.toLinearMap (β_ (strand v n) (strand v n)).inv.hom
  have hfg (t) : f (g t) = t := LinearMap.congr_fun (congrArg
    (fun h => FDComod.Hom.toLinearMap h.hom) (β_ (strand v n) (strand v n)).inv_hom_id) t
  have hg (a b : Fin n) : g (e a ⊗ₜ[ℂ] e b) = (((v ^ 2)⁻¹ : ℂˣ) : ℂ) •
      if a = b then ((v ^ (2 * n) : ℂˣ) : ℂ) • (e a ⊗ₜ[ℂ] e b) else e b ⊗ₜ[ℂ] e a +
        if b < a then (((v ^ (2 * n) : ℂˣ) : ℂ) - (((v ^ (2 * n))⁻¹ : ℂˣ) : ℂ)) • (e a ⊗ₜ[ℂ] e b)
        else 0 := by
    have h := WordCoordinates.jimboRMatrix_basis (v ^ (2 * n)) a b
    simp only [Pi.basisFun_apply] at h
    exact (LinearMap.congr_fun (braiding_inv_strand_eq v n) (e a ⊗ₜ[ℂ] e b)).trans
      (congrArg ((((v ^ 2)⁻¹ : ℂˣ) : ℂ) • ·) h)
  change f (e a ⊗ₜ[ℂ] e b) = ((v ^ 2 : ℂˣ) : ℂ) •
    if a = b then (((v ^ (2 * n))⁻¹ : ℂˣ) : ℂ) • (e a ⊗ₜ[ℂ] e b) else e b ⊗ₜ[ℂ] e a +
      if a < b then ((((v ^ (2 * n))⁻¹ : ℂˣ) : ℂ) - ((v ^ (2 * n) : ℂˣ) : ℂ)) • (e a ⊗ₜ[ℂ] e b)
      else 0
  refine (congrArg f (Eq.symm ?_)).trans (hfg _)
  have hv : ((v ^ 2 : ℂˣ) : ℂ) * (((v ^ 2)⁻¹ : ℂˣ) : ℂ) = 1 := Units.mul_inv _
  have hq : (((v ^ (2 * n))⁻¹ : ℂˣ) : ℂ) * ((v ^ (2 * n) : ℂˣ) : ℂ) = 1 := Units.inv_mul _
  obtain rfl | hab := eq_or_ne a b
  · rw [if_pos rfl, map_smul, map_smul, hg, if_pos rfl, smul_comm _ (((v ^ 2)⁻¹ : ℂˣ) : ℂ),
      smul_smul, hv, one_smul, smul_smul, hq, one_smul]
  · rw [if_neg hab, map_smul, map_add, hg, if_neg hab.symm]
    obtain h | h := hab.lt_or_gt
    · rw [if_pos h, if_pos h, map_smul, hg, if_neg hab, if_neg h.not_gt, add_zero,
        smul_comm _ (((v ^ 2)⁻¹ : ℂˣ) : ℂ), ← smul_add, smul_smul, hv, one_smul, add_assoc,
        ← add_smul]
      simp
    · rw [if_neg h.not_gt, if_neg h.not_gt, map_zero, add_zero, add_zero, smul_smul, hv, one_smul]

private theorem map_smul_ite {M N : Type*} [AddCommMonoid M] [Module ℂ M] [AddCommMonoid N]
    [Module ℂ N] (L : M →ₗ[ℂ] N) (c q s : ℂ) (p r : Prop) [Decidable p] [Decidable r] (a b : M) :
    L (c • if p then q • a else b + if r then s • a else 0) =
      c • if p then q • L a else L b + if r then s • L a else 0 := by
  split_ifs <;> simp

/-- The inverse of the braiding of two neighbouring factors on a word. -/
theorem gen_inv_strandWord (m : ℕ) (i : Fin m) (w : Fin (m + 1) → Fin n) :
    FDComod.Hom.toLinearMap (BraidRep.gen (strand v n) m i).inv.hom (strandWord v n (m + 1) w) =
      (((v ^ 2)⁻¹ : ℂˣ) : ℂ) •
        if w i.castSucc = w i.succ then ((v ^ (2 * n) : ℂˣ) : ℂ) • strandWord v n (m + 1) w
        else strandWord v n (m + 1) (w ∘ Equiv.swap i.castSucc i.succ) +
          if w i.succ < w i.castSucc then (((v ^ (2 * n) : ℂˣ) : ℂ) -
            (((v ^ (2 * n))⁻¹ : ℂˣ) : ℂ)) • strandWord v n (m + 1) w else 0 := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    refine i.cases ?_ fun j => ?_
    · let e : Fin n → (Fin n → ℂ) := fun a => Pi.single a 1
      let z := strandWord v n m (Fin.tail (Fin.tail w))
      let L : (Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ) →ₗ[ℂ] (BraidRep.tensorPow (strand v n) (m + 2)).obj :=
        (TensorProduct.assoc ℂ (Fin n → ℂ) (Fin n → ℂ)
          (BraidRep.tensorPow (strand v n) m).obj).toLinearMap ∘ₗ (TensorProduct.mk ℂ _ _).flip z
      have h1 : FDComod.Hom.toLinearMap (BraidRep.gen (strand v n) (m + 1) 0).inv.hom
          (strandWord v n (m + 2) w) =
          L (FDComod.Hom.toLinearMap (β_ (strand v n) (strand v n)).inv.hom
            (e (w 0) ⊗ₜ[ℂ] e (w 1))) := rfl
      have h2 := LinearMap.congr_fun (braiding_inv_strand_eq v n) (e (w 0) ⊗ₜ[ℂ] e (w 1))
      have h3 := WordCoordinates.jimboRMatrix_basis (v ^ (2 * n)) (w 0) (w 1)
      simp only [Pi.basisFun_apply] at h3
      rw [LinearMap.smul_apply, h3] at h2
      have h4 : strandWord v n (m + 2) w = L (e (w 0) ⊗ₜ[ℂ] e (w 1)) := rfl
      have h5 : strandWord v n (m + 2) (w ∘ Equiv.swap (Fin.castSucc 0) (Fin.succ 0)) =
          L (e (w 1) ⊗ₜ[ℂ] e (w 0)) := by
        have ht : Fin.tail (Fin.tail (w ∘ Equiv.swap (Fin.castSucc 0) (Fin.succ 0))) =
            Fin.tail (Fin.tail w) := funext fun k => congrArg w
          (Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
            ((Fin.succ_injective _).ne (Fin.succ_ne_zero k)))
        have h0 : (w ∘ Equiv.swap (Fin.castSucc 0) (Fin.succ 0)) 0 = w 1 :=
          congrArg w (Equiv.swap_apply_left _ _)
        have h1 : Fin.tail (w ∘ Equiv.swap (Fin.castSucc 0) (Fin.succ 0)) 0 = w 0 :=
          congrArg w (Equiv.swap_apply_right _ _)
        rw [strandWord, strandWord, ht, h0, h1]
        rfl
      rw [h5, h4]
      exact h1.trans ((congrArg L h2).trans (map_smul_ite L _ _ _ _ _ _ _))
    · let L : (BraidRep.tensorPow (strand v n) (m + 1)).obj →ₗ[ℂ]
          (BraidRep.tensorPow (strand v n) (m + 2)).obj :=
        TensorProduct.mk ℂ (Fin n → ℂ) _ (Pi.single (w 0) 1)
      have h1 : FDComod.Hom.toLinearMap (BraidRep.gen (strand v n) (m + 1) j.succ).inv.hom
          (strandWord v n (m + 2) w) =
          L (FDComod.Hom.toLinearMap (BraidRep.gen (strand v n) m j).inv.hom
            (strandWord v n (m + 1) (Fin.tail w))) := rfl
      have h4 : strandWord v n (m + 2) w = L (strandWord v n (m + 1) (Fin.tail w)) := rfl
      have h5 : strandWord v n (m + 2) (w ∘ Equiv.swap j.succ.castSucc j.succ.succ) =
          L (strandWord v n (m + 1) (Fin.tail w ∘ Equiv.swap j.castSucc j.succ)) := by
        have ht : Fin.tail (w ∘ Equiv.swap j.succ.castSucc j.succ.succ) =
            Fin.tail w ∘ Equiv.swap j.castSucc j.succ := funext fun k => congrArg w <| by
          simp only [Equiv.swap_apply_def, Fin.succ_inj, ← Fin.succ_castSucc]
          split_ifs <;> rfl
        have h0 : (w ∘ Equiv.swap j.succ.castSucc j.succ.succ) 0 = w 0 :=
          congrArg w (Equiv.swap_apply_of_ne_of_ne
            (show 0 ≠ j.castSucc.succ from (Fin.succ_ne_zero _).symm) (Fin.succ_ne_zero _).symm)
        rw [strandWord, ht, h0]
        rfl
      rw [h5, h4]
      exact h1.trans ((congrArg L (ih j (Fin.tail w))).trans (map_smul_ite L _ _ _ _ _ _ _))

/-- The inverse of the braiding of two neighbouring factors of a tensor is `q^(-1/n)` times Jimbo's
R-matrix. -/
theorem gen_inv_ofTensor (m : ℕ) (i : Fin m) (t : ⨂[ℂ]^(m + 1) (Fin n → ℂ)) :
    FDComod.Hom.toLinearMap (BraidRep.gen (strand v n) m i).inv.hom (ofTensor v n (m + 1) t) =
      (((v ^ 2)⁻¹ : ℂˣ) : ℂ) • ofTensor v n (m + 1) (TensorPower.adjacentOperator ℂ (Fin n → ℂ)
        (m + 1) i (jimboRMatrix (v ^ (2 * n)) n) t) := by
  refine LinearMap.congr_fun (f := FDComod.Hom.toLinearMap
    (BraidRep.gen (strand v n) m i).inv.hom ∘ₗ ofTensor v n (m + 1)) (g := (((v ^ 2)⁻¹ : ℂˣ) : ℂ) •
      (ofTensor v n (m + 1) ∘ₗ TensorPower.adjacentOperator ℂ (Fin n → ℂ) (m + 1) i
        (jimboRMatrix (v ^ (2 * n)) n))) ((WordCoordinates.wordBasis ℂ n (m + 1)).ext fun w => ?_) t
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, ofTensor_wordBasis,
    gen_inv_strandWord, WordCoordinates.adjacentOperator_wordBasis,
    ← map_smul (ofTensor v n (m + 1)), map_smul_ite, ofTensor_wordBasis, ofTensor_wordBasis]
  rfl

/-- Undoing the braiding of two neighbouring legs of a vertex multiplies it by `-q^(-1-1/n)`. -/
theorem gen_inv_ofTensor_vertexTensor (m : ℕ) (i : Fin m) :
    FDComod.Hom.toLinearMap (BraidRep.gen (strand v (m + 1)) m i).inv.hom
      (ofTensor v (m + 1) (m + 1) (vertexTensor v (m + 1))) =
      (-((((v ^ 2)⁻¹ : ℂˣ) : ℂ) * (((v ^ (2 * (m + 1)))⁻¹ : ℂˣ) : ℂ))) •
        ofTensor v (m + 1) (m + 1) (vertexTensor v (m + 1)) := by
  have h : vertexTensor v (m + 1) ∈ qAntisymmetricTensors (v ^ (2 * (m + 1))) (m + 1) (m + 1) := by
    rw [vertexTensor_eq]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (QAntisymmetric.wedge_mem _ (OrderIso.refl (Fin (m + 1))).toOrderEmbedding))
  rw [qAntisymmetricTensors, Submodule.mem_iInf] at h
  have h1 := h i
  rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply] at h1
  rw [gen_inv_ofTensor, eq_neg_of_add_eq_zero_left h1, map_neg, map_smul, smul_neg, smul_smul,
    neg_smul]

end Published3.SLnVector.VectorCat

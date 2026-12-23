import Canon.Hopf.FDRep.Tensor
import Canon.Lemmas.QuantumAffine.LoopExistence.TopVectors
import Canon.QuantumGroup.QuantumAffineRepGroup

/-!
# Restriction of a tensor product, and the weight of `e₀`

The Drinfeld–Jimbo coproduct restricts to the coproduct of the finite quantum group, so the
restriction of a tensor product is the tensor product of the restrictions.  Along any list the
elements `e₀` and `f₀` have the weights `∓θ` for the conjugation by the `k_i`.

## Main statements

* `QuantumGroup.QuantumAffine.IsTensorProduct.exists_restrict_iso`.
* `QuantumGroup.QuantumAffine.k_mul_eZero`, `k_mul_fZero`.
-/

open Module TensorProduct CategoryTheory

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- `k_θ^s` has weight zero. -/
theorem kTheta_mem_adWeight (l : List I) (j : I) (s : ℤˣ) :
    kTheta C q l j s ∈ adWeight C (qPow C q) (kImage (AlgHom.id ℂ (QuantumAffine C q))) 0 :=
  mem_adWeight.2 fun i => by
    rw [C.toWeight_zero, Pi.zero_apply, zpow_zero, Units.val_one, one_smul, kImage_val,
      AlgHom.id_apply]
    rcases Int.units_eq_one_or s with rfl | rfl
    · rw [kTheta_one]; exact (commute_k_kWeight 1 i _).eq
    · rw [kTheta_neg_one]; exact (commute_k_kWeight 1 i _).eq

/-- The brackets along a list have the weight of the sum of its roots. -/
theorem foldr_wOperator_mem_adWeight (s : ℤˣ) (r : ℤ) (l : List I) (j : I) :
    l.foldr (wOperator C q s) (x C q s j r) ∈
      adWeight C (qPow C q) (kImage (AlgHom.id ℂ (QuantumAffine C q))) ((s : ℤ) • pathSum l j) := by
  have hk : ∀ t i, k C q t i ∈
      adWeight C (qPow C q) (kImage (AlgHom.id ℂ (QuantumAffine C q))) 0 := fun t i =>
    mem_adWeight.2 fun a => by
      rw [C.toWeight_zero, Pi.zero_apply, zpow_zero, Units.val_one, one_smul, kImage_val,
        AlgHom.id_apply]
      exact (commute_k_of_commute (k_mul_k_comm i a) t).eq.symm
  induction l with
  | nil => simpa [pathSum_nil] using map_x_mem_adWeight (AlgHom.id ℂ (QuantumAffine C q)) s j r
  | cons i l ih =>
    rw [List.foldr_cons, wOperator, pathSum_cons, smul_add]
    have hx : x C q s i 0 ∈ adWeight C (qPow C q) (kImage (AlgHom.id ℂ (QuantumAffine C q)))
        ((s : ℤ) • Pi.single i 1) := map_x_mem_adWeight _ s i 0
    refine sub_mem ?_ ?_
    · rw [add_comm]; exact mul_mem_adWeight hx ih
    · simpa using mul_mem_adWeight (mul_mem_adWeight (mul_mem_adWeight (hk s i) ih) (hk (-s) i)) hx

/-- **The weight of `e₀`**: `k_i e₀ = q_i^{-⟨θ, α_i^∨⟩} e₀ k_i`. -/
theorem k_mul_eZero (l : List I) (j i : I) :
    k C q 1 i * eZero C q l j =
      ((qPow C q i ^ (-C.toWeight (pathSum l j) i) : ℂˣ) : ℂ) • (eZero C q l j * k C q 1 i) := by
  have h := mem_adWeight.1
      (mul_mem_adWeight (foldr_wOperator_mem_adWeight (C := C) (q := q) (-1) 1 l j)
    (kTheta_mem_adWeight l j (-1))) i
  simpa [eZero, kImage_val, C.toWeight_neg] using h

/-- **The weight of `f₀`**: `k_i f₀ = q_i^{⟨θ, α_i^∨⟩} f₀ k_i`. -/
theorem k_mul_fZero (l : List I) (j i : I) :
    k C q 1 i * fZero C q l j =
      ((qPow C q i ^ C.toWeight (pathSum l j) i : ℂˣ) : ℂ) • (fZero C q l j * k C q 1 i) := by
  have h := mem_adWeight.1 (mul_mem_adWeight (kTheta_mem_adWeight (C := C) (q := q) l j 1)
    (foldr_wOperator_mem_adWeight 1 (-1) l j)) i
  simpa [fZero, kImage_val] using h

/-- **The restriction of a tensor product** is the tensor product of the restrictions, by the
identification of the tensor product. -/
theorem IsTensorProduct.exists_restrict_iso {V W T : TypeOneModule C q}
    (H : IsTensorProduct C q V W T) :
    Nonempty (Hopf.FDRep.tensor (restrict C q V) (restrict C q W) ≅ restrict C q T) := by
  obtain ⟨l, j, -, φ, hφ⟩ := H
  set πT : QuantumAffine C q →ₐ[ℂ] End ℂ T := Algebra.lsmul ℂ ℂ T
  have key : tensorRestrict (Algebra.lsmul ℂ ℂ V : QuantumAffine C q →ₐ[ℂ] End ℂ V)
      (Algebra.lsmul ℂ ℂ W : QuantumAffine C q →ₐ[ℂ] End ℂ W) =
      (φ.symm.conjAlgEquiv ℂ).toAlgHom.comp (πT.comp (ofFinite C q)) := by
    refine Uq.hom_ext_rootLattice (fun i => ?_) (fun i => ?_) fun i => ?_
    · rw [tensorRestrict_E, AlgHom.comp_apply, AlgHom.comp_apply, ofFinite_E_eq]
      exact TensorProduct.ext' fun v w => φ.injective <| by
        simpa [πT, endTensor_apply, kImage_val] using ((hφ v w).1 i).symm
    · rw [tensorRestrict_F, AlgHom.comp_apply, AlgHom.comp_apply, ofFinite_F_eq]
      exact TensorProduct.ext' fun v w => φ.injective <| by
        simpa [πT, endTensor_apply, kImage_inv_val] using ((hφ v w).2.1 i).symm
    · have hs : Finsupp.single i (1 : ℤ) = Finsupp.equivFunOnFinite.symm (Pi.single i 1) :=
        (Finsupp.equivFunOnFinite_symm_single i 1).symm
      rw [hs, tensorRestrict_K, kWeight_single, zpow_one, AlgHom.comp_apply, AlgHom.comp_apply,
        ← hs, ofFinite_K_eq, kMonomial_single, zpow_one]
      exact TensorProduct.ext' fun v w => φ.injective <| by
        simpa [πT, endTensor_apply, kUnit, k] using ((hφ v w).2.2.1 1 i).symm
  refine ⟨Hopf.FDRep.isoOfLinearEquiv φ fun u => LinearMap.ext fun t => ?_⟩
  have h := LinearMap.congr_fun (DFunLike.congr_fun key u) t
  exact (congrArg φ h).trans (φ.apply_symm_apply _)

end QuantumGroup.QuantumAffine

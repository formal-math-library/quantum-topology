import Canon.Lemmas.Comodule.GradedEquivalence
import Canon.MainEquivalence.RightInvariants

/-!
# Functions on the cone of a character

Let `P → G` be a subgroup with a character `g`.  Its graph is a subgroup of `G × 𝔾ₘ`, and the
functions on the quotient by it are the sums of functions `f` on `G` with `f (h p) = g p ^ n * f h`.

## Main results

* `MainEquivalence.mem_rightInvariants_graphHom`: the homogeneous parts of these functions.
-/

noncomputable section

universe u

open HopfAlgebra
open scoped TensorProduct

namespace MainEquivalence

variable {k A H : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [CommRing H] [HopfAlgebra k H]

/-- The values of a character. -/
theorem groupLikeHom_single (g : GroupLike k A) (n : ℤ) :
    groupLikeHom g (AddMonoidAlgebra.single n 1) = ((g ^ n : GroupLike k A) : A) := by
  change MonoidAlgebra.liftGroupLikeBialgHom (MonoidAlgebra.mapDomainBialgHom k (zpowersHom _ g)
    (AddMonoidAlgebra.toMultiplicative k ℤ (AddMonoidAlgebra.single n 1))) = _
  rw [AddMonoidAlgebra.toMultiplicative_single, MonoidAlgebra.mapDomainBialgHom_single]
  simp [MonoidAlgebra.liftGroupLikeBialgHom]

/-- Homogeneous parts determine an element. -/
theorem coeffAt_rTensor_ext {x y : (H ⊗[k] AddMonoidAlgebra k ℤ) ⊗[k] A}
    (h : ∀ n : ℤ, (Comod.coeffAt H n).rTensor A x = (Comod.coeffAt H n).rTensor A y) : x = y := by
  refine ((FDComod.monoidAlgebraCoeffs H).rTensor A ≪≫ₗ
    TensorProduct.finsuppLeft k k H A ℤ).injective (Finsupp.ext fun n => ?_)
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, TensorProduct.finsuppLeft_apply,
    TensorProduct.finsuppLeft_apply]
  exact (LinearMap.rTensor_comp_apply _ _ _ _).symm.trans
    ((h n).trans (LinearMap.rTensor_comp_apply _ _ _ _))

/-- The homogeneous parts of a translated function. -/
theorem coeffAt_graphHom (π : H →ₐc[k] A) (g : GroupLike k A) (F : H ⊗[k] AddMonoidAlgebra k ℤ)
    (n : ℤ) : (Comod.coeffAt H n).rTensor A ((graphHom π g : _ →ₐ[k] A).toLinearMap.lTensor _
      (Coalgebra.comul F)) = (π : H →ₐ[k] A).toLinearMap.lTensor H
        (Coalgebra.comul (Comod.coeffAt H n F)) * (1 ⊗ₜ ((g⁻¹ ^ n : GroupLike k A) : A)) := by
  induction F using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_mul]
  | tmul f t =>
    induction t using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy, add_mul]
    | single m r =>
      rw [← mul_one r, ← smul_eq_mul, ← AddMonoidAlgebra.smul_single, TensorProduct.tmul_smul]
      simp only [map_smul, smul_mul_assoc]
      congr 1
      rw [TensorProduct.comul_tmul, AddMonoidAlgebra.comul_single, Comod.coeffAt_tmul, map_smul,
        map_smul]
      induction Coalgebra.comul (R := k) f using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, smul_add, add_mul, hx, hy]
      | tmul x y =>
        change Comod.coeffAt H n (x ⊗ₜ AddMonoidAlgebra.single m 1) ⊗ₜ[k]
          (π y * groupLikeHom g⁻¹ (AddMonoidAlgebra.single m 1)) =
            (AddMonoidAlgebra.single m (1 : k)).coeff n • (x ⊗ₜ π y) * _
        rw [groupLikeHom_single, Comod.coeffAt_tmul, smul_mul_assoc,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, TensorProduct.smul_tmul']
        by_cases hmn : m = n <;> simp [hmn]

/-- The functions on the cone of a character are the sums of semi-invariant functions. -/
theorem mem_rightInvariants_graphHom {π : H →ₐc[k] A} {g : GroupLike k A}
    {F : H ⊗[k] AddMonoidAlgebra k ℤ} :
    F ∈ rightInvariants (graphHom π g) ↔ ∀ n : ℤ, (π : H →ₐ[k] A).toLinearMap.lTensor H
      (Coalgebra.comul (FDComod.monoidAlgebraCoeffs H F n)) =
        FDComod.monoidAlgebraCoeffs H F n ⊗ₜ ((g ^ n : GroupLike k A) : A) := by
  have h (n : ℤ) (x : H ⊗[k] A) (f : H) : x * (1 ⊗ₜ ((g⁻¹ ^ n : GroupLike k A) : A)) = f ⊗ₜ 1 ↔
      x = f ⊗ₜ ((g ^ n : GroupLike k A) : A) := by
    have hg : ((g⁻¹ ^ n : GroupLike k A) : A) * ((g ^ n : GroupLike k A) : A) = 1 := by
      rw [← GroupLike.val_mul, ← mul_zpow, inv_mul_cancel, one_zpow, GroupLike.val_one]
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · simpa [mul_assoc, hg, ← Algebra.TensorProduct.one_def] using
        congrArg (· * ((1 : H) ⊗ₜ[k] ((g ^ n : GroupLike k A) : A))) hx
    · rw [hx, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_comm _ (g⁻¹ ^ n).val, hg]
  rw [mem_rightInvariants]
  exact ⟨fun hF n => (h n _ _).1 ((coeffAt_graphHom π g F n).symm.trans (congrArg _ hF)),
    fun hF => coeffAt_rTensor_ext fun n => (coeffAt_graphHom π g F n).trans ((h n _ _).2 (hF n))⟩

end MainEquivalence

end

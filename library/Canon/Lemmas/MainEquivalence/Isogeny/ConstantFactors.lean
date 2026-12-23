import Canon.Lemmas.MainEquivalence.Groups.ProductLie
import Canon.Lemmas.MainEquivalence.Isogeny.DetTransfer
import Canon.Lemmas.MainEquivalence.Parabolic.LeviNormal

/-!
# The Lie algebra of a product along a factor

The two factors of a product of affine groups commute. So the Lie algebra of each factor is a
complement of that of the other one, on which the other factor acts trivially.

## Main results

* `MainEquivalence.lTensor_adjointCoact_map`: tangent vectors of commuting subgroups are fixed.
* `MainEquivalence.hasConstantComplement_leftFactor`,
  `MainEquivalence.hasConstantComplement_rightFactor`: the two factors of a product.
-/

noncomputable section

universe u

open Coalgebra HopfAlgebra WithConv FDComod SatakeTheory.Parabolic
open scoped TensorProduct

namespace MainEquivalence

section

variable {k H A B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]

/-- A tangent vector of one group is fixed by a group that commutes with it. -/
theorem lTensor_adjointCoact_map (α : H →ₐc[k] A) (β : H →ₐc[k] B)
    (h : Commute (Points.ofAlgHom k H
        ((Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B).comp (β : H →ₐ[k] B)))
      (Points.ofAlgHom k H
        ((Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B).comp (α : H →ₐ[k] A))))
    (η : PointDerivation k A) :
    (β : H →ₐ[k] B).toLinearMap.lTensor _ (adjointCoact k H (PointDerivation.map α η)) =
      PointDerivation.map α η ⊗ₜ 1 := by
  have key (z : PointDerivation k H ⊗[k] H) (f : H) :
      evalTensor k H B ((β : H →ₐ[k] B).toLinearMap.lTensor _ z) f =
        (β : H →ₐ[k] B) (evalTensor k H H z f) := by
    induction z with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul ξ a => simp
  refine evalTensor_injective (LinearMap.ext fun f => ?_)
  rw [key, evalTensor_adjointCoact, map_conjugatedForm (α : H →ₐ[k] A) (β : H →ₐ[k] B)
    (D := PointDerivation.toForm k A η) (fun _ => rfl), map_conjugationAlgHom, h.eq,
    mul_inv_cancel_right]
  change TensorProduct.lid k B (LinearMap.rTensor _ _ ((α : H →ₐ[k] A) f ⊗ₜ 1)) = _
  rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
  rfl

end

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂]

/-- Points of the two factors of a product commute. -/
theorem commute_factors {R : Type u} [CommRing R] [Algebra k R] (g : H₁ →ₐ[k] R)
    (p : H₂ →ₐ[k] R) :
    Commute (Points.ofAlgHom k (H₁ ⊗[k] H₂) (g.comp (leftFactor k H₁ H₂ : H₁ ⊗[k] H₂ →ₐ[k] H₁)))
      (Points.ofAlgHom k (H₁ ⊗[k] H₂) (p.comp (rightFactor k H₁ H₂ : H₁ ⊗[k] H₂ →ₐ[k] H₂))) := by
  let l : H₁ ⊗[k] H₂ →ₐ[k] H₁ := leftFactor k H₁ H₂
  let r : H₁ ⊗[k] H₂ →ₐ[k] H₂ := rightFactor k H₁ H₂
  have h₁ : toConv ((p.comp r).comp (includeLeftBialgHom k H₁ H₂ : H₁ →ₐ[k] H₁ ⊗[k] H₂)) = 1 :=
    congrArg toConv (AlgHom.ext fun a => by
      change p (counit (R := k) a • 1) = _
      rw [map_smul, map_one, ← Algebra.algebraMap_eq_smul_one]
      rfl)
  have h₂ : toConv ((g.comp l).comp (includeRightBialgHom k H₁ H₂ : H₂ →ₐ[k] H₁ ⊗[k] H₂)) = 1 :=
    congrArg toConv (AlgHom.ext fun a => by
      change g (counit (R := k) a • 1) = _
      rw [map_smul, map_one, ← Algebra.algebraMap_eq_smul_one]
      rfl)
  refine Points.val_injective ?_
  rw [Units.val_mul, Units.val_mul, Points.val_ofAlgHom, Points.val_ofAlgHom]
  refine Algebra.TensorProduct.ext ?_ ?_
  · refine (AlgHom.convMul_comp_bialgHom_distrib _ _ (includeLeftBialgHom k H₁ H₂)).trans
      (Eq.trans ?_ (AlgHom.convMul_comp_bialgHom_distrib _ _ (includeLeftBialgHom k H₁ H₂)).symm)
    rw [ofConv_toConv, ofConv_toConv, h₁, mul_one, one_mul]
  · refine (AlgHom.convMul_comp_bialgHom_distrib _ _ (includeRightBialgHom k H₁ H₂)).trans
      (Eq.trans ?_ (AlgHom.convMul_comp_bialgHom_distrib _ _ (includeRightBialgHom k H₁ H₂)).symm)
    rw [ofConv_toConv, ofConv_toConv, h₂, mul_one, one_mul]

variable (k H₁ H₂) in
/-- The Lie algebras of the two factors are complements of each other. -/
theorem isCompl_range_lieMap [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]
    [Algebra.FiniteType k (H₁ ⊗[k] H₂)] :
    IsCompl (LinearMap.range (lieMap (leftFactor k H₁ H₂)))
      (LinearMap.range (lieMap (rightFactor k H₁ H₂))) := by
  refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff.2 (top_unique fun ξ _ => ?_)⟩
  · rintro _ ⟨ξ, rfl⟩ ⟨η, h⟩
    have h' : ξ = 0 := (map_includeLeft_map_leftFactor (H₂ := H₂) ξ).symm.trans
      ((congrArg _ h.symm).trans (map_includeLeft_map_rightFactor η))
    rw [h', map_zero]
  · exact Submodule.mem_sup.2 ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, (eq_lieLeft_add_lieRight ξ).symm⟩

/-- The Lie algebra of the second factor is a constant complement of that of the first one. -/
theorem hasConstantComplement_leftFactor [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]
    [Algebra.FiniteType k (H₁ ⊗[k] H₂)] : HasConstantComplement (leftFactor k H₁ H₂) where
  injective := Function.LeftInverse.injective map_includeLeft_map_leftFactor
  exists_isCompl := ⟨_, isCompl_range_lieMap k H₁ H₂, by
    rintro _ ⟨η, rfl⟩
    exact lTensor_adjointCoact_map (rightFactor k H₁ H₂) (leftFactor k H₁ H₂)
      (commute_factors _ _) η⟩

/-- The Lie algebra of the first factor is a constant complement of that of the second one. -/
theorem hasConstantComplement_rightFactor [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]
    [Algebra.FiniteType k (H₁ ⊗[k] H₂)] : HasConstantComplement (rightFactor k H₁ H₂) where
  injective := Function.LeftInverse.injective map_includeRight_map_rightFactor
  exists_isCompl := ⟨_, (isCompl_range_lieMap k H₁ H₂).symm, by
    rintro _ ⟨η, rfl⟩
    exact lTensor_adjointCoact_map (leftFactor k H₁ H₂) (rightFactor k H₁ H₂)
      (commute_factors _ _).symm η⟩

end MainEquivalence

end

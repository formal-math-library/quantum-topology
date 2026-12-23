/-
The evaluation on the other side of the weight modules of the unrolled quantum group of `sl(2)`,
the balancing axiom for their twist and its compatibility with duals.
-/
import Canon.QuantumGroup.UnrolledBraiding
import Canon.Lemmas.Hopf.FDRepDual
import Canon.Lemmas.TensorCat.TwistedPairing
import Canon.Lemmas.QuantumGroup.UnrolledUniversal
import Canon.Lemmas.Pivotal.BraidedMate
import Canon.Lemmas.Center.Mate

/-!
# The twisted duality and the ribbon structure of the weight modules of `U_q^H sl(2)`

For a weight module `V` of the unrolled quantum group at `q = exp (π i / r)`, the braiding
`c_{V,V^*}` followed by the evaluation sends `v ⊗ φ` to `φ (u v)`, where
`u = ∑ ({1} ^ (2 n) / {n}!) q ^ (n (n - 1) / 2) S(F ^ n) q ^ (-H² / 2) E ^ n` is the sum in the
ribbon operator `K ^ (r - 1) u`.  Let `θ` be a natural automorphism of the identity functor of
the weight modules whose components are inverse to the ribbon operator (the twist of the
category is one; the file does not import it, so that its tests can use these results).  The
evaluation on the other side, `d'_V = d_V ∘ c_{V,V^*} ∘ (θ_V ⊗ id)`, is then
`v ⊗ φ ↦ φ (K ^ (1 - r) v)`.  This gives the balancing axiom for `θ`.  The morphism `d'_V` is
`ModifiedTrace.twistedEvaluation θ V`; it is written out here as a composite, so that the file
does not import `Canon.ModifiedTrace` either and the tests of that module can use the ribbon
structure.

Such a `θ` also commutes with duals.  The ribbon operator acts on each module `V_α` and on its
dual by the same scalar; the compatibility with duals is stable under tensor products, and it
passes to images of morphisms.  Every vector `m` of a weight module `M` lies in the image of a
sum of morphisms `V_γ ⊗ V_β ⟶ M`: for a suitable `β` the vectors `m ⊗ φ` of `M ⊗ V_β^*` have
non-integral weights, and a vector of non-integral weight is a combination of images of
highest weight vectors under the lowering operator.

## Main results

* `QuantumGroup.UnrolledSl2.WeightModuleB.twistedEvaluation_apply_of_ribbonSum`: the value of
  `d'_V`.
* `QuantumGroup.UnrolledSl2.WeightModuleB.isTwist_of_ribbonSum`: the balancing axiom.
* `TensorCat.IsTwist.rightAdjointMate_app_tensor`: the compatibility of a twist with the duals
  of two objects gives the compatibility with the dual of their tensor product.
* `QuantumGroup.UnrolledSl2.WeightModuleB.mem_span_range_hom_typicalModule`: generation of the
  vectors of non-integral weight by the modules `V_α`.
* `QuantumGroup.UnrolledSl2.WeightModuleB.isRibbon_of_ribbonSum`: `θ` is a ribbon structure.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- If a twist commutes with the duals of `X` and of `Y`, it commutes with the dual of
`X ⊗ Y`: the compatibility of a twist with duals is stable under tensor products. -/
theorem IsTwist.rightAdjointMate_app_tensor {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) {X Y : C}
    (hX : rightAdjointMate (θ.hom.app X) = θ.hom.app (Xᘁ : C))
    (hY : rightAdjointMate (θ.hom.app Y) = θ.hom.app (Yᘁ : C)) :
    rightAdjointMate (θ.hom.app (X ⊗ Y)) = θ.hom.app ((X ⊗ Y)ᘁ : C) := by
  have hX' : Pivotal.rightMate X (Xᘁ : C) X (Xᘁ : C) (θ.hom.app X) = θ.hom.app (Xᘁ : C) := hX
  have hY' : Pivotal.rightMate Y (Yᘁ : C) Y (Yᘁ : C) (θ.hom.app Y) = θ.hom.app (Yᘁ : C) := hY
  have h1 : Pivotal.rightMate (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C))
      (θ.hom.app (X ⊗ Y)) = θ.hom.app ((Yᘁ : C) ⊗ (Xᘁ : C)) := by
    have e1 : θ.hom.app (X ⊗ Y) =
        Pivotal.monodromy X Y ≫ θ.hom.app X ▷ Y ≫ X ◁ θ.hom.app Y := by
      rw [hθ X Y, tensorHom_def]
      simp [Pivotal.monodromy]
    have e2 : θ.hom.app ((Yᘁ : C) ⊗ (Xᘁ : C)) =
        (θ.hom.app (Yᘁ : C) ▷ (Xᘁ : C) ≫ (Yᘁ : C) ◁ θ.hom.app (Xᘁ : C)) ≫
          Pivotal.monodromy (Yᘁ : C) (Xᘁ : C) := by
      rw [hθ (Yᘁ : C) (Xᘁ : C), tensorHom_def]
      simp [Pivotal.monodromy]
    rw [e1, CenterInduction.rightMate_comp (X := X ⊗ Y) (Y := X ⊗ Y) (Z := X ⊗ Y)
        (Y' := (Yᘁ : C) ⊗ (Xᘁ : C)),
      CenterInduction.rightMate_comp (X := X ⊗ Y) (Y := X ⊗ Y) (Z := X ⊗ Y)
        (Y' := (Yᘁ : C) ⊗ (Xᘁ : C)),
      Pivotal.rightMate_monodromy, CenterInduction.rightMate_whiskerRight,
      CenterInduction.rightMate_whiskerLeft, hX', hY', e2]
  exact Pivotal.rightMate_eq_of_comm (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) ((X ⊗ Y)ᘁ : C)
    (θ.hom.app (X ⊗ Y)) (θ.hom.app ((Yᘁ : C) ⊗ (Xᘁ : C))) (θ.hom.app ((X ⊗ Y)ᘁ : C)) h1
    (θ.hom.naturality _).symm

end TensorCat

namespace QuantumGroup

namespace UnrolledSl2

namespace WeightModuleB

section Dictionary

variable {r : ℕ} [NeZero r]

/-- The linear map under the braiding is the R-matrix followed by the flip. -/
theorem braiding_hom_val (V W : WeightModuleB r) :
    (β_ V W).hom.hom.1 = (TensorProduct.comm ℂ V.obj.V W.obj.V).toLinearMap ∘ₗ rMatrix V W :=
  rfl

/-- The linear map under the evaluation is the contraction `φ ⊗ v ↦ φ v`. -/
theorem evaluation_hom_val (V : WeightModuleB r) : (ε_ V Vᘁ).hom.1 = contractLeft ℂ V.obj.V :=
  rfl

/-- The linear map under the coevaluation is the coevaluation of the vector space. -/
theorem coevaluation_hom_val (V : WeightModuleB r) :
    (η_ V Vᘁ).hom.1 = _root_.coevaluation ℂ V.obj.V :=
  rfl

/-- The linear map under a morphism tensored with an object on the right. -/
theorem whiskerRight_hom_val {V V' : WeightModuleB r} (f : V ⟶ V') (W : WeightModuleB r) :
    (f ▷ W).hom.1 = TensorProduct.map f.hom.1 LinearMap.id :=
  rfl

/-- The linear map under a morphism tensored with an object on the left. -/
theorem whiskerLeft_hom_val (W : WeightModuleB r) {V V' : WeightModuleB r} (f : V ⟶ V') :
    (W ◁ f).hom.1 = TensorProduct.map LinearMap.id f.hom.1 :=
  rfl

end Dictionary

section Pairing

variable {r : ℕ} (V : WeightModuleB r)

/-- A functional of weight `ν` for the dual action vanishes on the vectors of weight `μ` unless
`ν = -μ`. -/
theorem dual_apply_eq_zero_of_ne {μ ν : ℂ} {v : V.obj.V} {φ : Module.Dual ℂ V.obj.V}
    (hv : V.obj.ρ H v = μ • v) (hφ : Hopf.dualRep V.obj.ρ H φ = ν • φ) (hμν : ν ≠ -μ) :
    φ v = 0 := by
  have h := LinearMap.congr_fun hφ v
  rw [Hopf.dualRep_apply_apply, antipode_H, map_neg, LinearMap.neg_apply, hv, map_neg, map_smul,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at h
  have h' : (ν + μ) * φ v = 0 := by
    rw [add_mul, ← h]
    ring
  rcases mul_eq_zero.1 h' with h0 | h0
  · exact absurd (eq_neg_of_add_eq_zero_left h0) hμν
  · exact h0

/-- The `n`-th power of the dual action of an element is the transpose of the `n`-th power of
the action of its antipode. -/
theorem dualRep_pow_apply_apply (a : UnrolledSl2 ℂ (rootQ r)) (n : ℕ)
    (φ : Module.Dual ℂ V.obj.V) (v : V.obj.V) :
    (Hopf.dualRep V.obj.ρ a ^ n) φ v = φ ((V.obj.ρ (HopfAlgebra.antipode ℂ a) ^ n) v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, Hopf.dualRep_apply_apply, ih, pow_succ,
      Module.End.mul_apply]

end Pairing

section TwistedEvaluation

variable {r : ℕ} (V : WeightModuleB r)

/-- The sum `u = ∑ ({1} ^ (2 n) / {n}!) q ^ (n (n - 1) / 2) S(F ^ n) q ^ (-H² / 2) E ^ n` of the
ribbon operator, without the factor `K ^ (r - 1)`. -/
noncomputable def drinfeldSum : Module.End ℂ V.obj.V :=
  twistSum V 0 (rCoeff r) fun μ => CGP.qPow r (-μ ^ 2 / 2)

/-- The ribbon operator is `K ^ (r - 1) u`. -/
theorem ribbonSum_eq_K_pow_mul_drinfeldSum :
    ribbonSum V = V.obj.ρ K ^ (r - 1) * drinfeldSum V := by
  unfold ribbonSum drinfeldSum twistSum
  rw [pow_zero, one_mul]

/-- The value of `u` on a vector of weight `μ`. -/
theorem drinfeldSum_apply {μ : ℂ} {v : V.obj.V} (hv : V.obj.ρ H v = μ • v) :
    drinfeldSum V v = ∑ n ∈ Finset.range r,
      (rCoeff r n * CGP.qPow r (-(μ + 2 * n) ^ 2 / 2)) •
        V.obj.ρ (HopfAlgebra.antipode ℂ (F ^ n)) ((V.obj.ρ E ^ n) v) := by
  unfold drinfeldSum twistSum
  rw [pow_zero, one_mul, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply,
    Module.End.spectralFun_apply_of_apply_eq_smul _ _ (H_apply_E_pow hv n), map_smul, smul_smul]

/-- The vector `S(F ^ n) E ^ n v` has the weight of `v`. -/
theorem H_apply_antipode_F_pow_E_pow {μ : ℂ} {v : V.obj.V} (hv : V.obj.ρ H v = μ • v) (n : ℕ) :
    V.obj.ρ H (V.obj.ρ (HopfAlgebra.antipode ℂ (F ^ n)) ((V.obj.ρ E ^ n) v)) =
      μ • V.obj.ρ (HopfAlgebra.antipode ℂ (F ^ n)) ((V.obj.ρ E ^ n) v) := by
  rw [antipode_F_pow_apply n (H_apply_E_pow hv n), map_smul,
    H_apply_F_pow (H_apply_E_pow hv n) n, add_sub_cancel_right, smul_comm]

/-- `K⁻¹ ^ (r - 1)` times the ribbon operator is `u`. -/
theorem Kinv_pow_mul_ribbonSum :
    V.obj.ρ Kinv ^ (r - 1) * ribbonSum V = drinfeldSum V := by
  have hc : Commute (V.obj.ρ Kinv) (V.obj.ρ K) := by
    rw [Commute, SemiconjBy, rho_Kinv_mul_K, rho_K_mul_Kinv]
  rw [ribbonSum_eq_K_pow_mul_drinfeldSum, ← mul_assoc, ← hc.mul_pow, rho_Kinv_mul_K, one_pow,
    one_mul]

variable [NeZero r]

/-- The braiding `c_{V,V^*}` followed by the evaluation sends `v ⊗ φ` to `φ (u v)`. -/
theorem contractLeft_comm_rMatrix_dual (v : V.obj.V) (φ : Module.Dual ℂ V.obj.V) :
    contractLeft ℂ V.obj.V (TensorProduct.comm ℂ V.obj.V (Module.Dual ℂ V.obj.V)
      (rMatrix V Vᘁ (v ⊗ₜ[ℂ] φ))) = φ (drinfeldSum V v) := by
  have key : (contractLeft ℂ V.obj.V ∘ₗ
        (TensorProduct.comm ℂ V.obj.V (Module.Dual ℂ V.obj.V)).toLinearMap) ∘ₗ rMatrix V Vᘁ =
      (contractLeft ℂ V.obj.V ∘ₗ
        (TensorProduct.comm ℂ V.obj.V (Module.Dual ℂ V.obj.V)).toLinearMap) ∘ₗ
          TensorProduct.map (drinfeldSum V) LinearMap.id := by
    refine Module.End.ext_tmul_of_iSup_eigenspace V.iSup_eigenspace (Vᘁ).iSup_eigenspace
      fun μ ν v φ hv hφ => ?_
    rw [LinearMap.comp_apply, rMatrix_apply_tmul hv hφ, map_sum, LinearMap.comp_apply,
      TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.comm_tmul, contractLeft_apply, drinfeldSum_apply V hv, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_smul, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      contractLeft_apply, map_smul, smul_eq_mul, smul_eq_mul]
    have hpow : (show Module.Dual ℂ V.obj.V from ((Vᘁ).obj.ρ F ^ n) φ) ((V.obj.ρ E ^ n) v) =
        (show Module.Dual ℂ V.obj.V from φ)
          (V.obj.ρ (HopfAlgebra.antipode ℂ (F ^ n)) ((V.obj.ρ E ^ n) v)) := by
      rw [antipode_F_pow, map_pow, ← antipode_F]
      exact dualRep_pow_apply_apply V F n φ _
    rw [hpow]
    rcases eq_or_ne ν (-μ) with rfl | hne
    · rw [CGP.QPow.congr r (show (μ + 2 * (n : ℂ)) * (-μ - 2 * n) / 2 = -(μ + 2 * n) ^ 2 / 2 by
        ring)]
    · rw [dual_apply_eq_zero_of_ne V (H_apply_antipode_F_pow_E_pow V hv n) hφ hne, mul_zero,
        mul_zero]
  exact LinearMap.congr_fun key (v ⊗ₜ[ℂ] φ)

/-- A natural automorphism `θ` of the identity functor whose components are right inverse to
the ribbon operator has components left inverse to the ribbon operator. -/
theorem hom_app_ribbonSum_of_ribbonSum (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
    (hθ : ∀ (W : WeightModuleB r) (w : W.obj.V), ribbonSum W ((θ.hom.app W).hom.1 w) = w)
    (v : V.obj.V) : (θ.hom.app V).hom.1 (ribbonSum V v) = v :=
  ribbonSum_injective V (hθ V _)

/-- The evaluation on the other side of a weight module, for a natural automorphism `θ` of the
identity functor whose components are inverse to the ribbon operator, is
`v ⊗ φ ↦ φ (K ^ (1 - r) v)`. -/
theorem twistedEvaluation_apply_of_ribbonSum (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
    (hθ : ∀ (W : WeightModuleB r) (w : W.obj.V), ribbonSum W ((θ.hom.app W).hom.1 w) = w)
    (v : V.obj.V) (φ : Module.Dual ℂ V.obj.V) :
    (θ.hom.app V ▷ Vᘁ ≫ (β_ V Vᘁ).hom ≫ ε_ V Vᘁ).hom.1 (v ⊗ₜ[ℂ] φ) =
      φ ((V.obj.ρ Kinv ^ (r - 1)) v) := by
  have h₁ : (θ.hom.app V ▷ Vᘁ ≫ (β_ V Vᘁ).hom ≫ ε_ V Vᘁ).hom.1 (v ⊗ₜ[ℂ] φ) =
      contractLeft ℂ V.obj.V (TensorProduct.comm ℂ V.obj.V (Module.Dual ℂ V.obj.V)
        (rMatrix V Vᘁ ((θ.hom.app V).hom.1 v ⊗ₜ[ℂ] φ))) := rfl
  rw [h₁, contractLeft_comm_rMatrix_dual, ← Kinv_pow_mul_ribbonSum, Module.End.mul_apply, hθ]

end TwistedEvaluation

section Balancing

variable {r : ℕ} [NeZero r]

/-- The canonical isomorphism between the dual of a tensor product of weight modules and the
tensor product of the duals in the opposite order is, from right to left,
`ψ ⊗ φ ↦ (x ⊗ y ↦ φ x * ψ y)`. -/
theorem rightDualTensorIso_inv_hom_val (X Y : WeightModuleB r) :
    (rightDualTensorIso X Y).inv.hom.1 =
      TensorProduct.dualDistrib ℂ X.obj.V Y.obj.V ∘ₗ
        (TensorProduct.comm ℂ (Module.Dual ℂ Y.obj.V) (Module.Dual ℂ X.obj.V)).toLinearMap := by
  refine TensorProduct.ext' fun ψ φ => TensorProduct.ext' fun x y => ?_
  have h := congrArg
    (fun t : ((Yᘁ : WeightModuleB r) ⊗ (Xᘁ : WeightModuleB r)) ⊗ (X ⊗ Y) ⟶ 𝟙_ (WeightModuleB r) =>
      t.hom.1 ((ψ ⊗ₜ[ℂ] φ) ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] y)))
    (PivotalCategoryB.rightDualIso_hom_whiskerRight_evaluation
      (ExactPairing.tensor (X₁ := X) (X₂ := Y) (Y₁ := (Xᘁ : WeightModuleB r))
        (Y₂ := (Yᘁ : WeightModuleB r)))
      (HasRightDual.exact (X := X ⊗ Y)))
  refine h.trans ?_
  rw [ExactPairing.tensor_evaluation]
  dsimp only [monoidalComp, MonoidalCoherence.iso]
  exact map_smul (show Module.Dual ℂ Y.obj.V from ψ) ((show Module.Dual ℂ X.obj.V from φ) x) y

/-- `K⁻¹ ^ n` acts on a tensor product of weight modules factor by factor. -/
theorem tensor_Kinv_pow_apply_tmul (X Y : WeightModuleB r) (n : ℕ) (x : X.obj.V) (y : Y.obj.V) :
    ((X ⊗ Y).obj.ρ Kinv ^ n) (x ⊗ₜ[ℂ] y) =
      (X.obj.ρ Kinv ^ n) x ⊗ₜ[ℂ] (Y.obj.ρ Kinv ^ n) y := by
  have h : (X ⊗ Y).obj.ρ Kinv = TensorProduct.map (X.obj.ρ Kinv) (Y.obj.ρ Kinv) :=
    tensorRep_Kinv X.obj.ρ Y.obj.ρ
  rw [h, TensorProduct.map_pow, TensorProduct.map_tmul]

/-- A natural automorphism `θ` of the identity functor of the weight modules whose components
are inverse to the ribbon operator satisfies the balancing axiom
`θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}`. -/
theorem isTwist_of_ribbonSum (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
    (hθ : ∀ (W : WeightModuleB r) (w : W.obj.V), ribbonSum W ((θ.hom.app W).hom.1 w) = w) :
    TensorCat.IsTwist θ := by
  refine TensorCat.isTwist_of_comp_drinfeldMorphism_tensor _ fun X Y => ?_
  rw [TensorCat.twist_comp_drinfeldMorphism, TensorCat.twist_comp_drinfeldMorphism,
    TensorCat.twist_comp_drinfeldMorphism]
  refine PivotalCategoryB.isoOfLeftDualPairing_tensor_of_evaluation _ _ _ ?_
  apply ObjectProperty.hom_ext
  apply Hopf.FDRep.hom_ext
  refine TensorProduct.ext' fun xy ψφ => ?_
  induction xy using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  | tmul x y =>
    induction ψφ using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
    | tmul ψ φ =>
      have hL : ((X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫
            @ExactPairing.evaluation _ _ _ ((X ⊗ Y)ᘁ : WeightModuleB r) (X ⊗ Y)
              (TensorCat.twistedPairing θ (X ⊗ Y))).hom.1
            ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] (ψ ⊗ₜ[ℂ] φ)) =
          (θ.hom.app (X ⊗ Y) ▷ (X ⊗ Y)ᘁ ≫ (β_ (X ⊗ Y) (X ⊗ Y)ᘁ).hom ≫
              ε_ (X ⊗ Y) (X ⊗ Y)ᘁ).hom.1 ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ]
            ((rightDualTensorIso X Y).inv.hom.1 (ψ ⊗ₜ[ℂ] φ))) := rfl
      have hR : (@ExactPairing.evaluation _ _ _ ((Yᘁ : WeightModuleB r) ⊗ (Xᘁ : WeightModuleB r))
            (X ⊗ Y) (@ExactPairing.tensor _ _ _ (Yᘁ : WeightModuleB r) (Xᘁ : WeightModuleB r) Y X
              (TensorCat.twistedPairing θ Y) (TensorCat.twistedPairing θ X))).hom.1
            ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] (ψ ⊗ₜ[ℂ] φ)) =
          (θ.hom.app X ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ).hom.1 (x ⊗ₜ[ℂ]
            ((show ℂ from (θ.hom.app Y ▷ Yᘁ ≫ (β_ Y Yᘁ).hom ≫ ε_ Y Yᘁ).hom.1 (y ⊗ₜ[ℂ] ψ)) •
              (show Module.Dual ℂ X.obj.V from φ))) := by
        rw [@ExactPairing.tensor_evaluation _ _ _ (Yᘁ : WeightModuleB r) (Xᘁ : WeightModuleB r) Y X
          (TensorCat.twistedPairing θ Y) (TensorCat.twistedPairing θ X)]
        dsimp only [monoidalComp, MonoidalCoherence.iso]
        rfl
      have hL' : (θ.hom.app (X ⊗ Y) ▷ (X ⊗ Y)ᘁ ≫ (β_ (X ⊗ Y) (X ⊗ Y)ᘁ).hom ≫
              ε_ (X ⊗ Y) (X ⊗ Y)ᘁ).hom.1 ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ]
            ((rightDualTensorIso X Y).inv.hom.1 (ψ ⊗ₜ[ℂ] φ))) =
          (show Module.Dual ℂ X.obj.V from φ) ((X.obj.ρ Kinv ^ (r - 1)) x) *
            (show Module.Dual ℂ Y.obj.V from ψ) ((Y.obj.ρ Kinv ^ (r - 1)) y) := by
        rw [rightDualTensorIso_inv_hom_val]
        exact (twistedEvaluation_apply_of_ribbonSum (X ⊗ Y) θ hθ (x ⊗ₜ[ℂ] y) _).trans (by
          rw [tensor_Kinv_pow_apply_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
            TensorProduct.comm_tmul, TensorProduct.dualDistrib_apply])
      have hR' : (θ.hom.app X ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ).hom.1 (x ⊗ₜ[ℂ]
            ((show ℂ from (θ.hom.app Y ▷ Yᘁ ≫ (β_ Y Yᘁ).hom ≫ ε_ Y Yᘁ).hom.1 (y ⊗ₜ[ℂ] ψ)) •
              (show Module.Dual ℂ X.obj.V from φ))) =
          (show Module.Dual ℂ X.obj.V from φ) ((X.obj.ρ Kinv ^ (r - 1)) x) *
            (show Module.Dual ℂ Y.obj.V from ψ) ((Y.obj.ρ Kinv ^ (r - 1)) y) := by
        rw [twistedEvaluation_apply_of_ribbonSum X θ hθ, LinearMap.smul_apply, smul_eq_mul,
          mul_comm]
        congr 1
        exact twistedEvaluation_apply_of_ribbonSum Y θ hθ y ψ
      exact (hL.trans hL').trans (hR.trans hR').symm

end Balancing

section RibbonCondition

variable {r : ℕ} [NeZero r]

/-- The dual of a morphism of weight modules is its transpose. -/
theorem rightAdjointMate_hom_val_apply {M N : WeightModuleB r} (f : M ⟶ N)
    (φ : Module.Dual ℂ N.obj.V) (x : M.obj.V) :
    (show Module.Dual ℂ M.obj.V from (fᘁ).hom.1 φ) x = φ (f.hom.1 x) :=
  congrArg (fun t : (Nᘁ : WeightModuleB r) ⊗ M ⟶ 𝟙_ (WeightModuleB r) => t.hom.1 (φ ⊗ₜ[ℂ] x))
    (rightAdjointMate_comp_evaluation f)

/-- A natural automorphism `θ` of the identity functor whose components are inverse to the
ribbon operator commutes with the dual of `M` exactly when the ribbon operator of the dual of
`M` is the transpose of the ribbon operator of `M`. -/
theorem rightAdjointMate_app_iff_of_ribbonSum (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
    (hθ : ∀ (W : WeightModuleB r) (w : W.obj.V), ribbonSum W ((θ.hom.app W).hom.1 w) = w)
    (M : WeightModuleB r) :
    rightAdjointMate (θ.hom.app M) = θ.hom.app (Mᘁ : WeightModuleB r) ↔
      ∀ (φ : Module.Dual ℂ M.obj.V) (m : M.obj.V),
        (show Module.Dual ℂ M.obj.V from ribbonSum (Mᘁ : WeightModuleB r) φ) m =
          φ (ribbonSum M m) := by
  constructor
  · intro h φ m
    have h1 := rightAdjointMate_hom_val_apply (θ.hom.app M)
      (ribbonSum (Mᘁ : WeightModuleB r) φ) (ribbonSum M m)
    rw [h] at h1
    have h2 : (θ.hom.app (Mᘁ : WeightModuleB r)).hom.1
        (ribbonSum (Mᘁ : WeightModuleB r) φ) = φ :=
      hom_app_ribbonSum_of_ribbonSum (Mᘁ : WeightModuleB r) θ hθ φ
    have h3 : (θ.hom.app M).hom.1 (ribbonSum M m) = m :=
      hom_app_ribbonSum_of_ribbonSum M θ hθ m
    rw [h3] at h1
    rw [← h1]
    exact congrArg (fun ψ : Module.Dual ℂ M.obj.V => ψ (ribbonSum M m)) h2
  · intro h
    apply ObjectProperty.hom_ext
    apply Hopf.FDRep.hom_ext
    refine LinearMap.ext fun ψ => ?_
    apply ribbonSum_injective (Mᘁ : WeightModuleB r)
    have h2 : ribbonSum (Mᘁ : WeightModuleB r)
        ((θ.hom.app (Mᘁ : WeightModuleB r)).hom.1 ψ) = ψ :=
      hθ (Mᘁ : WeightModuleB r) ψ
    refine Eq.trans ?_ h2.symm
    refine LinearMap.ext fun m => ?_
    refine (h _ m).trans ?_
    rw [rightAdjointMate_hom_val_apply]
    exact congrArg (show Module.Dual ℂ M.obj.V from ψ)
      (hom_app_ribbonSum_of_ribbonSum M θ hθ m)

/-- The compatibility of the ribbon operator with duals passes to the image of a morphism: if
the ribbon operator of the dual of `P` is the transpose of the ribbon operator of `P`, the same
holds for `M` on the image of every morphism `P ⟶ M`. -/
theorem ribbonSum_rightDual_apply_of_hom {P M : WeightModuleB r} (f : P ⟶ M)
    (hP : ∀ (φ : Module.Dual ℂ P.obj.V) (p : P.obj.V),
      (show Module.Dual ℂ P.obj.V from ribbonSum (Pᘁ : WeightModuleB r) φ) p =
        φ (ribbonSum P p))
    (φ : Module.Dual ℂ M.obj.V) (p : P.obj.V) :
    (show Module.Dual ℂ M.obj.V from ribbonSum (Mᘁ : WeightModuleB r) φ) (f.hom.1 p) =
      φ (ribbonSum M (f.hom.1 p)) := by
  have h1 := LinearMap.congr_fun (comp_ribbonSum (fᘁ).hom.2) φ
  have h2 := LinearMap.congr_fun (comp_ribbonSum f.hom.2) p
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h1 h2
  rw [← rightAdjointMate_hom_val_apply f, h1, hP, rightAdjointMate_hom_val_apply, h2]

end RibbonCondition

section HighestWeight

variable {r : ℕ}

/-- On a vector `n` of weight `ν` with `E n = 0`, `E ^ k F ^ k` acts by the product of the
coefficients `c_1 ⋯ c_k` of the highest weight `ν`. -/
theorem E_pow_F_pow_apply_of_E_apply_eq_zero {N : WeightModuleB r} {ν : ℂ} {n : N.obj.V}
    (hH : N.obj.ρ H n = ν • n) (hE : N.obj.ρ E n = 0) (k : ℕ) :
    (N.obj.ρ E ^ k) ((N.obj.ρ F ^ k) n) =
      (∏ i ∈ Finset.range k, hwCoeff r ν (i + 1)) • n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (N.obj.ρ E), Module.End.mul_apply, E_F_pow_succ_apply k hH, hE, map_zero,
      zero_add, map_smul, ih, smul_smul, Finset.prod_range_succ, mul_comm]
    congr 2
    unfold hwCoeff
    push_cast
    congr 3
    ring

variable [NeZero r]

/-- In a weight module, a vector of non-integral weight is a linear combination of vectors in
the images of morphisms from the modules `V_α`. -/
theorem mem_span_range_hom_typicalModule {N : WeightModuleB r} {μ : ℂ} {x : N.obj.V}
    (hx : N.obj.ρ H x = μ • x) (hμ : ∀ a : ℤ, μ ≠ a) :
    x ∈ Submodule.span ℂ {y : N.obj.V |
      ∃ (α : ℂ) (g : typicalModule r α ⟶ N) (w : Fin r → ℂ), g.hom.1 w = y} := by
  have key : ∀ k : ℕ, ∀ x : N.obj.V, N.obj.ρ H x = μ • x → (N.obj.ρ E ^ k) x = 0 →
      x ∈ Submodule.span ℂ {y : N.obj.V |
        ∃ (α : ℂ) (g : typicalModule r α ⟶ N) (w : Fin r → ℂ), g.hom.1 w = y} := by
    intro k
    induction k with
    | zero =>
      intro x _ h0
      rw [pow_zero, Module.End.one_apply] at h0
      rw [h0]
      exact Submodule.zero_mem _
    | succ k ih =>
      intro x hx hk
      by_cases hkr : r ≤ k
      · refine ih x hx ?_
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkr
        rw [pow_add, Module.End.mul_apply, N.E_pow, LinearMap.zero_apply]
      · have hkr' : k < r := Nat.lt_of_not_le hkr
        have hn : N.obj.ρ H ((N.obj.ρ E ^ k) x) = (μ + 2 * k) • (N.obj.ρ E ^ k) x :=
          H_apply_E_pow hx k
        have hEn : N.obj.ρ E ((N.obj.ρ E ^ k) x) = 0 := by
          rw [← Module.End.mul_apply, ← pow_succ']
          exact hk
        have hn' : N.obj.ρ H ((N.obj.ρ E ^ k) x) =
            (μ + 2 * k - r + 1 + r - 1) • (N.obj.ρ E ^ k) x := by
          rw [hn]
          congr 1
          ring
        obtain ⟨g, hg'⟩ := UnrolledSl2.exists_hom_typicalModule (μ + 2 * k - r + 1) N hEn hn'
        have hg : g.hom.1 (Pi.single 0 1) = (N.obj.ρ E ^ k) x := by
          have h := hg' 0
          rwa [Fin.val_zero, pow_zero, Module.End.one_apply] at h
        have hc : ∏ i ∈ Finset.range k, hwCoeff r (μ + 2 * k) (i + 1) ≠ 0 := by
          refine Finset.prod_ne_zero_iff.2 fun i hi => ?_
          have hi' : i + 1 ≤ k := Finset.mem_range.1 hi
          have hr1 : 1 < r := by omega
          have hr0 : r ≠ 0 := by omega
          unfold hwCoeff
          refine div_ne_zero (mul_ne_zero (CGP.QBrace.natCast_ne_zero (by omega) (by omega)) ?_)
            (pow_ne_zero _ (CGP.QBrace.one_ne_zero hr1))
          rw [Ne, CGP.QBrace.eq_zero_iff hr0]
          rintro ⟨b, hb⟩
          refine hμ (b * r - 2 * k - 1 + (i + 1 : ℕ)) ?_
          push_cast at hb ⊢
          linear_combination hb
        have hy : (N.obj.ρ F ^ k) ((N.obj.ρ E ^ k) x) ∈ Submodule.span ℂ {y : N.obj.V |
            ∃ (α : ℂ) (g : typicalModule r α ⟶ N) (w : Fin r → ℂ), g.hom.1 w = y} := by
          refine Submodule.subset_span ⟨_, g,
            ((typicalModule r (μ + 2 * k - r + 1)).obj.ρ F ^ k) (Pi.single 0 1), ?_⟩
          have h := LinearMap.congr_fun (g.hom.2 (F ^ k)) (Pi.single 0 1)
          rw [map_pow, map_pow, LinearMap.comp_apply, LinearMap.comp_apply, hg] at h
          exact h
        have hHy : N.obj.ρ H ((N.obj.ρ F ^ k) ((N.obj.ρ E ^ k) x)) =
            μ • (N.obj.ρ F ^ k) ((N.obj.ρ E ^ k) x) := by
          have h := H_apply_F_pow hn k
          rwa [add_sub_cancel_right] at h
        have hx' : x - (∏ i ∈ Finset.range k, hwCoeff r (μ + 2 * k) (i + 1))⁻¹ •
            (N.obj.ρ F ^ k) ((N.obj.ρ E ^ k) x) ∈ Submodule.span ℂ {y : N.obj.V |
              ∃ (α : ℂ) (g : typicalModule r α ⟶ N) (w : Fin r → ℂ), g.hom.1 w = y} := by
          refine ih _ ?_ ?_
          · rw [map_sub, map_smul, hx, hHy, smul_sub, smul_comm]
          · rw [map_sub, map_smul, E_pow_F_pow_apply_of_E_apply_eq_zero hn hEn, smul_smul,
              inv_mul_cancel₀ hc, one_smul, sub_self]
        have hsum := Submodule.add_mem _ hx' (Submodule.smul_mem _
          (∏ i ∈ Finset.range k, hwCoeff r (μ + 2 * k) (i + 1))⁻¹ hy)
        rwa [sub_add_cancel] at hsum
  exact key r x hx (by rw [N.E_pow, LinearMap.zero_apply])

end HighestWeight

section Typical

variable {r : ℕ} [NeZero r] (α : ℂ)

/-- The ribbon operator acts on `V_α` by the scalar `q ^ ((r - 1) λ - λ² / 2)`, where
`λ = α + r - 1` is the highest weight. -/
theorem ribbonSum_typicalModule_apply (w : Fin r → ℂ) :
    ribbonSum (typicalModule r α) w =
      CGP.qPow r ((r - 1 : ℕ) * (α + r - 1) - (α + r - 1) ^ 2 / 2) • w := by
  have hc := hwCoeff_cast_self r (α + r - 1)
  have h0 : ribbonSum (typicalModule r α) (Pi.single ⟨0, NeZero.pos r⟩ 1) =
      CGP.qPow r ((r - 1 : ℕ) * (α + r - 1) - (α + r - 1) ^ 2 / 2) •
        (Pi.single ⟨0, NeZero.pos r⟩ 1 : Fin r → ℂ) := by
    refine ribbonSum_apply_of_E_apply_eq_zero ?_
      (highestWeightRep_E_single_zero hc (NeZero.pos r))
    have h := highestWeightRep_H_single hc (⟨0, NeZero.pos r⟩ : Fin r)
    simpa using h
  have key : ribbonSum (typicalModule r α) =
      CGP.qPow r ((r - 1 : ℕ) * (α + r - 1) - (α + r - 1) ^ 2 / 2) • LinearMap.id := by
    refine (Pi.basisFun ℂ (Fin r)).ext fun j => ?_
    have h := LinearMap.congr_fun (isRepHom_ribbonSum (typicalModule r α) (F ^ (j : ℕ)))
      (Pi.single ⟨0, NeZero.pos r⟩ 1)
    rw [map_pow, LinearMap.comp_apply, LinearMap.comp_apply, h0, map_smul,
      highestWeightRep_F_pow_single_zero hc j.2] at h
    rw [Pi.basisFun_apply, LinearMap.smul_apply, LinearMap.id_apply]
    exact h
  rw [key, LinearMap.smul_apply, LinearMap.id_apply]

/-- The coordinate functional `v_j^*` of the dual of `V_α` has weight `-(α + r - 1 - 2 j)`. -/
theorem rightDual_typicalModule_H_proj (j : Fin r) :
    ((typicalModule r α)ᘁ : WeightModuleB r).obj.ρ H
        (LinearMap.proj j : Module.Dual ℂ (Fin r → ℂ)) =
      (-(α + r - 1 - 2 * (j : ℕ))) • (LinearMap.proj j : Module.Dual ℂ (Fin r → ℂ)) := by
  refine LinearMap.ext fun w => ?_
  have h : (show Module.Dual ℂ (Fin r → ℂ) from ((typicalModule r α)ᘁ : WeightModuleB r).obj.ρ H
      (LinearMap.proj j : Module.Dual ℂ (Fin r → ℂ))) w =
      (LinearMap.proj j : Module.Dual ℂ (Fin r → ℂ))
        ((typicalModule r α).obj.ρ (HopfAlgebra.antipode ℂ H) w) := rfl
  rw [h, antipode_H, map_neg, LinearMap.neg_apply, LinearMap.proj_apply, Pi.neg_apply,
    highestWeightRep_H_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  ring

/-- `E` kills the last coordinate functional `v_(r-1)^*` of the dual of `V_α`: it is a highest
weight vector. -/
theorem rightDual_typicalModule_E_proj_last (j : Fin r) (hj : (j : ℕ) + 1 = r) :
    ((typicalModule r α)ᘁ : WeightModuleB r).obj.ρ E
        (LinearMap.proj j : Module.Dual ℂ (Fin r → ℂ)) = 0 := by
  refine LinearMap.ext fun w => ?_
  have h : (show Module.Dual ℂ (Fin r → ℂ) from ((typicalModule r α)ᘁ : WeightModuleB r).obj.ρ E
      (LinearMap.proj j : Module.Dual ℂ (Fin r → ℂ))) w =
      (LinearMap.proj j : Module.Dual ℂ (Fin r → ℂ))
        ((typicalModule r α).obj.ρ (HopfAlgebra.antipode ℂ E) w) := rfl
  rw [h, antipode_E, map_neg, LinearMap.neg_apply, map_mul, Module.End.mul_apply,
    LinearMap.proj_apply, Pi.neg_apply, highestWeightRep_E_apply, dif_neg (by omega), neg_zero,
    LinearMap.zero_apply]

/-- `F v_(i+1)^* = -q ^ (α + r - 1 - 2 (i + 1)) v_i^*` in the dual of `V_α`. -/
theorem rightDual_typicalModule_F_proj_succ {i : ℕ} (hi : i + 1 < r) :
    ((typicalModule r α)ᘁ : WeightModuleB r).obj.ρ F
        (LinearMap.proj ⟨i + 1, hi⟩ : Module.Dual ℂ (Fin r → ℂ)) =
      (-CGP.qPow r (α + r - 1 - 2 * ((i + 1 : ℕ) : ℂ))) •
        (LinearMap.proj ⟨i, Nat.lt_of_succ_lt hi⟩ : Module.Dual ℂ (Fin r → ℂ)) := by
  refine LinearMap.ext fun w => ?_
  have h : (show Module.Dual ℂ (Fin r → ℂ) from ((typicalModule r α)ᘁ : WeightModuleB r).obj.ρ F
      (LinearMap.proj ⟨i + 1, hi⟩ : Module.Dual ℂ (Fin r → ℂ))) w =
      (LinearMap.proj ⟨i + 1, hi⟩ : Module.Dual ℂ (Fin r → ℂ))
        ((typicalModule r α).obj.ρ (HopfAlgebra.antipode ℂ F) w) := rfl
  rw [h, antipode_F, map_neg, LinearMap.neg_apply, map_mul, Module.End.mul_apply,
    LinearMap.proj_apply, Pi.neg_apply, highestWeightRep_K_apply, highestWeightRep_F_apply,
    if_pos (Nat.succ_pos i), LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  simp

/-- The ribbon operator acts on the dual of `V_α` by the same scalar as on `V_α`. -/
theorem ribbonSum_rightDual_typicalModule_apply (φ : Module.Dual ℂ (Fin r → ℂ)) :
    ribbonSum ((typicalModule r α)ᘁ : WeightModuleB r) φ =
      CGP.qPow r ((r - 1 : ℕ) * (α + r - 1) - (α + r - 1) ^ 2 / 2) • φ := by
  have key : ∀ d j : ℕ, ∀ hj : j < r, j + d + 1 = r →
      ribbonSum ((typicalModule r α)ᘁ : WeightModuleB r)
          (LinearMap.proj ⟨j, hj⟩ : Module.Dual ℂ (Fin r → ℂ)) =
        CGP.qPow r ((r - 1 : ℕ) * (α + r - 1) - (α + r - 1) ^ 2 / 2) •
          (LinearMap.proj ⟨j, hj⟩ : Module.Dual ℂ (Fin r → ℂ)) := by
    intro d
    induction d with
    | zero =>
      intro j hj hjr
      rw [ribbonSum_apply_of_E_apply_eq_zero (rightDual_typicalModule_H_proj α ⟨j, hj⟩)
        (rightDual_typicalModule_E_proj_last α ⟨j, hj⟩ hjr)]
      congr 1
      apply CGP.QPow.congr
      have h1 : (r : ℂ) = j + 1 := by
        rw [← hjr]
        push_cast
        ring
      have h2 : ((r - 1 : ℕ) : ℂ) = j := by
        rw [← hjr]
        simp
      rw [h2, h1]
      ring
    | succ d ih =>
      intro j hj hjr
      have hj1 : j + 1 < r := by omega
      have hF := rightDual_typicalModule_F_proj_succ α hj1
      have hq : -CGP.qPow r (α + r - 1 - 2 * ((j + 1 : ℕ) : ℂ)) ≠ 0 :=
        neg_ne_zero.2 (CGP.QPow.ne_zero r _)
      have h1 : (LinearMap.proj ⟨j, hj⟩ : Module.Dual ℂ (Fin r → ℂ)) =
          (-CGP.qPow r (α + r - 1 - 2 * ((j + 1 : ℕ) : ℂ)))⁻¹ •
            ((typicalModule r α)ᘁ : WeightModuleB r).obj.ρ F
              (LinearMap.proj ⟨j + 1, hj1⟩ : Module.Dual ℂ (Fin r → ℂ)) := by
        rw [hF, smul_smul, inv_mul_cancel₀ hq, one_smul]
      have h2 := LinearMap.congr_fun
        (isRepHom_ribbonSum ((typicalModule r α)ᘁ : WeightModuleB r) F)
        (LinearMap.proj ⟨j + 1, hj1⟩ : Module.Dual ℂ (Fin r → ℂ))
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ih (j + 1) hj1 (by omega), map_smul] at h2
      rw [h1, map_smul, h2, smul_comm]
  have key' : ribbonSum ((typicalModule r α)ᘁ : WeightModuleB r) =
      CGP.qPow r ((r - 1 : ℕ) * (α + r - 1) - (α + r - 1) ^ 2 / 2) • LinearMap.id := by
    refine (Pi.basisFun ℂ (Fin r)).dualBasis.ext fun j => ?_
    have hj : (Pi.basisFun ℂ (Fin r)).dualBasis j = LinearMap.proj j := by
      refine LinearMap.ext fun w => ?_
      rw [Module.Basis.dualBasis_apply, Pi.basisFun_repr, LinearMap.proj_apply]
    rw [hj, LinearMap.smul_apply, LinearMap.id_apply]
    exact key (r - 1 - j) j j.2 (by omega)
  rw [key', LinearMap.smul_apply, LinearMap.id_apply]

end Typical

section Ribbon

variable {r : ℕ} [NeZero r]

/-- A natural automorphism `θ` of the identity functor whose components are inverse to the
ribbon operator commutes with the dual of each module `V_α`. -/
theorem rightAdjointMate_app_typicalModule_of_ribbonSum
    (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
    (hθ : ∀ (W : WeightModuleB r) (w : W.obj.V), ribbonSum W ((θ.hom.app W).hom.1 w) = w)
    (α : ℂ) :
    rightAdjointMate (θ.hom.app (typicalModule r α)) =
      θ.hom.app ((typicalModule r α)ᘁ : WeightModuleB r) := by
  refine (rightAdjointMate_app_iff_of_ribbonSum θ hθ _).2 fun φ w => ?_
  rw [ribbonSum_rightDual_typicalModule_apply, ribbonSum_typicalModule_apply, map_smul]
  rfl

/-- On every weight module, the ribbon operator of the dual is the transpose of the ribbon
operator, as soon as the components of some natural automorphism `θ` of the identity functor
are inverse to the ribbon operator. -/
theorem ribbonSum_rightDual_apply (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
    (hθ : ∀ (W : WeightModuleB r) (w : W.obj.V), ribbonSum W ((θ.hom.app W).hom.1 w) = w)
    (M : WeightModuleB r) (φ : Module.Dual ℂ M.obj.V) (m : M.obj.V) :
    (show Module.Dual ℂ M.obj.V from ribbonSum (Mᘁ : WeightModuleB r) φ) m =
      φ (ribbonSum M m) := by
  have key : (show Module.Dual ℂ M.obj.V from ribbonSum (Mᘁ : WeightModuleB r) φ) =
      φ ∘ₗ ribbonSum M := by
    refine Module.End.ext_of_iSup_eigenspace M.iSup_eigenspace fun μ m hm => ?_
    have hp₀ := rightDual_typicalModule_H_proj (r := r) (μ + 1 / 2) 0
    have hx := H_apply_tmul M ((typicalModule r (μ + 1 / 2))ᘁ : WeightModuleB r) hm hp₀
    have hμ : ∀ a : ℤ, μ + -(μ + 1 / 2 + r - 1 - 2 * (((0 : Fin r) : ℕ) : ℂ)) ≠ a := by
      intro a ha
      have h1 : (1 : ℂ) = ((2 * (1 - (r : ℤ) - a) : ℤ) : ℂ) := by
        push_cast
        rw [Fin.val_zero] at ha
        push_cast at ha
        linear_combination (-2 : ℂ) * ha
      have h2 : (1 : ℤ) = 2 * (1 - (r : ℤ) - a) := by exact_mod_cast h1
      omega
    have hmem := mem_span_range_hom_typicalModule hx hμ
    have hp : ∀ y ∈ Submodule.span ℂ {y : (M ⊗ ((typicalModule r (μ + 1 / 2))ᘁ :
          WeightModuleB r)).obj.V | ∃ (α : ℂ) (g : typicalModule r α ⟶
            M ⊗ ((typicalModule r (μ + 1 / 2))ᘁ : WeightModuleB r)) (w : Fin r → ℂ),
            g.hom.1 w = y},
        (show Module.Dual ℂ M.obj.V from ribbonSum (Mᘁ : WeightModuleB r) φ)
            (((α_ M ((typicalModule r (μ + 1 / 2))ᘁ : WeightModuleB r)
              (typicalModule r (μ + 1 / 2))).hom ≫
              M ◁ ε_ (typicalModule r (μ + 1 / 2))
                ((typicalModule r (μ + 1 / 2))ᘁ : WeightModuleB r) ≫ (ρ_ M).hom).hom.1
              (y ⊗ₜ[ℂ] (Pi.single 0 1 : Fin r → ℂ))) =
          φ (ribbonSum M
            (((α_ M ((typicalModule r (μ + 1 / 2))ᘁ : WeightModuleB r)
              (typicalModule r (μ + 1 / 2))).hom ≫
              M ◁ ε_ (typicalModule r (μ + 1 / 2))
                ((typicalModule r (μ + 1 / 2))ᘁ : WeightModuleB r) ≫ (ρ_ M).hom).hom.1
              (y ⊗ₜ[ℂ] (Pi.single 0 1 : Fin r → ℂ)))) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨γ, g, w, rfl⟩ := hy
        exact ribbonSum_rightDual_apply_of_hom
          (g ▷ typicalModule r (μ + 1 / 2) ≫
            (α_ M ((typicalModule r (μ + 1 / 2))ᘁ : WeightModuleB r)
              (typicalModule r (μ + 1 / 2))).hom ≫
            M ◁ ε_ (typicalModule r (μ + 1 / 2))
              ((typicalModule r (μ + 1 / 2))ᘁ : WeightModuleB r) ≫ (ρ_ M).hom)
          ((rightAdjointMate_app_iff_of_ribbonSum θ hθ _).1
            ((isTwist_of_ribbonSum θ hθ).rightAdjointMate_app_tensor
              (rightAdjointMate_app_typicalModule_of_ribbonSum θ hθ γ)
              (rightAdjointMate_app_typicalModule_of_ribbonSum θ hθ (μ + 1 / 2))))
          φ (w ⊗ₜ[ℂ] (Pi.single 0 1 : Fin r → ℂ))
      | zero => simp only [TensorProduct.zero_tmul, map_zero]
      | add a b _ _ ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
      | smul c a _ ha => simp only [← TensorProduct.smul_tmul', map_smul, ha]
    have h := hp _ hmem
    have hA : ((α_ M ((typicalModule r (μ + 1 / 2))ᘁ : WeightModuleB r)
          (typicalModule r (μ + 1 / 2))).hom ≫
          M ◁ ε_ (typicalModule r (μ + 1 / 2))
            ((typicalModule r (μ + 1 / 2))ᘁ : WeightModuleB r) ≫ (ρ_ M).hom).hom.1
        ((m ⊗ₜ[ℂ] (LinearMap.proj 0 : Module.Dual ℂ (Fin r → ℂ))) ⊗ₜ[ℂ]
          (Pi.single 0 1 : Fin r → ℂ)) = m := by
      have h1 : ((α_ M ((typicalModule r (μ + 1 / 2))ᘁ : WeightModuleB r)
            (typicalModule r (μ + 1 / 2))).hom ≫
            M ◁ ε_ (typicalModule r (μ + 1 / 2))
              ((typicalModule r (μ + 1 / 2))ᘁ : WeightModuleB r) ≫ (ρ_ M).hom).hom.1
          ((m ⊗ₜ[ℂ] (LinearMap.proj 0 : Module.Dual ℂ (Fin r → ℂ))) ⊗ₜ[ℂ]
            (Pi.single 0 1 : Fin r → ℂ)) =
          ((LinearMap.proj 0 : Module.Dual ℂ (Fin r → ℂ)) (Pi.single 0 1 : Fin r → ℂ)) • m :=
        rfl
      rw [h1, LinearMap.proj_apply, Pi.single_eq_same, one_smul]
    rw [hA] at h
    exact h
  exact LinearMap.congr_fun key m

/-- A natural automorphism `θ` of the identity functor of the weight modules of the unrolled
quantum group whose components are inverse to the ribbon operator is a ribbon structure. -/
theorem isRibbon_of_ribbonSum (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
    (hθ : ∀ (W : WeightModuleB r) (w : W.obj.V), ribbonSum W ((θ.hom.app W).hom.1 w) = w) :
    TensorCat.IsRibbon θ :=
  ⟨isTwist_of_ribbonSum θ hθ, fun M =>
    (rightAdjointMate_app_iff_of_ribbonSum θ hθ M).2 (ribbonSum_rightDual_apply θ hθ M)⟩

end Ribbon

end WeightModuleB

end UnrolledSl2

end QuantumGroup

import Canon.Other.Proofs.QuantumGroup.WeightRepresentation.Dual
import Canon.Other.Proofs.Category.DualClosed
import Canon.Other.Proofs.Category.Ribbon
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Braidings of weight representations of a torus by a bicharacter

Without simple roots a bicharacter `κ` of the lattice braids every monoidal class of weight
representations by `v ⊗ w ↦ κ(μ, ν) w ⊗ v`; a symmetric one with the twist `κ(μ, μ)` makes a class
closed under duals a ribbon category.

## Main definitions

* `Canon.WeightRepresentation.cartanSwap`: the flip after the Cartan part.
* `Canon.WeightRepresentation.cartanBraided`, `Canon.WeightRepresentation.cartanRibbon`.
-/

open scoped TensorProduct
open CategoryTheory MonoidalCategory ExactPairing

noncomputable section

namespace Canon

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}

namespace WeightRepresentation

variable {S : Type u} [CommRing S] {q : Sˣ}

/-- The flip after multiplying `v ⊗ w` of weights `μ`, `ν` by `κ μ ν`. -/
def cartanSwap (κ : X → X → Sˣ) (V W : WeightRepresentation R q) :
    V.space ⊗[S] W.space →ₗ[S] W.space ⊗[S] V.space :=
  TensorProduct.lift (V.weightLift fun μ =>
    (LinearMap.lcomp S _ (W.weightScalar fun ν => (κ μ ν : S))).comp
      ((TensorProduct.mk S W.space V.space).flip.comp (V.weightSpace μ).subtype))

theorem cartanSwap_tmul (κ : X → X → Sˣ) (V W : WeightRepresentation R q) {μ ν : X}
    {v : V.space} {w : W.space} (hv : v ∈ V.weightSpace μ) (hw : w ∈ W.weightSpace ν) :
    cartanSwap κ V W (v ⊗ₜ w) = (κ μ ν : S) • (w ⊗ₜ v) := by
  simp [cartanSwap, V.weightLift_apply _ hv, W.weightScalar_apply _ hw, TensorProduct.smul_tmul']

/-- Linear maps on a triple tensor product that agree on weight vectors are equal. -/
theorem ext_tensor₃ (U V W : WeightRepresentation R q) {M : Type*} [AddCommGroup M] [Module S M]
    {f g : (U.space ⊗[S] V.space) ⊗[S] W.space →ₗ[S] M}
    (h : ∀ l μ ν, ∀ u ∈ U.weightSpace l, ∀ v ∈ V.weightSpace μ, ∀ w ∈ W.weightSpace ν,
      f (u ⊗ₜ v ⊗ₜ w) = g (u ⊗ₜ v ⊗ₜ w)) : f = g :=
  TensorProduct.ext (U.ext_tensor V fun l μ u hu v hv =>
    W.ext_weight fun ν w hw => h l μ ν u hu v hv w hw)

/-- The right adjoint mate of a morphism is its transpose. -/
theorem rightAdjointMate_apply {V W : WeightRepresentation R q} (f : V ⟶ W)
    (φ : Module.Dual S W.space) (v : V.space) :
    DFunLike.coe (F := Module.Dual S V.space) (fᘁ.toLinearMap φ) v = φ (f.toLinearMap v) :=
  congrArg (fun g : (Wᘁ ⊗ V ⟶ 𝟙_ (WeightRepresentation R q)) =>
    g.toLinearMap (φ ⊗ₜ[S] v)) (rightAdjointMate_comp_evaluation f)

variable [IsEmpty I]

/-- Without roots the flip after the Cartan part is an isomorphism of weight representations. -/
def cartanIso (κ : X → X → Sˣ) (V W : WeightRepresentation R q) : V ⊗ W ≅ W ⊗ V :=
  isoOfLinearEquiv (V := tensor V W) (W := tensor W V)
    (LinearEquiv.ofLinearMap (cartanSwap κ V W) (cartanSwap (fun ν μ => (κ μ ν)⁻¹) W V)
      (W.ext_tensor V fun ν μ w hw v hv => by
        simp [cartanSwap_tmul _ W V hw hv, cartanSwap_tmul _ V W hv hw, smul_smul])
      (V.ext_tensor W fun μ ν v hv w hw => by
        simp [cartanSwap_tmul _ W V hw hv, cartanSwap_tmul _ V W hv hw, smul_smul]))
    (fun l => V.tensorWeightSpace_le W (N := (W.tensorWeightSpace V l).comap (cartanSwap κ V W))
      fun μ ν h v hv w hw => by
        rw [Submodule.mem_comap, cartanSwap_tmul κ V W hv hw, ← h, add_comm μ ν]
        exact Submodule.smul_mem _ _ (W.tmul_mem_tensorWeightSpace V hw hv))
    (fun l => W.tensorWeightSpace_le V
      (N := (V.tensorWeightSpace W l).comap (cartanSwap (fun ν μ => (κ μ ν)⁻¹) W V))
      fun ν μ h w hw v hv => by
        rw [Submodule.mem_comap, cartanSwap_tmul _ W V hw hv, ← h, add_comm ν μ]
        exact Submodule.smul_mem _ _ (V.tmul_mem_tensorWeightSpace W hv hw))
    isEmptyElim isEmptyElim

omit [IsEmpty I] in
/-- A bicharacter takes the same value on a pair of weights and on their negatives. -/
theorem cartan_neg_neg (κ : X → X → Sˣ) (hl : ∀ μ μ' ν, κ (μ + μ') ν = κ μ ν * κ μ' ν)
    (hr : ∀ μ ν ν', κ μ (ν + ν') = κ μ ν * κ μ ν') (μ ν : X) : κ (-μ) (-ν) = κ μ ν := by
  have h₁ : ∀ a, κ 0 a = 1 := fun a => by simpa using (hl 0 0 a).symm
  have h₂ : ∀ a, κ a 0 = 1 := fun a => by simpa using (hr a 0 0).symm
  have e₁ : κ μ (-ν) * κ (-μ) (-ν) = 1 := by rw [← hl, add_neg_cancel, h₁]
  have e₂ : κ μ ν * κ μ (-ν) = 1 := by rw [← hr, add_neg_cancel, h₂]
  exact mul_left_cancel (e₁.trans ((mul_comm _ _).trans e₂).symm)

section Structures

variable (P : ObjectProperty (WeightRepresentation R q)) [P.IsMonoidal] (κ : X → X → Sˣ)
  (hl : ∀ μ μ' ν, κ (μ + μ') ν = κ μ ν * κ μ' ν) (hr : ∀ μ ν ν', κ μ (ν + ν') = κ μ ν * κ μ ν')

include hl hr in
/-- The braiding of representations of a torus by the Cartan part. -/
@[implicit_reducible]
def cartanBraided : BraidedCategory P.FullSubcategory where
  braiding V W := ObjectProperty.isoMk _ (cartanIso κ V.obj W.obj)
  braiding_naturality_right U V W f := ObjectProperty.hom_ext _ (WeightRepresentation.hom_ext
    (U.obj.ext_tensor V.obj fun μ ν u hu v hv => by
      change cartanSwap κ U.obj W.obj (u ⊗ₜ f.hom.toLinearMap v) =
        TensorProduct.map f.hom.toLinearMap LinearMap.id
          (cartanSwap κ U.obj V.obj (u ⊗ₜ v))
      rw [cartanSwap_tmul _ _ _ hu (f.hom.map_mem ν v hv), cartanSwap_tmul _ _ _ hu hv, map_smul,
        TensorProduct.map_tmul, LinearMap.id_apply]))
  braiding_naturality_left f W := ObjectProperty.hom_ext _ (WeightRepresentation.hom_ext
    (WeightRepresentation.ext_tensor _ _ fun μ ν v hv w hw => by
      change cartanSwap κ _ W.obj (f.hom.toLinearMap v ⊗ₜ w) =
        TensorProduct.map LinearMap.id f.hom.toLinearMap
          (cartanSwap κ _ W.obj (v ⊗ₜ w))
      rw [cartanSwap_tmul _ _ _ (f.hom.map_mem μ v hv) hw, cartanSwap_tmul _ _ _ hv hw, map_smul,
        TensorProduct.map_tmul, LinearMap.id_apply]))
  hexagon_forward U V W := ObjectProperty.hom_ext _ (WeightRepresentation.hom_ext
    (ext_tensor₃ U.obj V.obj W.obj fun l μ ν u hu v hv w hw => by
      change TensorProduct.assoc _ _ _ _ (cartanSwap κ U.obj (tensor V.obj W.obj)
          (u ⊗ₜ (v ⊗ₜ w))) =
        TensorProduct.map LinearMap.id (cartanSwap κ U.obj W.obj)
          (TensorProduct.assoc _ _ _ _ (TensorProduct.map
            (cartanSwap κ U.obj V.obj) LinearMap.id ((u ⊗ₜ v) ⊗ₜ w)))
      rw [cartanSwap_tmul _ U.obj (tensor V.obj W.obj) hu
        (V.obj.tmul_mem_tensorWeightSpace W.obj hv hw)]
      simp only [map_smul, TensorProduct.map_tmul, LinearMap.id_apply, cartanSwap_tmul _ _ _ hu hv,
        ← TensorProduct.smul_tmul', TensorProduct.assoc_tmul, cartanSwap_tmul _ _ _ hu hw,
        TensorProduct.tmul_smul, smul_smul, hr, Units.val_mul]))
  hexagon_reverse U V W := ObjectProperty.hom_ext _ (WeightRepresentation.hom_ext
    (TensorProduct.ext (U.obj.ext_weight fun l u hu => (V.obj.ext_tensor W.obj
      fun μ ν v hv w hw => by
      change (TensorProduct.assoc _ _ _ _).symm (cartanSwap κ (tensor U.obj V.obj)
          W.obj ((u ⊗ₜ v) ⊗ₜ w)) =
        TensorProduct.map (cartanSwap κ U.obj W.obj) LinearMap.id
          ((TensorProduct.assoc _ _ _ _).symm (TensorProduct.map LinearMap.id
            (cartanSwap κ V.obj W.obj) (u ⊗ₜ (v ⊗ₜ w))))
      rw [cartanSwap_tmul _ (tensor U.obj V.obj) W.obj
        (U.obj.tmul_mem_tensorWeightSpace V.obj hu hv) hw]
      simp only [map_smul, TensorProduct.map_tmul, LinearMap.id_apply, cartanSwap_tmul _ _ _ hv hw,
        TensorProduct.tmul_smul, TensorProduct.assoc_symm_tmul, cartanSwap_tmul _ _ _ hu hw,
        ← TensorProduct.smul_tmul', smul_smul, hl, Units.val_mul,
        mul_comm]))))

/-- The scalar `κ(μ, μ)` on weight `μ`, as an automorphism. -/
def cartanTwist (V : WeightRepresentation R q) : V ≅ V :=
  isoOfLinearEquiv
    (LinearEquiv.ofLinearMap (V.weightScalar fun μ => (κ μ μ : S))
      (V.weightScalar fun μ => (((κ μ μ)⁻¹ : Sˣ) : S))
      (V.ext_weight fun μ v hv => by simp [V.weightScalar_apply _ hv, smul_smul])
      (V.ext_weight fun μ v hv => by simp [V.weightScalar_apply _ hv, smul_smul]))
    (fun μ v hv => by
      change V.weightScalar _ v ∈ _
      rw [V.weightScalar_apply _ hv]; exact Submodule.smul_mem _ _ hv)
    (fun μ v hv => by
      change V.weightScalar _ v ∈ _
      rw [V.weightScalar_apply _ hv]; exact Submodule.smul_mem _ _ hv)
    isEmptyElim isEmptyElim

theorem cartanTwist_apply (V : WeightRepresentation R q) {μ : X} {v : V.space}
    (hv : v ∈ V.weightSpace μ) :
    (cartanTwist κ V).hom.toLinearMap v = (κ μ μ : S) • v :=
  V.weightScalar_apply _ hv

/-- For a symmetric bicharacter the twist `κ(μ, μ)` is a ribbon structure. -/
@[implicit_reducible]
def cartanRibbon [IsClosedUnderRightDuals P] (hsymm : ∀ μ ν, κ μ ν = κ ν μ) :
    letI := cartanBraided P κ hl hr
    letI := DualClosed.rightRigidCategory P
    RibbonCategory P.FullSubcategory :=
  letI := cartanBraided P κ hl hr
  letI := DualClosed.rightRigidCategory P
  { twist := fun V => ObjectProperty.isoMk _ (cartanTwist κ V.obj)
    twist_naturality := fun {V W} f => ObjectProperty.hom_ext _ (WeightRepresentation.hom_ext
      (V.obj.ext_weight fun μ v hv => by
        change (cartanTwist κ W.obj).hom.toLinearMap (f.hom.toLinearMap v) =
          f.hom.toLinearMap ((cartanTwist κ V.obj).hom.toLinearMap v)
        rw [cartanTwist_apply κ _ (f.hom.map_mem μ v hv), cartanTwist_apply κ _ hv, map_smul]))
    twist_tensor := fun V W => ObjectProperty.hom_ext _ (WeightRepresentation.hom_ext
      (V.obj.ext_tensor W.obj fun μ ν v hv w hw => by
        change (cartanTwist κ (tensor V.obj W.obj)).hom.toLinearMap (v ⊗ₜ w) =
          TensorProduct.map (cartanTwist κ V.obj).hom.toLinearMap
            (cartanTwist κ W.obj).hom.toLinearMap
            (cartanSwap κ W.obj V.obj
              (cartanSwap κ V.obj W.obj (v ⊗ₜ w)))
        rw [cartanTwist_apply κ (tensor V.obj W.obj)
          (V.obj.tmul_mem_tensorWeightSpace W.obj hv hw), cartanSwap_tmul _ _ _ hv hw, map_smul,
          cartanSwap_tmul _ _ _ hw hv, map_smul, map_smul, TensorProduct.map_tmul,
          cartanTwist_apply κ _ hv, cartanTwist_apply κ _ hw, TensorProduct.smul_tmul_smul,
          smul_smul, smul_smul]
        simp only [hl, hr, Units.val_mul, hsymm ν μ]
        congr 1
        ring))
    twist_rightDual := fun V => ObjectProperty.hom_ext _ (WeightRepresentation.hom_ext
      (V.obj.dual.ext_weight fun μ φ hφ => V.obj.ext_weight fun ν v hv => by
        change DFunLike.coe (F := Module.Dual _ V.obj.space)
          ((cartanTwist κ V.obj.dual).hom.toLinearMap φ) v =
          DFunLike.coe (F := Module.Dual _ V.obj.space)
            (((cartanTwist κ V.obj).hom)ᘁ.toLinearMap φ) v
        rw [rightAdjointMate_apply, cartanTwist_apply κ _ hv,
          cartanTwist_apply κ V.obj.dual hφ, map_smul, LinearMap.smul_apply]
        rcases eq_or_ne ν (-μ) with rfl | h
        · simp [cartan_neg_neg κ hl hr]
        · simp [V.obj.mem_dualWeightSpace.1 hφ ν h v hv])) }

end Structures

end WeightRepresentation

end Canon

end

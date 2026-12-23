import Canon.Other.Proofs.Algebra.MoritaBicategory.Context
import Canon.Other.Proofs.Lemmas.Category.FrobeniusTriple

/-!
# Transfer of bicentral tensors along Morita contexts

A bicentral tensor passes along a Morita context by tensoring with the bimodules of the context:
its bimodule map is evaluated at the element representing `1`.
-/

open CategoryTheory Bicategory
open scoped TensorProduct

universe u

namespace Canon

variable {k : Type u} [CommRing k]

namespace Alg2

variable {A B : Alg2 k} (f : A ≌ B)

/-- A linear map of `A ⊗ A` after right multiplication of the first factor. -/
lemma map_comp_mulRight {M N : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (φ : A →ₗ[k] M) (ψ : A →ₗ[k] N) (a : A) (e : A ⊗[k] A) :
    TensorProduct.map (φ.comp (LinearMap.mulRight k a)) ψ e =
      TensorProduct.map φ ψ (e * (a ⊗ₜ 1)) := by
  induction e using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]

/-- A linear map of `A ⊗ A` after left multiplication of the first factor. -/
lemma map_comp_mulLeft {M N : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (φ : A →ₗ[k] M) (ψ : A →ₗ[k] N) (a : A) (e : A ⊗[k] A) :
    TensorProduct.map (φ.comp (LinearMap.mulLeft k a)) ψ e =
      TensorProduct.map φ ψ ((a ⊗ₜ 1) * e) := by
  induction e using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]

/-- A linear map of `A ⊗ A` after left multiplication of the second factor. -/
lemma map_comp_mulLeft_right {M N : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (φ : A →ₗ[k] M) (ψ : A →ₗ[k] N) (a : A) (e : A ⊗[k] A) :
    TensorProduct.map φ (ψ.comp (LinearMap.mulLeft k a)) e =
      TensorProduct.map φ ψ ((1 ⊗ₜ a) * e) := by
  induction e using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]

/-- A linear map of `A ⊗ A` after right multiplication of the second factor. -/
lemma map_comp_mulRight_right {M N : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (φ : A →ₗ[k] M) (ψ : A →ₗ[k] N) (a : A) (e : A ⊗[k] A) :
    TensorProduct.map φ (ψ.comp (LinearMap.mulRight k a)) e =
      TensorProduct.map φ ψ (e * (1 ⊗ₜ a)) := by
  induction e using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]

/-- The element of the composite bimodule that represents `1`. -/
noncomputable def counitRepr : space (f.inv ≫ f.hom) := app f.counit.inv (1 : B)

/-- The element of the target algebra that an element of the composite bimodule represents. -/
noncomputable def counitMap : space (f.inv ≫ f.hom) →ₗ[k] B := app f.counit.hom

/-- `counitMap` on a pure tensor is the pairing. -/
@[simp] lemma counitMap_cmk (m : space f.hom) (n : space f.inv) :
    counitMap f (cmk f.inv f.hom m n) = counitPairing f m n := rfl

/-- `counitRepr` represents `1`. -/
@[simp] lemma counitMap_counitRepr : counitMap f (counitRepr f) = 1 :=
  app_hom_app_inv f.counit (1 : B)

/-- `counitRepr` is central. -/
lemma lact_counitRepr (b : B) :
    lact (f.inv ≫ f.hom) b (counitRepr f) = ract (f.inv ≫ f.hom) (counitRepr f) b :=
  ((app_lact f.counit.inv b (1 : B)).symm.trans
    (congrArg (app f.counit.inv) ((mul_one b).trans (one_mul b).symm))).trans
      (app_ract f.counit.inv (1 : B) b)

/-- The map `x ↦ ⟨m x, n⟩` from `A` to `B`. -/
noncomputable def twistedPairing (m : space f.hom) (n : space f.inv) : A →ₗ[k] B :=
  ((counitPairing f).flip n).comp (ract f.hom m)

/-- `twistedPairing` evaluated. -/
@[simp] lemma twistedPairing_apply (m : space f.hom) (n : space f.inv) (x : A) :
    twistedPairing f m n x = counitPairing f (ract f.hom m x) n := rfl

variable (e : A ⊗[k] A)

/-- For fixed `m` and `n`: the bilinear map `(m', n') ↦ ∑ ⟨m xᵢ, n'⟩ ⊗ ⟨m' yᵢ, n⟩`. -/
noncomputable def transferTensorInner (m : space f.hom) (n : space f.inv) :
    space f.hom →ₗ[k] space f.inv →ₗ[k] B ⊗[k] B :=
  LinearMap.mk₂ k
    (fun m' n' => TensorProduct.map (twistedPairing f m n') (twistedPairing f m' n) e)
    (fun m' m'' n' => by
      rw [show twistedPairing f (m' + m'') n = twistedPairing f m' n + twistedPairing f m'' n from
        LinearMap.ext fun x => by simp, TensorProduct.map_add_right, LinearMap.add_apply])
    (fun c m' n' => by
      rw [show twistedPairing f (c • m') n = c • twistedPairing f m' n from
        LinearMap.ext fun x => by simp, TensorProduct.map_smul_right, LinearMap.smul_apply])
    (fun m' n' n'' => by
      rw [show twistedPairing f m (n' + n'') = twistedPairing f m n' + twistedPairing f m n'' from
        LinearMap.ext fun x => by simp, TensorProduct.map_add_left, LinearMap.add_apply])
    (fun c m' n' => by
      rw [show twistedPairing f m (c • n') = c • twistedPairing f m n' from
        LinearMap.ext fun x => by simp, TensorProduct.map_smul_left, LinearMap.smul_apply])

/-- `transferTensorInner` evaluated. -/
@[simp] lemma transferTensorInner_apply (m : space f.hom) (n : space f.inv) (m' : space f.hom)
    (n' : space f.inv) :
    transferTensorInner f e m n m' n' =
      TensorProduct.map (twistedPairing f m n') (twistedPairing f m' n) e := rfl

variable {e} (he : IsBicentralTensor k e)
include he

/-- `transferTensorInner` is balanced in the second pair. -/
lemma transferTensorInner_balance (m : space f.hom) (n : space f.inv) (m' : space f.hom) (a : A)
    (n' : space f.inv) :
    transferTensorInner f e m n (ract f.hom m' a) n' =
      transferTensorInner f e m n m' (lact f.inv a n') := by
  have h := he 1 a
  rw [show ((1 : A) ⊗ₜ[k] (1 : A)) = 1 from rfl, one_mul, mul_one] at h
  have h₁ : twistedPairing f m (lact f.inv a n') =
      (twistedPairing f m n').comp (LinearMap.mulRight k a) :=
    LinearMap.ext fun x => by simp [ract_mul, counitPairing_balance]
  have h₂ : twistedPairing f (ract f.hom m' a) n =
      (twistedPairing f m' n).comp (LinearMap.mulLeft k a) :=
    LinearMap.ext fun x => by simp [ract_mul]
  rw [transferTensorInner_apply, transferTensorInner_apply, h₁, h₂, map_comp_mulRight,
    map_comp_mulLeft_right, h]

/-- `transferTensorInner` is balanced in the first pair. -/
lemma transferTensorInner_balance_left (m : space f.hom) (a : A) (n : space f.inv)
    (m' : space f.hom) (n' : space f.inv) :
    transferTensorInner f e (ract f.hom m a) n m' n' =
      transferTensorInner f e m (lact f.inv a n) m' n' := by
  have h := he a 1
  rw [show ((1 : A) ⊗ₜ[k] (1 : A)) = 1 from rfl, one_mul, mul_one] at h
  have h₁ : twistedPairing f (ract f.hom m a) n' =
      (twistedPairing f m n').comp (LinearMap.mulLeft k a) :=
    LinearMap.ext fun x => by simp [ract_mul]
  have h₂ : twistedPairing f m' (lact f.inv a n) =
      (twistedPairing f m' n).comp (LinearMap.mulRight k a) :=
    LinearMap.ext fun x => by simp [ract_mul, counitPairing_balance]
  rw [transferTensorInner_apply, transferTensorInner_apply, h₁, h₂, map_comp_mulLeft,
    map_comp_mulRight_right, h]

/-- For fixed `m` and `n`, the descended map of `(m', n') ↦ ∑ ⟨m xᵢ, n'⟩ ⊗ ⟨m' yᵢ, n⟩`. -/
noncomputable def transferTensorOuter :
    space f.hom →ₗ[k] space f.inv →ₗ[k] space (f.inv ≫ f.hom) →ₗ[k] B ⊗[k] B :=
  LinearMap.mk₂ k
    (fun m n => cdesc (f := f.inv) (g := f.hom) (transferTensorInner f e m n)
      (transferTensorInner_balance f he m n))
    (fun m₁ m₂ n => cmk_ext _ _ fun m' n' => by
      simp only [LinearMap.add_apply, cdesc_cmk, transferTensorInner_apply]
      rw [show twistedPairing f (m₁ + m₂) n' = twistedPairing f m₁ n' + twistedPairing f m₂ n'
        from LinearMap.ext fun x => by simp, TensorProduct.map_add_left, LinearMap.add_apply])
    (fun c m n => cmk_ext _ _ fun m' n' => by
      simp only [LinearMap.smul_apply, cdesc_cmk, transferTensorInner_apply]
      rw [show twistedPairing f (c • m) n' = c • twistedPairing f m n'
        from LinearMap.ext fun x => by simp, TensorProduct.map_smul_left, LinearMap.smul_apply])
    (fun m n₁ n₂ => cmk_ext _ _ fun m' n' => by
      simp only [LinearMap.add_apply, cdesc_cmk, transferTensorInner_apply]
      rw [show twistedPairing f m' (n₁ + n₂) = twistedPairing f m' n₁ + twistedPairing f m' n₂
        from LinearMap.ext fun x => by simp, TensorProduct.map_add_right, LinearMap.add_apply])
    (fun c m n => cmk_ext _ _ fun m' n' => by
      simp only [LinearMap.smul_apply, cdesc_cmk, transferTensorInner_apply]
      rw [show twistedPairing f m' (c • n) = c • twistedPairing f m' n
        from LinearMap.ext fun x => by simp, TensorProduct.map_smul_right, LinearMap.smul_apply])

/-- The bimodule map of a bicentral tensor conjugated by a Morita context: the bilinear map sending
`(m ⊗ n, m' ⊗ n')` to `∑ ⟨m xᵢ, n'⟩ ⊗ ⟨m' yᵢ, n⟩`. -/
noncomputable def transferTensorMap :
    space (f.inv ≫ f.hom) →ₗ[k] space (f.inv ≫ f.hom) →ₗ[k] B ⊗[k] B :=
  cdesc (f := f.inv) (g := f.hom) (transferTensorOuter f he) fun m a n =>
    cmk_ext _ _ fun m' n' => by
      simp only [transferTensorOuter, LinearMap.mk₂_apply, cdesc_cmk]
      exact transferTensorInner_balance_left f he m a n m' n'

/-- `transferTensorMap` on pure tensors. -/
@[simp] lemma transferTensorMap_cmk (m : space f.hom) (n : space f.inv) (m' : space f.hom)
    (n' : space f.inv) :
    transferTensorMap f he (cmk f.inv f.hom m n) (cmk f.inv f.hom m' n') =
      TensorProduct.map (twistedPairing f m n') (twistedPairing f m' n) e := by
  rw [transferTensorMap, cdesc_cmk]
  simp [transferTensorOuter]

/-- A bicentral tensor transferred along a Morita context: the value of its bimodule map at the
element representing `1 ⊗ 1`.

-/
noncomputable def transferTensor : B ⊗[k] B :=
  transferTensorMap f he (counitRepr f) (counitRepr f)

omit he

/-- The transferred bimodule map is linear in the left action on its first argument. -/
lemma transferTensorMap_lact {e : A ⊗[k] A} (he : IsBicentralTensor k e) (w : B)
    (z z' : space (f.inv ≫ f.hom)) :
    transferTensorMap f he (lact (f.inv ≫ f.hom) w z) z' =
      (w ⊗ₜ[k] 1) * transferTensorMap f he z z' := by
  induction z using cmk_induction with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, mul_add]
  | tmul m n =>
    induction z' using cmk_induction with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, mul_add]
    | tmul m' n' =>
      rw [lact_cmk, transferTensorMap_cmk, transferTensorMap_cmk]
      clear he
      induction e using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [ract_lact, counitPairing_lact]
      | add x y hx hy => simp only [map_add, mul_add, hx, hy]

/-- The transferred bimodule map carries the right action on its first argument to right
multiplication of the second factor. -/
lemma transferTensorMap_ract {e : A ⊗[k] A} (he : IsBicentralTensor k e) (w : B)
    (z z' : space (f.inv ≫ f.hom)) :
    transferTensorMap f he (ract (f.inv ≫ f.hom) z w) z' =
      transferTensorMap f he z z' * ((1 : B) ⊗ₜ[k] w) := by
  induction z using cmk_induction with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, add_mul]
  | tmul m n =>
    induction z' using cmk_induction with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, add_mul]
    | tmul m' n' =>
      rw [ract_cmk, transferTensorMap_cmk, transferTensorMap_cmk]
      clear he
      induction e using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [counitPairing_ract]
      | add x y hx hy => simp only [map_add, add_mul, hx, hy]

end Alg2

end Canon

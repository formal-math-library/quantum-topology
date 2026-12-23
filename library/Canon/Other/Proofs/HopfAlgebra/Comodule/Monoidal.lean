import Canon.Other.Proofs.HopfAlgebra.Comodule.Abelian
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The tensor product of comodules

For a bialgebra `H` the finite-dimensional right comodules form a monoidal category: the coaction
on `V ⊗ W` is `v ⊗ w ↦ ∑ v₀ ⊗ w₀ ⊗ v₁ w₁` and the unit object is the field with `1 ↦ 1 ⊗ 1`.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

namespace Canon.FDComodule

universe v u

variable {k : Type u} [Field k]

section Combine

variable (V W : Type u) [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (A : Type v) [Ring A] [Algebra k A]

/-- The map `(v ⊗ a, w ⊗ b) ↦ (v ⊗ w) ⊗ ab`. -/
def combine : (V ⊗[k] A) ⊗[k] (W ⊗[k] A) →ₗ[k] (V ⊗[k] W) ⊗[k] A :=
  (LinearMap.mul' k A).lTensor (V ⊗[k] W) ∘ₗ
    (TensorProduct.tensorTensorTensorComm k V A W A).toLinearMap

variable {V W A}

theorem combine_tmul (v : V) (a : A) (w : W) (b : A) :
    combine V W A ((v ⊗ₜ[k] a) ⊗ₜ[k] (w ⊗ₜ[k] b)) = (v ⊗ₜ[k] w) ⊗ₜ[k] (a * b) := by
  simp [combine]

theorem combine_rTensor {V' W' : Type u} [AddCommGroup V'] [Module k V'] [AddCommGroup W']
    [Module k W'] (f : V →ₗ[k] V') (g : W →ₗ[k] W') (x : V ⊗[k] A) (y : W ⊗[k] A) :
    combine V' W' A (f.rTensor A x ⊗ₜ[k] g.rTensor A y) =
      (TensorProduct.map f g).rTensor A (combine V W A (x ⊗ₜ[k] y)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [map_add, TensorProduct.add_tmul, h₁, h₂]
  | tmul v a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, h₁, h₂]
    | tmul w b => simp [combine_tmul]

theorem lTensor_combine {B : Type v} [Ring B] [Algebra k B] (φ : A →ₐ[k] B) (x : V ⊗[k] A)
    (y : W ⊗[k] A) :
    φ.toLinearMap.lTensor (V ⊗[k] W) (combine V W A (x ⊗ₜ[k] y)) =
      combine V W B (φ.toLinearMap.lTensor V x ⊗ₜ[k] φ.toLinearMap.lTensor W y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [map_add, TensorProduct.add_tmul, h₁, h₂]
  | tmul v a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, h₁, h₂]
    | tmul w b => simp [combine_tmul]

theorem rid_lTensor_combine (φ : A →ₐ[k] k) (x : V ⊗[k] A) (y : W ⊗[k] A) :
    TensorProduct.rid k (V ⊗[k] W)
        (φ.toLinearMap.lTensor (V ⊗[k] W) (combine V W A (x ⊗ₜ[k] y))) =
      TensorProduct.rid k V (φ.toLinearMap.lTensor V x) ⊗ₜ[k]
        TensorProduct.rid k W (φ.toLinearMap.lTensor W y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [map_add, TensorProduct.add_tmul, h₁, h₂]
  | tmul v a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, h₁, h₂]
    | tmul w b => simp [combine_tmul, TensorProduct.smul_tmul, smul_smul, mul_comm]

theorem assoc_combine_tmul (x : V ⊗[k] A) (y : W ⊗[k] A) (a b : A) :
    TensorProduct.assoc k (V ⊗[k] W) A A (combine V W A (x ⊗ₜ[k] y) ⊗ₜ[k] (a * b)) =
      combine V W (A ⊗[k] A) (TensorProduct.assoc k V A A (x ⊗ₜ[k] a) ⊗ₜ[k]
        TensorProduct.assoc k W A A (y ⊗ₜ[k] b)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [map_add, TensorProduct.add_tmul, h₁, h₂]
  | tmul v a' =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y₁ y₂ h₁ h₂ =>
      simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul, h₁, h₂]
    | tmul w b' => simp [combine_tmul]

end Combine

variable {H : Type v} [Ring H] [Bialgebra k H]

/-- The tensor product of two comodules, with coaction `v ⊗ w ↦ ∑ v₀ ⊗ w₀ ⊗ v₁ w₁`.

-/
def tensor (V W : FDComodule k H) : FDComodule k H where
  carrier := FGModuleCat.of k (V ⊗[k] W)
  coact := combine V W H ∘ₗ TensorProduct.map V.coact W.coact
  coassoc := by
    refine TensorProduct.ext' fun v w => ?_
    have hv := LinearMap.congr_fun V.coassoc v
    have hw := LinearMap.congr_fun W.coassoc w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hv hw
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe]
    refine Eq.trans ?_
      (lTensor_combine (Bialgebra.comulAlgHom k H) (V.coact v) (W.coact w)).symm
    refine Eq.trans ?_ (congrArg₂ (fun a b => combine V W (H ⊗[k] H) (a ⊗ₜ[k] b)) hv hw)
    generalize V.coact v = x
    generalize W.coact w = y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => simp only [map_add, TensorProduct.add_tmul, h₁, h₂]
    | tmul a h =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y₁ y₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, h₁, h₂]
      | tmul b l =>
        rw [combine_tmul]
        exact assoc_combine_tmul (V.coact a) (W.coact b) h l
  counit := by
    refine TensorProduct.ext' fun v w => ?_
    have hv := LinearMap.congr_fun V.counit v
    have hw := LinearMap.congr_fun W.counit w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply] at hv hw
    exact (rid_lTensor_combine (Bialgebra.counitAlgHom k H) (V.coact v) (W.coact w)).trans
      (congrArg₂ (fun a b => a ⊗ₜ[k] b) hv hw)

theorem tensor_coact_tmul (V W : FDComodule k H) (v : V) (w : W) :
    (tensor V W).coact (v ⊗ₜ[k] w) = combine V W H (V.coact v ⊗ₜ[k] W.coact w) := rfl

/-- The unit comodule: the field with `1 ↦ 1 ⊗ 1`. -/
def unit : FDComodule k H where
  carrier := FGModuleCat.of k k
  coact := (TensorProduct.mk k k H).flip 1
  coassoc := LinearMap.ext_ring (by
    simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def])
  counit := LinearMap.ext_ring (by simp)

/-- The tensor product of two maps of comodules. -/
def mapTensor {V V' W W' : FDComodule k H} (f : V ⟶ V') (g : W ⟶ W') :
    tensor V W ⟶ tensor V' W' :=
  ⟨TensorProduct.map f.hom g.hom, TensorProduct.ext' fun v w => by
    change combine V' W' H (V'.coact (f.hom v) ⊗ₜ[k] W'.coact (g.hom w)) =
      (TensorProduct.map f.hom g.hom).rTensor H (combine V W H (V.coact v ⊗ₜ[k] W.coact w))
    rw [comm_apply, comm_apply, combine_rTensor]⟩

/-- The associativity isomorphism of vector spaces is a map of comodules. -/
def assocIso (U V W : FDComodule k H) : tensor (tensor U V) W ≅ tensor U (tensor V W) :=
  isoMk (TensorProduct.assoc k U V W) <| TensorProduct.ext_threefold fun u v w => by
    change combine U (V ⊗[k] W) H
        (U.coact u ⊗ₜ[k] combine V W H (V.coact v ⊗ₜ[k] W.coact w)) =
      (TensorProduct.assoc k U V W).toLinearMap.rTensor H
        (combine (U ⊗[k] V) W H (combine U V H (U.coact u ⊗ₜ[k] V.coact v) ⊗ₜ[k] W.coact w))
    generalize U.coact u = x
    generalize V.coact v = y
    generalize W.coact w = z
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => simp only [map_add, TensorProduct.add_tmul, h₁, h₂]
    | tmul a h =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y₁ y₂ h₁ h₂ =>
        simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul, h₁, h₂]
      | tmul b l =>
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add z₁ z₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, h₁, h₂]
        | tmul c m => simp [combine_tmul, mul_assoc]

/-- The left unit isomorphism of vector spaces is a map of comodules. -/
def leftUnitIso (V : FDComodule k H) : tensor unit V ≅ V :=
  isoMk (TensorProduct.lid k V) <| TensorProduct.ext' fun (r : k) v => by
    change V.coact (r • v) = (TensorProduct.lid k V).toLinearMap.rTensor H
      (combine k V H ((r ⊗ₜ[k] (1 : H)) ⊗ₜ[k] V.coact v))
    rw [map_smul]
    generalize V.coact v = y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, smul_add, h₁, h₂]
    | tmul b l => simp [combine_tmul, TensorProduct.smul_tmul']

/-- The right unit isomorphism of vector spaces is a map of comodules. -/
def rightUnitIso (V : FDComodule k H) : tensor V unit ≅ V :=
  isoMk (TensorProduct.rid k V) <| TensorProduct.ext' fun v (r : k) => by
    change V.coact (r • v) = (TensorProduct.rid k V).toLinearMap.rTensor H
      (combine V k H (V.coact v ⊗ₜ[k] (r ⊗ₜ[k] (1 : H))))
    rw [map_smul]
    generalize V.coact v = y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp only [map_add, TensorProduct.add_tmul, smul_add, h₁, h₂]
    | tmul b l => simp [combine_tmul, TensorProduct.smul_tmul']

instance : MonoidalCategoryStruct (FDComodule k H) where
  tensorObj := tensor
  tensorUnit := unit
  whiskerLeft V _ _ f := mapTensor (𝟙 V) f
  whiskerRight f W := mapTensor f (𝟙 W)
  tensorHom := mapTensor
  associator := assocIso
  leftUnitor := leftUnitIso
  rightUnitor := rightUnitIso

theorem tensorHom_hom {V V' W W' : FDComodule k H} (f : V ⟶ V') (g : W ⟶ W') :
    (f ⊗ₘ g).hom = TensorProduct.map f.hom g.hom := rfl

theorem whiskerLeft_hom (V : FDComodule k H) {W W' : FDComodule k H} (g : W ⟶ W') :
    (V ◁ g).hom = g.hom.lTensor V := rfl

theorem whiskerRight_hom {V V' : FDComodule k H} (f : V ⟶ V') (W : FDComodule k H) :
    (f ▷ W).hom = f.hom.rTensor W := rfl

/-- Finite-dimensional comodules over a bialgebra form a monoidal category. -/
instance : MonoidalCategory (FDComodule k H) :=
  .ofTensorHom (C := FDComodule k H)
    (id_tensorHom_id := fun _ _ => Hom.ext TensorProduct.map_id)
    (id_tensorHom := fun _ _ _ _ => Hom.ext rfl)
    (tensorHom_id := fun _ _ => Hom.ext rfl)
    (tensorHom_comp_tensorHom := fun _ _ _ _ => Hom.ext (TensorProduct.map_comp _ _ _ _).symm)
    (associator_naturality := fun _ _ _ => Hom.ext (TensorProduct.ext_threefold fun _ _ _ => rfl))
    (leftUnitor_naturality :=
      fun f => Hom.ext (TensorProduct.ext' fun (r : k) v => (map_smul f.hom r v).symm))
    (rightUnitor_naturality := fun f =>
      Hom.ext (TensorProduct.ext' fun v (r : k) => (map_smul f.hom r v).symm))
    (pentagon := fun _ _ _ _ => Hom.ext (TensorProduct.ext_fourfold fun _ _ _ _ => rfl))
    (triangle := fun V W => Hom.ext (TensorProduct.ext_threefold fun v (r : k) w =>
      (TensorProduct.smul_tmul r v w).symm))

instance : MonoidalPreadditive (FDComodule k H) where
  whiskerLeft_zero := Hom.ext (LinearMap.lTensor_zero _)
  zero_whiskerRight := Hom.ext (LinearMap.rTensor_zero _)
  whiskerLeft_add _ _ := Hom.ext (LinearMap.lTensor_add _ _ _)
  add_whiskerRight _ _ := Hom.ext (LinearMap.rTensor_add _ _ _)

instance : MonoidalLinear k (FDComodule k H) where
  whiskerLeft_smul _ _ _ _ _ := Hom.ext (LinearMap.lTensor_smul _ _ _)
  smul_whiskerRight _ _ _ _ _ := Hom.ext (LinearMap.rTensor_smul _ _ _)

end Canon.FDComodule

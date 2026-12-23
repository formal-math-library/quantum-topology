import Canon.Other.Proofs.AlgebraicGroup.Representation
import Canon.Other.Proofs.Lemmas.AlgebraicGroup.TrivialRepresentations
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Tensor products of algebraic representations

A group functor acts on `R ⊗ (V ⊗ W) = (R ⊗ V) ⊗_R (R ⊗ W)` through both factors. This is functorial
and has the associativity, unit and symmetry isomorphisms of modules, and restriction along a map of
group functors commutes with it on the nose.
-/

open CategoryTheory TensorProduct
open TensorProduct.AlgebraTensorModule (distribBaseChange)

noncomputable section

namespace Canon.AlgebraicRep

universe u

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- An isomorphism of modules which commutes with the actions is one of representations. -/
@[simps]
def isoMk {V W : AlgebraicRep G} (e : V.module ≃ₗ[k] W.module)
    (h : ∀ (R : CommAlgCat.{u} k) (g : G.obj R) (x : R ⊗[k] V.module),
      e.toLinearMap.lTensor R (V.action R g x) = W.action R g (e.toLinearMap.lTensor R x)) :
    V ≅ W where
  hom := ⟨e.toLinearMap, h⟩
  inv := ⟨e.symm.toLinearMap, fun R g x ↦ (e.lTensor R).injective (by
    have := h R g (e.symm.toLinearMap.lTensor R x)
    rw [← LinearMap.lTensor_comp_apply, LinearEquiv.comp_symm, LinearMap.lTensor_id,
      LinearMap.id_apply] at this
    change e.toLinearMap.lTensor R _ = e.toLinearMap.lTensor R _
    rw [this, ← LinearMap.lTensor_comp_apply, LinearEquiv.comp_symm, LinearMap.lTensor_id,
      LinearMap.id_apply])⟩
  hom_inv_id := hom_ext (LinearMap.ext fun v ↦ e.symm_apply_apply v)
  inv_hom_id := hom_ext (LinearMap.ext fun v ↦ e.apply_symm_apply v)

section Distrib

variable {R S : CommAlgCat.{u} k} {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

/-- Change of algebra on the product of two extensions of scalars. -/
theorem rTensor_distribBaseChange_symm (f : R ⟶ S) (x : R ⊗[k] V) (y : R ⊗[k] W) :
    f.hom.toLinearMap.rTensor _ ((distribBaseChange k R V W).symm (x ⊗ₜ y)) =
      (distribBaseChange k S V W).symm
        (f.hom.toLinearMap.rTensor V x ⊗ₜ f.hom.toLinearMap.rTensor W y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [add_tmul, map_add, hx, hx']
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [tmul_add, map_add, hy, hy']
    | tmul b w => simp

/-- Two additive maps out of `R ⊗ (V ⊗ W)` agree if they agree on products of elements of
`R ⊗ V` and `R ⊗ W`. -/
theorem distribBaseChange_induction {p : R ⊗[k] (V ⊗[k] W) → Prop} (zero : p 0)
    (tmul : ∀ x y, p ((distribBaseChange k R V W).symm (x ⊗ₜ y)))
    (add : ∀ x y, p x → p y → p (x + y)) (z : R ⊗[k] (V ⊗[k] W)) : p z := by
  rw [← (distribBaseChange k R V W).symm_apply_apply z]
  induction distribBaseChange k R V W z using TensorProduct.induction_on with
  | zero => simpa using zero
  | tmul x y => exact tmul x y
  | add x y hx hy => simpa only [map_add] using add _ _ hx hy

end Distrib

variable (V W : AlgebraicRep G)

/-- The action of a point on both factors of `R ⊗ (V ⊗ W)`. -/
def tensorAction (R : CommAlgCat.{u} k) :
    G.obj R →* (R ⊗[k] (V.module ⊗[k] W.module) ≃ₗ[R] R ⊗[k] (V.module ⊗[k] W.module)) where
  toFun g := distribBaseChange k R V.module W.module ≪≫ₗ
    TensorProduct.congr (V.action R g) (W.action R g) ≪≫ₗ
      (distribBaseChange k R V.module W.module).symm
  map_one' := by
    refine LinearEquiv.ext fun z ↦ ?_
    simp [LinearEquiv.one_eq_refl]
  map_mul' g h := by
    refine LinearEquiv.ext fun z ↦ ?_
    simp [TensorProduct.congr_mul, LinearEquiv.mul_apply]

@[simp]
theorem tensorAction_symm_tmul (R : CommAlgCat.{u} k) (g : G.obj R) (x : R ⊗[k] V.module)
    (y : R ⊗[k] W.module) :
    tensorAction V W R g ((distribBaseChange k R V.module W.module).symm (x ⊗ₜ y)) =
      (distribBaseChange k R V.module W.module).symm (V.action R g x ⊗ₜ W.action R g y) := by
  simp [tensorAction]

/-- The tensor product of two representations. -/
def tensor : AlgebraicRep G where
  module := ModuleCat.of k (V.module ⊗[k] W.module)
  action := tensorAction V W
  natural {R S} f g z := by
    induction z using distribBaseChange_induction with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      simp only [tensorAction_symm_tmul, rTensor_distribBaseChange_symm, V.natural, W.natural]

variable {V W}

/-- A map out of a tensor product commutes with an action if it does so on products of elements
of the two extensions of scalars. -/
theorem tensor_comm_of_tmul {X : Type u} [AddCommGroup X] [Module k X] {R : CommAlgCat.{u} k}
    (g : G.obj R) (φ : V.module ⊗[k] W.module →ₗ[k] X) (ψ : R ⊗[k] X →ₗ[R] R ⊗[k] X)
    (h : ∀ x y, φ.lTensor R
      ((distribBaseChange k R V.module W.module).symm (V.action R g x ⊗ₜ W.action R g y)) =
        ψ (φ.lTensor R ((distribBaseChange k R V.module W.module).symm (x ⊗ₜ y))))
    (z : R ⊗[k] (V.module ⊗[k] W.module)) :
    φ.lTensor R (tensorAction V W R g z) = ψ (φ.lTensor R z) := by
  induction z using distribBaseChange_induction with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => rw [tensorAction_symm_tmul, h]

/-- A map on each factor of the extensions of scalars is one on the product. -/
theorem lTensor_distribBaseChange_symm {V' W' : Type u} [AddCommGroup V'] [Module k V']
    [AddCommGroup W'] [Module k W'] (R : CommAlgCat.{u} k) (f : V.module →ₗ[k] V')
    (g : W.module →ₗ[k] W') (x : R ⊗[k] V.module) (y : R ⊗[k] W.module) :
    (TensorProduct.map f g).lTensor R ((distribBaseChange k R V.module W.module).symm (x ⊗ₜ y)) =
      (distribBaseChange k R V' W').symm (f.lTensor R x ⊗ₜ g.lTensor R y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [add_tmul, map_add, hx, hx']
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [tmul_add, map_add, hy, hy']
    | tmul b w => simp

/-- The tensor product of two maps of representations. -/
def tensorMap {V' W' : AlgebraicRep G} (f : V ⟶ V') (g : W ⟶ W') :
    tensor V W ⟶ tensor V' W' :=
  ⟨TensorProduct.map f.hom g.hom,
    fun R a ↦ tensor_comm_of_tmul a _ (tensorAction V' W' R a).toLinearMap fun x y ↦ by
      simp only [LinearEquiv.coe_toLinearMap, lTensor_distribBaseChange_symm,
        tensorAction_symm_tmul, f.comm, g.comm]⟩

@[simp]
theorem tensorMap_hom {V' W' : AlgebraicRep G} (f : V ⟶ V') (g : W ⟶ W') :
    (tensorMap f g).hom = TensorProduct.map f.hom g.hom :=
  rfl

variable (G) in
/-- The tensor product as a functor of both factors. -/
@[simps]
def tensorFunctor : AlgebraicRep G ⥤ AlgebraicRep G ⥤ AlgebraicRep G where
  obj V :=
    { obj := fun W ↦ tensor V W
      map := fun g ↦ tensorMap (𝟙 V) g
      map_id := fun W ↦ hom_ext TensorProduct.map_id
      map_comp := fun f g ↦ hom_ext (TensorProduct.ext' fun _ _ ↦ rfl) }
  map f := { app := fun W ↦ tensorMap f (𝟙 W)
             naturality := fun _ _ g ↦ hom_ext (TensorProduct.ext' fun _ _ ↦ rfl) }
  map_id V := NatTrans.ext (funext fun W ↦ hom_ext TensorProduct.map_id)
  map_comp f g := NatTrans.ext (funext fun W ↦ hom_ext (TensorProduct.ext' fun _ _ ↦ rfl))

/-- Restriction commutes with tensor products. -/
theorem restrict_tensor {H : CommAlgCat.{u} k ⥤ GrpCat.{u}} (α : H ⟶ G) (V W : AlgebraicRep G) :
    (restrict α).obj (tensor V W) = tensor ((restrict α).obj V) ((restrict α).obj W) :=
  rfl

variable (V W)

/-- The associator of representations. -/
def tensorAssoc (U : AlgebraicRep G) : tensor (tensor U V) W ≅ tensor U (tensor V W) :=
  isoMk (TensorProduct.assoc k U.module V.module W.module) fun R g z ↦ by
    have key : ∀ x y w, (TensorProduct.assoc k U.module V.module W.module).toLinearMap.lTensor R
        ((distribBaseChange k R (U.module ⊗[k] V.module) W.module).symm
          ((distribBaseChange k R U.module V.module).symm (x ⊗ₜ y) ⊗ₜ w)) =
        (distribBaseChange k R U.module (V.module ⊗[k] W.module)).symm
          (x ⊗ₜ (distribBaseChange k R V.module W.module).symm (y ⊗ₜ w)) := by
      intro x y w
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x x' hx hx' => simp only [add_tmul, map_add, hx, hx']
      | tmul a u =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add y y' hy hy' => simp only [tmul_add, add_tmul, map_add, hy, hy']
        | tmul b v =>
          induction w using TensorProduct.induction_on with
          | zero => simp
          | add w w' hw hw' => simp only [tmul_add, map_add, hw, hw']
          | tmul c w => simp [mul_assoc]
    refine tensor_comm_of_tmul (V := tensor U V) g _
      (tensorAction U (tensor V W) R g).toLinearMap (fun x w ↦ ?_) z
    change R ⊗[k] (U.module ⊗[k] V.module) at x
    let φ : (U.module ⊗[k] V.module) ⊗[k] W.module →ₗ[k] U.module ⊗[k] (V.module ⊗[k] W.module) :=
      (TensorProduct.assoc k U.module V.module W.module).toLinearMap
    let ψ : R ⊗[k] (U.module ⊗[k] (V.module ⊗[k] W.module)) →ₗ[R]
        R ⊗[k] (U.module ⊗[k] (V.module ⊗[k] W.module)) :=
      (tensorAction U (tensor V W) R g).toLinearMap
    change φ.lTensor R ((distribBaseChange k R (U.module ⊗[k] V.module) W.module).symm
        (tensorAction U V R g x ⊗ₜ W.action R g w)) = ψ
            (φ.lTensor R ((distribBaseChange k R (U.module ⊗[k] V.module) W.module).symm (x ⊗ₜ w)))
    induction x using distribBaseChange_induction with
    | zero => simp only [map_zero, zero_tmul]
    | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
    | tmul x y =>
      rw [tensorAction_symm_tmul]
      erw [key, key, tensorAction_symm_tmul]
      congr 2
      exact (tensorAction_symm_tmul V W R g y w).symm

/-- The trivial representation on the ground ring is a left unit. -/
def tensorLeftUnit : tensor (trivial G (ModuleCat.of k k)) V ≅ V :=
  isoMk (TensorProduct.lid k V.module) fun R g z ↦ by
    have key : ∀ (x : R ⊗[k] k) y, (TensorProduct.lid k V.module).toLinearMap.lTensor R
        ((distribBaseChange k R k V.module).symm (x ⊗ₜ y)) =
        AlgebraTensorModule.rid k R R x • y := by
      intro x y
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x x' hx hx' => simp only [add_tmul, map_add, add_smul, hx, hx']
      | tmul a c =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add y y' hy hy' => simp only [tmul_add, map_add, smul_add, hy, hy']
        | tmul b v =>
          simp only [AlgebraTensorModule.distribBaseChange_symm_tmul, LinearMap.lTensor_tmul,
            LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, AlgebraTensorModule.rid_tmul,
            smul_tmul', smul_eq_mul, Algebra.smul_mul_assoc]
          exact (smul_tmul c (a * b) v).symm
    refine tensor_comm_of_tmul (V := trivial G (ModuleCat.of k k)) g _
      (V.action R g).toLinearMap (fun x y ↦ ?_) z
    erw [key, key, map_smul]
    rfl

/-- Tensor products of representations are symmetric. -/
def tensorComm : tensor V W ≅ tensor W V :=
  isoMk (TensorProduct.comm k V.module W.module) fun R g z ↦ by
    have key : ∀ x y, (TensorProduct.comm k V.module W.module).toLinearMap.lTensor R
        ((distribBaseChange k R V.module W.module).symm (x ⊗ₜ y)) =
        (distribBaseChange k R W.module V.module).symm (y ⊗ₜ x) := by
      intro x y
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x x' hx hx' => simp only [add_tmul, tmul_add, map_add, hx, hx']
      | tmul a v =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add y y' hy hy' => simp only [add_tmul, tmul_add, map_add, hy, hy']
        | tmul b w => simp [mul_comm]
    refine tensor_comm_of_tmul g _ (tensorAction W V R g).toLinearMap (fun x y ↦ ?_) z
    rw [key, key, LinearEquiv.coe_toLinearMap, tensorAction_symm_tmul]

end Canon.AlgebraicRep

end

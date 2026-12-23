import Canon.Other.Proofs.Lemmas.AlgebraicGroup.RepTensor
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterStack.EquivariantModules
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterStack.Points

/-!
# Free equivariant modules

The algebra of homomorphisms is a representation by conjugation, and its tensor product with a
representation is the free equivariant module on it: a left adjoint to forgetting the action.
-/

noncomputable section

open CategoryTheory TensorProduct WithConv
open TensorProduct.AlgebraTensorModule (distribBaseChange)

namespace Canon

universe u

variable {k : Type u} [CommRing k] {O : Type u} [CommRing O] [HopfAlgebra k O]
  {Γ : Type u} [Group Γ]

open HomAlgebra

namespace HomAlgebra

/-- The map of the extended algebra by a point of the group, linear over the scalars. -/
def conjActionMap {R : CommAlgCat.{u} k} (g : (affineGroupPoints k O).obj R) :
    R ⊗[k] HomAlgebra k O Γ →ₗ[R] R ⊗[k] HomAlgebra k O Γ :=
  (conjMap g).toLinearMap.liftBaseChange R

@[simp]
theorem conjActionMap_tmul {R : CommAlgCat.{u} k} (g : (affineGroupPoints k O).obj R) (r : R)
    (a : HomAlgebra k O Γ) : conjActionMap g (r ⊗ₜ a) = r • conjMap g a :=
  LinearMap.liftBaseChange_tmul ..

theorem conjActionMap_eq {R : CommAlgCat.{u} k} (g : (affineGroupPoints k O).obj R)
    (x : R ⊗[k] HomAlgebra k O Γ) :
    conjActionMap g x = (conjSelf g).ringHom.hom x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r a =>
    simp [conjSelf, Algebra.smul_def]

theorem conjActionMap_mul {R : CommAlgCat.{u} k} (g g' : (affineGroupPoints k O).obj R)
    (x : R ⊗[k] HomAlgebra k O Γ) :
    conjActionMap (g * g') x = conjActionMap g (conjActionMap g' x) := by
  rw [conjActionMap_eq, conjActionMap_eq, conjActionMap_eq, conjSelf_mul]
  rfl

theorem conjActionMap_one {R : CommAlgCat.{u} k} (x : R ⊗[k] HomAlgebra k O Γ) :
    conjActionMap (1 : (affineGroupPoints k O).obj R) x = x := by
  rw [conjActionMap_eq, conjSelf_one]
  rfl

variable (k O Γ) in
/-- The algebra of homomorphisms as a representation, by conjugation. -/
abbrev conjRep : AlgebraicRep (affineGroupPoints k O) where
  module := ModuleCat.of k (HomAlgebra k O Γ)
  action R :=
    { toFun := fun g ↦ LinearEquiv.ofLinearMap (conjActionMap g) (conjActionMap g⁻¹)
        (LinearMap.ext fun x ↦ (conjActionMap_mul g g⁻¹ x).symm.trans
          ((congrArg (conjActionMap · x) (mul_inv_cancel g)).trans (conjActionMap_one x)))
        (LinearMap.ext fun x ↦ (conjActionMap_mul g⁻¹ g x).symm.trans
          ((congrArg (conjActionMap · x) (inv_mul_cancel g)).trans (conjActionMap_one x)))
      map_one' := LinearEquiv.ext fun x ↦ conjActionMap_one x
      map_mul' := fun g g' ↦ LinearEquiv.ext fun x ↦ conjActionMap_mul g g' x }
  natural {R S} f g x := by
    change f.hom.toLinearMap.rTensor (HomAlgebra k O Γ) (conjActionMap g x) =
      conjActionMap ((affineGroupPoints k O).map f g)
        (f.hom.toLinearMap.rTensor (HomAlgebra k O Γ) x)
    have h : ∀ y : R ⊗[k] HomAlgebra k O Γ, f.hom.toLinearMap.rTensor (HomAlgebra k O Γ) y =
        Algebra.TensorProduct.map f.hom (AlgHom.id k _) y := fun y ↦ rfl
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r a =>
      rw [LinearMap.rTensor_tmul, conjActionMap_tmul, conjActionMap_tmul, h, ← map_conjMap,
        Algebra.smul_def, Algebra.smul_def, map_mul]
      simp

end HomAlgebra

namespace EquivariantModule

open AlgebraicRep

variable (X : AlgebraicRep (affineGroupPoints k O))

variable (Γ) in
/-- The module of the free equivariant module on a representation. -/
abbrev freeSMul :
    HomAlgebra k O Γ →ₐ[k] Module.End k (HomAlgebra k O Γ ⊗[k] X.module) :=
  Algebra.lsmul k k (HomAlgebra k O Γ ⊗[k] X.module)

theorem baseChangeAction_distrib (R : CommAlgCat.{u} k) (z x : R ⊗[k] HomAlgebra k O Γ)
    (y : R ⊗[k] X.module) :
    baseChangeAction (freeSMul Γ X) R z
        ((distribBaseChange k R (HomAlgebra k O Γ) X.module).symm (x ⊗ₜ y)) =
      (distribBaseChange k R (HomAlgebra k O Γ) X.module).symm ((z * x) ⊗ₜ y) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_mul, add_tmul]
  | tmul r a =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add b c hb hc => simp only [mul_add, add_tmul, map_add, hb, hc]
    | tmul s b =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add c d hc hd => simp only [tmul_add, map_add, hc, hd]
      | tmul t v =>
        simp [TensorProduct.smul_tmul', mul_assoc]

variable (Γ) in
/-- The free equivariant module on a representation. -/
def freeObj : EquivariantModule k O Γ where
  rep := tensor (conjRep k O Γ) X
  smul := freeSMul Γ X
  equivariant R g a v := by
    change HomAlgebra k O Γ ⊗[k] X.module at v
    change tensorAction (conjRep k O Γ) X R g ((1 : R) ⊗ₜ (a • v)) =
      baseChangeAction (freeSMul Γ X) R (conjMap g a)
        (tensorAction (conjRep k O Γ) X R g ((1 : R) ⊗ₜ v))
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v w hv hw => simp only [smul_add, tmul_add, map_add, hv, hw]
    | tmul b w =>
      have h : ∀ c : HomAlgebra k O Γ, (1 : R) ⊗ₜ[k] (c ⊗ₜ[k] w) =
          (distribBaseChange k R (HomAlgebra k O Γ) X.module).symm
            (((1 : R) ⊗ₜ[k] c) ⊗ₜ[R] ((1 : R) ⊗ₜ[k] w)) := fun c ↦ by simp
      rw [TensorProduct.smul_tmul', h, h]
      erw [tensorAction_symm_tmul, tensorAction_symm_tmul, baseChangeAction_distrib]
      change (distribBaseChange k R (HomAlgebra k O Γ) X.module).symm
          (conjActionMap g ((1 : R) ⊗ₜ[k] (a • b)) ⊗ₜ X.action R g (1 ⊗ₜ w)) =
        (distribBaseChange k R (HomAlgebra k O Γ) X.module).symm
          ((conjMap g a * conjActionMap g ((1 : R) ⊗ₜ[k] b)) ⊗ₜ X.action R g (1 ⊗ₜ w))
      simp [smul_eq_mul]

variable (k O Γ)

/-- Free equivariant modules, as a functor. -/
def free : AlgebraicRep (affineGroupPoints k O) ⥤ EquivariantModule k O Γ where
  obj X := freeObj Γ X
  map {X Y} f := ⟨tensorMap (𝟙 _) f, fun a v ↦ by
    change HomAlgebra k O Γ ⊗[k] X.module at v
    change TensorProduct.map LinearMap.id f.hom (a • v) =
      a • TensorProduct.map LinearMap.id f.hom v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v w hv hw => simp only [smul_add, map_add, hv, hw]
    | tmul b w => simp [TensorProduct.smul_tmul']⟩
  map_id X := EquivariantModule.hom_ext TensorProduct.map_id
  map_comp f g := EquivariantModule.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)

instance : (free k O Γ).Additive where
  map_add {X Y f g} := by
    exact EquivariantModule.hom_ext (TensorProduct.map_add_right _ _ _)

variable {k O Γ}

/-- The action of the algebra, as a linear map out of the tensor product. -/
def smulLinear (W : EquivariantModule k O Γ) :
    HomAlgebra k O Γ ⊗[k] W.rep.module →ₗ[k] W.rep.module :=
  TensorProduct.lift W.smul.toLinearMap

theorem smulLinear_distrib (W : EquivariantModule k O Γ) (R : CommAlgCat.{u} k)
    (x : R ⊗[k] HomAlgebra k O Γ) (y : R ⊗[k] W.rep.module) :
    (smulLinear W).lTensor R
        ((distribBaseChange k R (HomAlgebra k O Γ) W.rep.module).symm (x ⊗ₜ y)) =
      baseChangeAction W.smul R x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, add_tmul, LinearMap.add_apply, ha, hb]
  | tmul r a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => simp only [tmul_add, map_add, hc, hd]
    | tmul s v =>
      simp [smulLinear, TensorProduct.smul_tmul']

theorem action_baseChangeAction (W : EquivariantModule k O Γ) (R : CommAlgCat.{u} k)
    (g : (affineGroupPoints k O).obj R) (x : R ⊗[k] HomAlgebra k O Γ)
    (y : R ⊗[k] W.rep.module) :
    W.rep.action R g (baseChangeAction W.smul R x y) =
      baseChangeAction W.smul R (conjActionMap g x) (W.rep.action R g y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul r a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => simp only [map_add, hc, hd]
    | tmul s v =>
      rw [baseChangeAction_tmul, LinearMap.baseChange_tmul, conjActionMap_tmul, map_smul,
        map_smul (baseChangeAction W.smul R), LinearMap.smul_apply,
        show s ⊗ₜ[k] W.smul a v = s • ((1 : R) ⊗ₜ[k] W.smul a v) by
          simp [TensorProduct.smul_tmul'],
        show s ⊗ₜ[k] v = s • ((1 : R) ⊗ₜ[k] v) by simp [TensorProduct.smul_tmul'],
        map_smul, map_smul, map_smul, W.equivariant]

/-- The action of the algebra as a map of representations out of the tensor product. -/
def smulHom (W : EquivariantModule k O Γ) : tensor (conjRep k O Γ) W.rep ⟶ W.rep :=
  ⟨smulLinear W, fun R g z ↦
    tensor_comm_of_tmul (V := conjRep k O Γ) (W := W.rep) g (smulLinear W)
      (W.rep.action R g).toLinearMap
      (fun x y ↦ (smulLinear_distrib W R _ _).trans
        ((action_baseChangeAction W R g x y).symm.trans
          (congrArg (W.rep.action R g) (smulLinear_distrib W R x y).symm))) z⟩

theorem smulLinear_map_smul {Y : Type u} [AddCommGroup Y] [Module k Y]
    (W : EquivariantModule k O Γ) (φ : Y →ₗ[k] W.rep.module) (a : HomAlgebra k O Γ)
    (v : HomAlgebra k O Γ ⊗[k] Y) :
    smulLinear W (TensorProduct.map LinearMap.id φ (a • v)) =
      W.smul a (smulLinear W (TensorProduct.map LinearMap.id φ v)) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add v w hv hw => simp only [smul_add, map_add, hv, hw]
  | tmul b w => simp [smulLinear, TensorProduct.smul_tmul']

/-- The map of equivariant modules out of a free one given by its values on generators. -/
def freeLift {X : AlgebraicRep (affineGroupPoints k O)} {W : EquivariantModule k O Γ}
    (φ : X ⟶ W.rep) : (free k O Γ).obj X ⟶ W where
  hom := tensorMap (𝟙 (conjRep k O Γ)) φ ≫ smulHom W
  map_smul := smulLinear_map_smul W φ.hom

theorem freeLift_tmul {X : AlgebraicRep (affineGroupPoints k O)} {W : EquivariantModule k O Γ}
    (φ : X ⟶ W.rep) (a : HomAlgebra k O Γ) (x : X.module) :
    (freeLift φ).hom.hom (a ⊗ₜ x) = W.smul a (φ.hom x) :=
  rfl

variable (Γ) in
/-- The generators of a free equivariant module. -/
def freeUnit : X ⟶ ((free k O Γ).obj X).rep :=
  ⟨TensorProduct.mk k (HomAlgebra k O Γ) X.module 1, fun R g x ↦ by
    change (TensorProduct.mk k (HomAlgebra k O Γ) X.module 1).lTensor R (X.action R g x) =
      tensorAction (conjRep k O Γ) X R g
        ((TensorProduct.mk k (HomAlgebra k O Γ) X.module 1).lTensor R x)
    have h : ∀ y : R ⊗[k] X.module, (TensorProduct.mk k (HomAlgebra k O Γ) X.module 1).lTensor R y =
        (distribBaseChange k R (HomAlgebra k O Γ) X.module).symm
          (((1 : R) ⊗ₜ[k] (1 : HomAlgebra k O Γ)) ⊗ₜ y) := fun y ↦ by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add c d hc hd => simp only [map_add, tmul_add, hc, hd]
      | tmul t v => simp
    rw [h, h]
    erw [tensorAction_symm_tmul]
    congr 2
    exact ((conjActionMap_tmul g 1 1).trans (by simp [Algebra.TensorProduct.one_def])).symm⟩

variable (k O Γ) in
/-- Free equivariant modules are left adjoint to forgetting the action of the algebra. -/
def freeAdjunction : free k O Γ ⊣ forget k O Γ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X W ↦
        { toFun := fun f ↦ freeUnit Γ X ≫ f.hom
          invFun := freeLift
          left_inv := fun f ↦ by
            refine EquivariantModule.hom_ext (TensorProduct.ext' fun a x ↦ ?_)
            refine (freeLift_tmul _ a x).trans ?_
            refine (f.map_smul a _).symm.trans ?_
            refine congrArg f.hom.hom ?_
            change a • ((1 : HomAlgebra k O Γ) ⊗ₜ[k] x) = a ⊗ₜ[k] x
            simp [TensorProduct.smul_tmul']
          right_inv := fun φ ↦ AlgebraicRep.hom_ext <| LinearMap.ext fun x ↦ by
            refine (freeLift_tmul φ 1 x).trans ?_
            rw [map_one]
            exact rfl }
      homEquiv_naturality_left_symm := fun f g ↦
        EquivariantModule.hom_ext (TensorProduct.ext' fun a x ↦ rfl)
      homEquiv_naturality_right := fun f g ↦ AlgebraicRep.hom_ext rfl }

theorem freeAdjunction_unit (x : X.module) :
    ((freeAdjunction k O Γ).unit.app X).hom x = (1 : HomAlgebra k O Γ) ⊗ₜ x := by
  simp [freeAdjunction]
  rfl

instance : (free k O Γ).IsLeftAdjoint :=
  (freeAdjunction k O Γ).isLeftAdjoint

instance : (forget k O Γ).IsRightAdjoint :=
  (freeAdjunction k O Γ).isRightAdjoint

end EquivariantModule

end Canon

end

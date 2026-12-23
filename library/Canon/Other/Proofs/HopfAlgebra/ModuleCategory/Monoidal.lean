import Canon.Other.Proofs.HopfAlgebra.ModuleCategory.Linear
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The tensor product of finite-dimensional modules over a bialgebra

The tensor product is the tensor product over `k`, with `H` acting through the comultiplication,
and the unit object is `k` with `H` acting through the counit, so that the forgetful functor to
vector spaces is monoidal.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct Coalgebra

namespace Canon.FinDimModule

noncomputable section

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H]

/-- An isomorphism of spaces that commutes with the action is an isomorphism of modules. -/
@[simps]
def isoMk {X Y : FinDimModule k H} (e : X.toFGModuleCat ≅ Y.toFGModuleCat)
    (w : ∀ h, e.hom.hom.hom ∘ₗ X.action h = Y.action h ∘ₗ e.hom.hom.hom) : X ≅ Y where
  hom := ⟨e.hom, w⟩
  inv := ⟨e.inv, fun h => LinearMap.ext fun y => by
    have key := LinearMap.congr_fun (w h) (e.inv.hom.hom y)
    simp only [LinearMap.comp_apply] at key ⊢
    have h₁ : ∀ x, e.inv.hom.hom (e.hom.hom.hom x) = x := fun x =>
      congrArg (fun f => f.hom.hom x) e.hom_inv_id
    have h₂ : ∀ z, e.hom.hom.hom (e.inv.hom.hom z) = z := fun z =>
      congrArg (fun f => f.hom.hom z) e.inv_hom_id
    rw [h₂] at key
    rw [← key, h₁]⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

/-- The action on a tensor product, through the comultiplication. -/
def tensorAction (X Y : FinDimModule k H) : H →ₐ[k] Module.End k (X ⊗[k] Y) :=
  (Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map X.action Y.action)).comp
    (Bialgebra.comulAlgHom k H)

lemma tensorAction_tmul (X Y : FinDimModule k H) (h : H) (x : X) (y : Y) :
    tensorAction X Y h (x ⊗ₜ y) =
      ∑ i ∈ (ℛ k h).index, X.action ((ℛ k h).left i) x ⊗ₜ[k] Y.action ((ℛ k h).right i) y := by
  simp [tensorAction, ← (ℛ k h).eq, Module.endTensorEndAlgHom_apply]

/-- The data of the monoidal structure: tensor product over `k` with action through the
comultiplication, and `k` with action through the counit. -/
instance : MonoidalCategoryStruct (FinDimModule k H) where
  tensorObj X Y := ⟨X.toFGModuleCat ⊗ Y.toFGModuleCat, tensorAction X Y⟩
  tensorUnit := ⟨𝟙_ (FGModuleCat.{u} k),
    (Algebra.ofId k (Module.End k k)).comp (Bialgebra.counitAlgHom k H)⟩
  whiskerLeft X Y₁ Y₂ f := ⟨X.toFGModuleCat ◁ f.hom, fun h => TensorProduct.ext' fun x y => by
    let r := ℛ k h
    show (f.hom.hom.hom.lTensor X) (tensorAction X Y₁ h (x ⊗ₜ y)) =
      tensorAction X Y₂ h (x ⊗ₜ f.hom.hom.hom y)
    rw [tensorAction_tmul X Y₁ h, tensorAction_tmul X Y₂ h, map_sum]
    simp [comm_apply]⟩
  whiskerRight {X₁ X₂} f Y := ⟨f.hom ▷ Y.toFGModuleCat, fun h => TensorProduct.ext' fun x y => by
    let r := ℛ k h
    show (f.hom.hom.hom.rTensor Y) (tensorAction X₁ Y h (x ⊗ₜ y)) =
      tensorAction X₂ Y h (f.hom.hom.hom x ⊗ₜ y)
    rw [tensorAction_tmul X₁ Y h, tensorAction_tmul X₂ Y h, map_sum]
    simp [comm_apply]⟩
  tensorHom {X₁ Y₁ X₂ Y₂} f g := ⟨f.hom ⊗ₘ g.hom, fun h => TensorProduct.ext' fun x y => by
    let r := ℛ k h
    show TensorProduct.map f.hom.hom.hom g.hom.hom.hom (tensorAction X₁ X₂ h (x ⊗ₜ y)) =
      tensorAction Y₁ Y₂ h (f.hom.hom.hom x ⊗ₜ g.hom.hom.hom y)
    rw [tensorAction_tmul X₁ X₂ h, tensorAction_tmul Y₁ Y₂ h, map_sum]
    simp [comm_apply]⟩
  associator X Y Z := isoMk (α_ _ _ _) fun h => TensorProduct.ext_threefold fun x y z => by
    let r := ℛ k h
    let a₁ := fun i => ℛ k (r.left i)
    let a₂ := fun i => ℛ k (r.right i)
    show TensorProduct.assoc k X Y Z
        (tensorAction (⟨X.toFGModuleCat ⊗ Y.toFGModuleCat, tensorAction X Y⟩ : FinDimModule k H) Z h
          ((x ⊗ₜ y) ⊗ₜ z)) =
      tensorAction X (⟨Y.toFGModuleCat ⊗ Z.toFGModuleCat, tensorAction Y Z⟩ : FinDimModule k H) h
        (x ⊗ₜ (y ⊗ₜ z))
    have key := congrArg
      (TensorProduct.map (X.action.toLinearMap.flip x)
        (TensorProduct.map (Y.action.toLinearMap.flip y) (Z.action.toLinearMap.flip z)))
      (Coalgebra.sum_tmul_tmul_eq r a₁ a₂)
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.flip_apply, AlgHom.toLinearMap_apply]
      at key
    rw [tensorAction_tmul _ _ h, tensorAction_tmul _ _ h, map_sum]
    dsimp only
    simp only [fun a => tensorAction_tmul X Y a x y, fun a => tensorAction_tmul Y Z a y z,
      TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
    exact key
  leftUnitor X := isoMk (λ_ _) fun h => TensorProduct.ext' fun c x => by
    let r := ℛ k h
    show TensorProduct.lid k X (tensorAction (⟨𝟙_ (FGModuleCat.{u} k),
      (Algebra.ofId k (Module.End k k)).comp (Bialgebra.counitAlgHom k H)⟩ : FinDimModule k H)
        X h (c ⊗ₜ x)) = X.action h (c • x)
    rw [tensorAction_tmul _ _ h, map_sum, map_smul]
    conv_rhs => rw [← Coalgebra.sum_counit_smul r, map_sum, LinearMap.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [smul_smul, mul_comm c]; rfl
  rightUnitor X := isoMk (ρ_ _) fun h => TensorProduct.ext' fun x c => by
    let r := ℛ k h
    show TensorProduct.rid k X (tensorAction X (⟨𝟙_ (FGModuleCat.{u} k),
      (Algebra.ofId k (Module.End k k)).comp (Bialgebra.counitAlgHom k H)⟩ : FinDimModule k H)
        h (x ⊗ₜ c)) = X.action h (c • x)
    have key : ∑ i ∈ r.index, Coalgebra.counit (R := k) (r.right i) • r.left i = h := by
      simpa only [map_sum, TensorProduct.lift.tmul, LinearMap.flip_apply, LinearMap.lsmul_apply,
        one_smul] using congrArg (TensorProduct.lift (LinearMap.lsmul k H).flip)
          (Coalgebra.sum_tmul_counit_eq r)
    rw [tensorAction_tmul _ _ h, map_sum, map_smul]
    conv_rhs => rw [← key, map_sum, LinearMap.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [smul_smul, mul_comm c]; rfl

/-- The monoidal category of finite-dimensional modules over a bialgebra; forgetting the action
turns its tensor product, unit and coherence maps into those of vector spaces.

-/
instance monoidalCategory : MonoidalCategory (FinDimModule k H) :=
  Monoidal.induced (forget k H)
    { μIso := fun _ _ => Iso.refl _
      εIso := Iso.refl _
      whiskerLeft_eq := fun X _ _ f =>
        ((Category.id_comp _).trans (Category.comp_id _)).symm
      whiskerRight_eq := fun f X =>
        ((Category.id_comp _).trans (Category.comp_id _)).symm
      tensorHom_eq := fun f g => ((Category.id_comp _).trans (Category.comp_id _)).symm
      associator_eq := fun X Y Z => by
        show (α_ X.toFGModuleCat Y.toFGModuleCat Z.toFGModuleCat).hom =
          (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (α_ X.toFGModuleCat Y.toFGModuleCat Z.toFGModuleCat).hom ≫
            (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _
        simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]
      leftUnitor_eq := fun X => by
        show (λ_ X.toFGModuleCat).hom = (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (λ_ X.toFGModuleCat).hom
        simp only [id_tensorHom_id, Category.id_comp]
      rightUnitor_eq := fun X => by
        show (ρ_ X.toFGModuleCat).hom = (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (ρ_ X.toFGModuleCat).hom
        simp only [id_tensorHom_id, Category.id_comp] }

instance : MonoidalPreadditive (FinDimModule k H) where
  whiskerLeft_zero := hom_ext MonoidalPreadditive.whiskerLeft_zero
  zero_whiskerRight := hom_ext MonoidalPreadditive.zero_whiskerRight
  whiskerLeft_add _ _ := hom_ext (MonoidalPreadditive.whiskerLeft_add ..)
  add_whiskerRight _ _ := hom_ext (MonoidalPreadditive.add_whiskerRight ..)

instance : MonoidalLinear k (FinDimModule k H) where
  whiskerLeft_smul X _ _ c f :=
    hom_ext (MonoidalLinear.whiskerLeft_smul X.toFGModuleCat c f.hom)
  smul_whiskerRight c _ _ f X :=
    hom_ext (MonoidalLinear.smul_whiskerRight c f.hom X.toFGModuleCat)

end

end Canon.FinDimModule

import Canon.Other.Proofs.Category.DeligneKellyProduct
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Copowers of objects of a linear category by vector spaces

In a linear category with small coproducts over a field the copower `obj V m` of an object `m` by
a vector space `V` corepresents the linear maps from `V` to the morphisms out of `m`. Copowers
make the category a left and a right module category over vector spaces, by actions which are
linear and cocontinuous in each variable.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon.Copower

universe v u

variable {k : Type v} [Field k] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [HasCoproducts.{v} M]

/-- The copower of an object by a vector space: a coproduct indexed by a basis. -/
noncomputable def obj (V : ModuleCat.{v} k) (m : M) : M :=
  ∐ fun _ : Module.Basis.ofVectorSpaceIndex k V ↦ m

/-- The coprojection at each vector, linearly in the vector. -/
noncomputable def ι (V : ModuleCat.{v} k) (m : M) : V →ₗ[k] (m ⟶ obj V m) :=
  (Module.Basis.ofVectorSpace k V).constr k
    fun i ↦ Sigma.ι (fun _ : Module.Basis.ofVectorSpaceIndex k V ↦ m) i

variable {V W : ModuleCat.{v} k} {m m' X : M}

/-- The coprojection at a vector of the chosen basis is that of the coproduct. -/
theorem ι_basis (i : Module.Basis.ofVectorSpaceIndex k V) :
    ι V m (Module.Basis.ofVectorSpace k V i) =
      (Sigma.ι (fun _ : Module.Basis.ofVectorSpaceIndex k V ↦ m) i :) :=
  Module.Basis.constr_basis _ _ _ _

/-- Morphisms out of a copower agree if they agree after every coprojection. -/
@[ext]
theorem hom_ext {f g : obj V m ⟶ X} (h : ∀ x, ι V m x ≫ f = ι V m x ≫ g) : f = g :=
  Sigma.hom_ext _ _ fun i ↦ by
    have := h (Module.Basis.ofVectorSpace k V i)
    rw [ι_basis] at this
    exact this

/-- The morphism out of a copower given by a linear map. -/
noncomputable def desc (φ : V →ₗ[k] (m ⟶ X)) : obj V m ⟶ X :=
  Sigma.desc fun i ↦ φ (Module.Basis.ofVectorSpace k V i)

/-- A morphism given by a linear map has that map's values at the coprojections. -/
@[reassoc (attr := simp)]
theorem ι_desc (φ : V →ₗ[k] (m ⟶ X)) (x : V) : ι V m x ≫ desc φ = φ x :=
  LinearMap.congr_fun ((Module.Basis.ofVectorSpace k V).ext
    (f₁ := Linear.rightComp k m (desc φ) ∘ₗ ι V m) (f₂ := φ) fun i ↦ by
      rw [LinearMap.comp_apply, ι_basis]
      exact Sigma.ι_desc _ i) x

/-- Morphisms out of a copower are the linear maps into the morphisms out of the object. -/
noncomputable def homEquiv : (obj V m ⟶ X) ≃ₗ[k] (V →ₗ[k] (m ⟶ X)) where
  toFun f := Linear.rightComp k m f ∘ₗ ι V m
  map_add' f g := by ext x; simp
  map_smul' c f := by ext x; simp
  invFun := desc
  left_inv f := by ext x; simp
  right_inv φ := by ext x; simp

/-- The map induced in the vector space. -/
noncomputable def mapLeft (f : V ⟶ W) (m : M) : obj V m ⟶ obj W m :=
  desc (ι W m ∘ₗ f.hom)

/-- The map induced in the vector space sends the coprojection at a vector to that at its image. -/
@[reassoc (attr := simp)]
theorem ι_mapLeft (f : V ⟶ W) (m : M) (x : V) : ι V m x ≫ mapLeft f m = ι W m (f.hom x) := by
  simp [mapLeft]

/-- The map induced in the object. -/
noncomputable def mapRight (V : ModuleCat.{v} k) (f : m ⟶ m') : obj V m ⟶ obj V m' :=
  desc (Linear.leftComp k _ f ∘ₗ ι V m')

/-- The map induced in the object commutes with the coprojections. -/
@[reassoc (attr := simp)]
theorem ι_mapRight (f : m ⟶ m') (x : V) : ι V m x ≫ mapRight V f = f ≫ ι V m' x := by
  simp [mapRight]

variable (k) in
/-- The copower by the line is the object. -/
noncomputable def unitIso (m : M) : obj (𝟙_ (ModuleCat.{v} k)) m ≅ m where
  hom := desc (V := 𝟙_ (ModuleCat.{v} k)) (LinearMap.toSpanSingleton k (m ⟶ m) (𝟙 m))
  inv := ι (𝟙_ (ModuleCat.{v} k)) m (1 : k)
  hom_inv_id := hom_ext fun x ↦ by
    rw [ι_desc_assoc]
    erw [LinearMap.toSpanSingleton_apply]
    rw [Linear.smul_comp, Category.id_comp,
      Category.comp_id]
    exact ((ι (𝟙_ (ModuleCat.{v} k)) m).map_smul x (1 : k)).symm.trans (congrArg _ (mul_one x))
  inv_hom_id := by
    rw [ι_desc]
    exact one_smul k _

/-- The coprojection at a scalar followed by the unit isomorphism is that scalar. -/
@[reassoc (attr := simp)]
theorem ι_unitIso_hom (m : M) (x : k) :
    ι (𝟙_ (ModuleCat.{v} k)) m x ≫ (unitIso k m).hom = x • 𝟙 m :=
  ι_desc _ _

/-- Morphisms out of the copower by a tensor product agree if they agree at pure tensors. -/
theorem hom_ext_tensor {f g : obj (V ⊗ W) m ⟶ X}
    (h : ∀ (x : V) (y : W), ι _ m (x ⊗ₜ y) ≫ f = ι _ m (x ⊗ₜ y) ≫ g) : f = g :=
  homEquiv.injective (TensorProduct.ext' h)

/-- Morphisms out of an iterated copower agree if they agree at pairs of vectors. -/
theorem hom_ext₂ {f g : obj V (obj W m) ⟶ X}
    (h : ∀ (x : V) (y : W), ι W m y ≫ ι V _ x ≫ f = ι W m y ≫ ι V _ x ≫ g) : f = g :=
  hom_ext fun x ↦ hom_ext fun y ↦ h x y

/-- The iterated copower is the copower by the tensor product. -/
noncomputable def assoc (V W : ModuleCat.{v} k) (m : M) :
    obj (V ⊗ W) m ≅ obj V (obj W m) where
  hom := desc (TensorProduct.lift (LinearMap.mk₂ k (fun x y ↦ ι W m y ≫ ι V _ x)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)))
  inv := desc ((homEquiv (V := W) (m := m)).symm.toLinearMap ∘ₗ
    (TensorProduct.mk k V W).compr₂ (ι (V ⊗ W) m))
  hom_inv_id := hom_ext_tensor fun x y ↦ by
    rw [ι_desc_assoc, Category.comp_id]
    change (ι W m y ≫ ι V _ x) ≫ desc _ = _
    simp [homEquiv]
  inv_hom_id := hom_ext₂ fun x y ↦ by
    simp [homEquiv]
    exact ι_desc _ _

/-- The associator sends a pure tensor to the pair of vectors. -/
@[reassoc (attr := simp)]
theorem ι_assoc_hom (x : V) (y : W) (m : M) :
    ι _ m (x ⊗ₜ y) ≫ (assoc V W m).hom = ι W m y ≫ ι V _ x := by
  exact ι_desc _ _

variable (k M) in
/-- The left action of vector spaces by copowers. -/
@[instance_reducible]
noncomputable def leftAction : MonoidalLeftAction (ModuleCat.{v} k) M where
  actionObj := obj
  actionHomLeft := mapLeft
  actionHomRight V _ _ f := mapRight V f
  actionHom f g := mapLeft f _ ≫ mapRight _ g
  actionAssocIso := assoc
  actionUnitIso := unitIso k
  actionHomRight_id _ _ := hom_ext fun x ↦ by simp
  id_actionHomLeft _ _ := hom_ext fun x ↦ by simp
  actionHom_comp _ _ _ _ := hom_ext fun x ↦ by simp
  actionAssocIso_hom_naturality _ _ _ := hom_ext_tensor fun x y ↦ by simp
  actionUnitIso_hom_naturality _ := hom_ext fun x ↦ by simp
  whiskerLeft_actionHomLeft _ _ _ f _ := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact hom_ext_tensor fun x y ↦ by simp
  whiskerRight_actionHomLeft _ f _ := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact hom_ext_tensor fun x y ↦ by simp
  associator_actionHom V W U m := homEquiv.injective
    (TensorProduct.ext_threefold fun x y z ↦ by
      change ι ((V ⊗ W) ⊗ U) m ((x ⊗ₜ y) ⊗ₜ z) ≫ mapLeft (α_ V W U).hom m ≫ _ =
        ι ((V ⊗ W) ⊗ U) m ((x ⊗ₜ y) ⊗ₜ z) ≫ _
      rw [ι_mapLeft_assoc, show (α_ V W U).hom.hom ((x ⊗ₜ y) ⊗ₜ z) = x ⊗ₜ (y ⊗ₜ z) from rfl,
        ι_assoc_hom_assoc, ι_assoc_hom_assoc, ι_mapRight, ι_assoc_hom_assoc, ι_assoc_hom])
  leftUnitor_actionHom _ _ := hom_ext_tensor fun x y ↦ by simp
  rightUnitor_actionHom _ _ := hom_ext_tensor fun x y ↦ by simp

/-- The right action's associator: the copower by a tensor product, in the other order. -/
noncomputable def assocRight (V W : ModuleCat.{v} k) (m : M) :
    obj (V ⊗ W) m ≅ obj W (obj V m) where
  hom := desc (TensorProduct.lift (LinearMap.mk₂ k (fun x y ↦ ι V m x ≫ ι W _ y)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)))
  inv := desc ((homEquiv (V := V) (m := m)).symm.toLinearMap ∘ₗ
    ((TensorProduct.mk k V W).compr₂ (ι (V ⊗ W) m)).flip)
  hom_inv_id := hom_ext_tensor fun x y ↦ by
    rw [ι_desc_assoc, Category.comp_id]
    change (ι V m x ≫ ι W _ y) ≫ desc _ = _
    simp [homEquiv]
  inv_hom_id := hom_ext₂ fun y x ↦ by
    simp [homEquiv]
    exact ι_desc _ _

/-- The right associator sends a pure tensor to the pair of vectors, in the other order. -/
@[reassoc (attr := simp)]
theorem ι_assocRight_hom (x : V) (y : W) (m : M) :
    ι _ m (x ⊗ₜ y) ≫ (assocRight V W m).hom = ι V m x ≫ ι W _ y := by
  exact ι_desc _ _

variable (k M) in
/-- The right action of vector spaces by copowers. -/
@[instance_reducible]
noncomputable def rightAction : MonoidalRightAction (ModuleCat.{v} k) M where
  actionObj m V := obj V m
  actionHomLeft f V := mapRight V f
  actionHomRight m _ _ f := mapLeft f m
  actionHom f g := mapRight _ f ≫ mapLeft g _
  actionAssocIso m V W := assocRight V W m
  actionUnitIso := unitIso k
  actionHomRight_id _ _ := hom_ext fun x ↦ by simp
  id_actionHomLeft _ _ := hom_ext fun x ↦ by simp
  actionHom_comp _ _ _ _ := hom_ext fun x ↦ by simp
  actionAssocIso_hom_naturality _ _ _ := hom_ext_tensor fun x y ↦ by simp
  actionUnitIso_hom_naturality _ := hom_ext fun x ↦ by simp
  actionHomRight_whiskerRight f _ _ := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact hom_ext_tensor fun x y ↦ by simp
  whiskerRight_actionHomLeft _ _ _ f _ := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact hom_ext_tensor fun x y ↦ by simp
  actionHom_associator V W U m := homEquiv.injective
    (TensorProduct.ext_threefold fun x y z ↦ by
      change ι ((V ⊗ W) ⊗ U) m ((x ⊗ₜ y) ⊗ₜ z) ≫ mapLeft (α_ V W U).hom m ≫ _ =
        ι ((V ⊗ W) ⊗ U) m ((x ⊗ₜ y) ⊗ₜ z) ≫ _
      rw [ι_mapLeft_assoc, show (α_ V W U).hom.hom ((x ⊗ₜ y) ⊗ₜ z) = x ⊗ₜ (y ⊗ₜ z) from rfl,
        ι_assocRight_hom_assoc, ι_assocRight_hom_assoc, ι_assocRight_hom, ι_mapRight,
        ι_assocRight_hom_assoc])
  actionHom_leftUnitor _ _ := hom_ext_tensor fun x y ↦ by simp
  actionHom_rightUnitor _ _ := hom_ext_tensor fun x y ↦ by simp

attribute [local instance] leftAction rightAction

/-- Copowering a fixed object is left adjoint to the morphisms out of it. -/
noncomputable def adjunction (m : M) :
    MonoidalLeftAction.actionRight (ModuleCat.{v} k) m ⊣
      (linearCoyoneda k M).obj (Opposite.op m) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun V X ↦ homEquiv.toEquiv.trans
        ⟨fun φ ↦ ModuleCat.ofHom φ, fun f ↦ f.hom, fun _ ↦ rfl, fun _ ↦ rfl⟩
      homEquiv_naturality_left_symm := fun f g ↦ hom_ext fun x ↦
        (ι_desc _ x).trans (((ι_mapLeft_assoc f m x _).trans (ι_desc _ _)).symm)
      homEquiv_naturality_right := fun f g ↦ by
        ext x
        exact (Category.assoc _ _ _).symm }

/-- Copowering is linear and cocontinuous in the vector space. -/
theorem isCocontinuousLinear_mapLeft (m : M) :
    IsCocontinuousLinear k (MonoidalLeftAction.actionRight (ModuleCat.{v} k) m) := by
  refine ⟨⟨fun {V W f g} ↦ hom_ext fun x ↦ ?_⟩, ⟨fun {V W} f c ↦ hom_ext fun x ↦ ?_⟩,
    (adjunction (k := k) m).leftAdjoint_preservesColimits⟩
  · change ι V m x ≫ mapLeft (f + g) m = ι V m x ≫ (mapLeft f m + mapLeft g m)
    simp
  · change ι V m x ≫ mapLeft (c • f) m = ι V m x ≫ (c • mapLeft f m)
    simp

/-- Copowering by a fixed vector space is linear and cocontinuous. -/
theorem isCocontinuousLinear_mapRight (V : ModuleCat.{v} k) :
    IsCocontinuousLinear k (MonoidalLeftAction.actionLeft M V) := by
  refine ⟨⟨fun {m m' f g} ↦ hom_ext fun x ↦ ?_⟩, ⟨fun {m m'} f c ↦ hom_ext fun x ↦ ?_⟩,
    ⟨fun {J _} ↦ ⟨fun {K} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩⟩⟩
  · change ι V m x ≫ mapRight V (f + g) = ι V m x ≫ (mapRight V f + mapRight V g)
    simp
  · change ι V m x ≫ mapRight V (c • f) = ι V m x ≫ (c • mapRight V f)
    simp
  · exact {
      desc := fun s ↦ desc
        { toFun := fun x ↦ hc.desc ⟨s.pt,
            { app := fun j ↦ ι V (K.obj j) x ≫ s.ι.app j
              naturality := fun j j' f ↦ by
                have := ι V (K.obj j) x ≫= s.w f
                refine (ι_mapRight_assoc (K.map f) x (s.ι.app j')).symm.trans (this.trans ?_)
                simp }⟩
          map_add' := fun x y ↦ hc.hom_ext fun j ↦ by simp; exact Preadditive.add_comp _ _ _ _ _ _
          map_smul' := fun r x ↦ hc.hom_ext fun j ↦ by simp; exact Linear.smul_comp _ _ _ _ _ _ }
      fac := fun s j ↦ hom_ext fun x ↦ by
        change ι V (K.obj j) x ≫ mapRight V (c.ι.app j) ≫ desc _ = _
        simp
      uniq := fun s f hf ↦ hom_ext fun x ↦ hc.hom_ext fun j ↦ by
        have := ι V (K.obj j) x ≫= hf j
        change ι V (K.obj j) x ≫ mapRight V (c.ι.app j) ≫ f = _ at this
        erw [ι_mapRight_assoc] at this
        simpa using this }

end Canon.Copower

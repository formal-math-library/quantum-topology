/-
The representations of a monoid, with the symmetry of the underlying vector spaces, as the
Deligne–Kelly product of the vector spaces with themselves.
-/
import Canon.Lemmas.PrTensor.EilenbergWatts
import Canon.Lemmas.PrTensor.RegularCentral
import Canon.Lemmas.PrTensor.TwistedRep
import Canon.Lemmas.TensorCat.ProdBraided
import Canon.PrTensor.Cells

/-!
# The product of the vector spaces with the representations of a monoid

The braided tensor category of vector spaces is a unit for the product of braided tensor
categories. For the representations of a monoid `G`, with the symmetry of the underlying vector
spaces, this file gives one presentation explicitly, so that other files can compute in it.

* `PrTensorLemmas.repUnitProduct k G`: the presentation `(V, x) ↦ V ⊗ x` of the representations
  of `G` as the product of the vector spaces with the representations of `G`, the monoid acting
  on the second factor only.
* `PrTensorLemmas.exists_centralAut_hom_app_repUnitProduct_f_ne_id`: for a commutative group
  `G` and `g ≠ 1`, the automorphism of the regular central functor given by `g` is not the
  identity at a pair of values of this presentation.
-/

universe u

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

section Monoid

variable (k : Type u) [Field k] (G : Type) [Monoid G]

/-- The trivial-action functor is braided for the symmetry of the representations: both
braidings are the flip of the underlying vector spaces. -/
noncomputable instance trivialFunctorSymmBraided : (trivialFunctor k G).Braided where
  braided V W := by
    ext : 1
    change (𝟙 (V ⊗ W) : V ⊗ W ⟶ V ⊗ W) ≫ (β_ V W).hom = (β_ V W).hom ≫ 𝟙 (W ⊗ V)
    rw [Category.id_comp, Category.comp_id]

/-- The functor `(V, x) ↦ V ⊗ x` carries the pairs of the flip of two vector spaces and the
symmetry of two representations to the symmetry of the representations. -/
theorem isProdBraided_trivTensor_symm : TensorCat.IsProdBraided (trivTensor k G) :=
  (TensorCat.prod_comp_tensor_braiding_iff (trivialFunctor k G)
    (𝟭 (Action (ModuleCat.{u} k) G))).2 fun V x =>
      SymmetricCategory.symmetry ((trivialFunctor k G).obj V) x

/-- The functor `(V, x) ↦ V ⊗ x` exhibits the representations of a monoid `G` as the
Deligne–Kelly product of the vector spaces with these representations: a cocontinuous functor
on the representations is determined by its composite with this functor, since `k ⊗ x ≅ x`. -/
theorem isDeligneKellyProduct_curry_trivTensor :
    IsDeligneKellyProduct k (Functor.curry.obj (trivTensor k G)) := by
  have hT := isCocontinuousBilinear_curry_trivTensor k G
  have hT₁ := fun x => (hT.2 x).1
  have hT₂ := fun x => (hT.2 x).2.1
  have hT₃ := fun x => (hT.2 x).2.2
  exact
    { isLocallyPresentable := isLocallyPresentable_action k G
      isCocontinuousBilinear := hT
      isEquivalence := fun L _ _ _ _ =>
        { faithful := ⟨fun {G₁ G₂} α β h => by
            refine InducedCategory.hom_ext (natTrans_ext_of_app_obj_unit _
              (trivTensorUnitIso k G) fun x => ?_)
            exact congrArg
              (fun τ => (NatTrans.app (NatTrans.app τ.hom (ModuleCat.of k k)) x)) h⟩
          full := ⟨fun {G₁ G₂} θ => by
            have hG := G₁.property.2.2
            obtain ⟨α, hα⟩ := exists_natTrans_app_obj _ (trivTensorUnitIso k G) G₁.obj G₂.obj
              θ.hom
            refine ⟨ObjectProperty.homMk α, InducedCategory.hom_ext ?_⟩
            ext V x
            exact hα V x⟩
          essSurj := ⟨fun F => by
            have h₁ := (F.property.1 (ModuleCat.of k k)).1
            have h₂ := (F.property.1 (ModuleCat.of k k)).2.1
            have h₃ := (F.property.1 (ModuleCat.of k k)).2.2
            have h₄ := fun x => (F.property.2 x).1
            have h₅ := fun x => (F.property.2 x).2.1
            have h₆ := fun x => (F.property.2 x).2.2
            obtain ⟨i⟩ := nonempty_comp_iso_of_unit _ (trivTensorUnitIso k G) F.obj
            exact ⟨⟨F.obj.obj (ModuleCat.of k k), F.property.1 _⟩,
              ⟨ObjectProperty.isoMk _ i⟩⟩⟩ } }

/-- The representations of a monoid `G`, with the symmetry of the underlying vector spaces,
presented as the Deligne–Kelly product of the vector spaces with themselves by the functor
`(V, x) ↦ V ⊗ x`, the monoid acting on the second factor only. -/
noncomputable def repUnitProduct :
    BrTensCat.Product (BrTensCat.vect k) (repBrTensCat k G) (repBrTensCat k G) where
  functor := trivTensor k G
  monoidal := (inferInstance : (trivTensor k G).Monoidal)
  isProdBraided := isProdBraided_trivTensor_symm k G
  isDeligneKellyProduct := isDeligneKellyProduct_curry_trivTensor k G

/-- The functor of the presentation `repUnitProduct` is `(V, x) ↦ V ⊗ x`. -/
theorem repUnitProduct_functor : (repUnitProduct k G).functor = trivTensor k G :=
  rfl

end Monoid

section CommGroup

variable (k : Type u) [Field k] (G : Type) [CommGroup G]

/-- For a commutative group `G` and `g ≠ 1`, the automorphism of the regular central functor
of the representations of `G` given by `g` is not the identity at a pair of values of the
presentation `repUnitProduct`: at `(k ⊗ F, k ⊗ 𝟙)`, for the representation `F` on the functions
on `G`, its underlying morphism is the action of `g` on `k ⊗ F`, tensored with `k ⊗ 𝟙`. -/
theorem exists_centralAut_hom_app_repUnitProduct_f_ne_id {g : G} (hg : g ≠ 1) :
    ∃ (p : (BrTensCat.vect k).carrier × (BrTensCat.vect k).bop.carrier)
      (p' : (repBrTensCat k G).carrier × (repBrTensCat k G).bop.carrier),
      ((centralAut k g).hom.app ((repUnitProduct k G).functor.obj (p.1, p'.1),
        (repUnitProduct k G).functor.obj (p.2, p'.2))).f ≠ 𝟙 _ := by
  refine ⟨(ModuleCat.of k k, ModuleCat.of k k),
    (functionRep k G, 𝟙_ (Action (ModuleCat.{u} k) G)), fun h => ?_⟩
  let a : Action (ModuleCat.{u} k) G := (trivTensor k G).obj (ModuleCat.of k k, functionRep k G)
  let b : Action (ModuleCat.{u} k) G :=
    (trivTensor k G).obj (ModuleCat.of k k, 𝟙_ (Action (ModuleCat.{u} k) G))
  have h1 : (actionCentralAut (ModuleCat.{u} k) g).hom.app a ▷ b = 𝟙 (a ⊗ b) :=
    (regularFunctor_map_mkHom_f (Action (ModuleCat.{u} k) G)
      ((actionCentralAut (ModuleCat.{u} k) g).hom.app a) b).symm.trans h
  have h2 : (actionCentralAut (ModuleCat.{u} k) g).hom.app a = 𝟙 a :=
    TensorCat.eq_id_of_whiskerLeft_whiskerRight_eq_id
      (Iso.refl (𝟙_ (Action (ModuleCat.{u} k) G)))
      ((trivTensorUnitIso k G).app (𝟙_ (Action (ModuleCat.{u} k) G))) _
      ((congrArg (fun f => 𝟙_ (Action (ModuleCat.{u} k) G) ◁ f) h1).trans
        (MonoidalCategory.whiskerLeft_id _ _))
  have h3 : ((trivTensorUnitIso k G).app (functionRep k G)).hom ≫
      (actionCentralAut (ModuleCat.{u} k) g).hom.app (functionRep k G) =
      (actionCentralAut (ModuleCat.{u} k) g).hom.app a ≫
        ((trivTensorUnitIso k G).app (functionRep k G)).hom :=
    (actionCentralAut (ModuleCat.{u} k) g).hom.naturality
      ((trivTensorUnitIso k G).app (functionRep k G)).hom
  have h4 : ((trivTensorUnitIso k G).app (functionRep k G)).hom ≫
      (actionCentralAut (ModuleCat.{u} k) g).hom.app (functionRep k G) =
      ((trivTensorUnitIso k G).app (functionRep k G)).hom ≫ 𝟙 (functionRep k G) :=
    h3.trans ((congrArg (fun f => f ≫ ((trivTensorUnitIso k G).app (functionRep k G)).hom)
      h2).trans ((Category.id_comp _).trans (Category.comp_id _).symm))
  exact actionCentralAut_hom_app_functionRep_ne_id k G hg
    ((cancel_epi ((trivTensorUnitIso k G).app (functionRep k G)).hom).1 h4)

end CommGroup

end PrTensorLemmas

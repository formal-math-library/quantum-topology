/-
The functor between equivariantizations induced by an equivariant monoidal functor.
-/
import Canon.Lemmas.TensorCat.Equivariantization
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Equivariantization of equivariant functors and transformations

Let `T`, `T'` be actions of `G` on monoidal categories `C`, `D` and `F : C ⥤ D` a functor with
isomorphisms `η g : T_g F ≅ F T'_g` (diagrammatic order) compatible with the compositions of the
two actions.  An equivariant object `(X, u)` gives the equivariant object
`(F X, η⁻¹ ≫ F u)`, which is a functor between the equivariantizations, monoidal when `F` and the
`η g` are.  A natural transformation compatible with the `η` gives a natural transformation.

## Main definitions

* `TensorCat.Equivariant.mapFunctor T' F η hη`: the functor, with `mapFunctorMonoidal`.
* `TensorCat.Equivariant.mapNatTrans τ hτ`: the transformation of a compatible transformation.
* `TensorCat.Equivariant.mapFunctorId`, `TensorCat.Equivariant.mapFunctorComp`: the coherence
  isomorphisms.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v v' v'' u u' u''

namespace TensorCat

namespace Equivariant

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  {E : Type u''} [Category.{v''} E] [MonoidalCategory E]
  {T : GroupAction G C} {T' : GroupAction G D} {T'' : GroupAction G E}

/-- The isomorphisms `e g : T_g F ≅ F T'_g` are compatible with the compositions of the two
actions. -/
def CompatibleWithγ (F : C ⥤ D) (e : ∀ g : G, T.F g ⋙ F ≅ F ⋙ T'.F g) : Prop :=
  ∀ (g h : G) (X : C),
    (e g).hom.app ((T.F h).obj X) ≫ (T'.F g).map ((e h).hom.app X) ≫
        (T'.γ g h).hom.app (F.obj X) =
      F.map ((T.γ g h).hom.app X) ≫ (e (g * h)).hom.app X

variable {F : C ⥤ D} {e : ∀ g : G, T.F g ⋙ F ≅ F ⋙ T'.F g} (hγ : CompatibleWithγ F e)

include hγ in
/-- The compatibility with the compositions, for the inverse isomorphisms. -/
theorem CompatibleWithγ.map_inv_app (g h : G) (X : C) :
    (T'.F g).map ((e h).inv.app X) ≫ (e g).inv.app ((T.F h).obj X) ≫
        F.map ((T.γ g h).hom.app X) =
      (T'.γ g h).hom.app (F.obj X) ≫ (e (g * h)).inv.app X := by
  have hc := hγ g h X
  simp only [Functor.comp_obj] at hc
  rw [← cancel_mono ((e (g * h)).hom.app X)]
  simp only [Category.assoc, ← hc, Functor.comp_obj, Iso.inv_hom_id_app_assoc,
    Iso.inv_hom_id_app, Category.comp_id]
  rw [← Functor.map_comp_assoc]
  simp

/-- The image of an equivariant object under an equivariant functor. -/
def mapObj (hγ : CompatibleWithγ F e) (X : Equivariant T) : Equivariant T' where
  obj := F.obj X.obj
  u g := (e g).symm.app X.obj ≪≫ F.mapIso (X.u g)
  comm g h := by
    have n := (e g).inv.naturality (X.u h).hom
    simp only [Functor.comp_obj, Functor.comp_map] at n
    simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
      Category.assoc]
    rw [reassoc_of% n, ← F.map_comp, X.comm g h, F.map_comp]
    have hc' := hγ.map_inv_app g h X.obj
    rw [reassoc_of% hc']

/-- The image of a morphism of equivariant objects is one. -/
theorem isHom_map {X Y : Equivariant T} (f : X ⟶ Y) :
    IsHom (mapObj hγ X) (mapObj hγ Y) (F.map f.1) := fun g => by
  have n := (e g).inv.naturality f.1
  simp only [Functor.comp_obj, Functor.comp_map] at n
  change (T'.F g).map (F.map f.1) ≫ (e g).inv.app Y.obj ≫ F.map (Y.u g).hom =
    ((e g).inv.app X.obj ≫ F.map (X.u g).hom) ≫ F.map f.1
  rw [reassoc_of% n, ← F.map_comp, f.2 g, F.map_comp, Category.assoc]

/-- The functor between the equivariantizations of an equivariant functor. -/
def mapFunctor (hγ : CompatibleWithγ F e) : Equivariant T ⥤ Equivariant T' where
  obj := mapObj hγ
  map f := ⟨F.map f.1, isHom_map hγ f⟩
  map_id X := hom_ext (F.map_id X.obj)
  map_comp f f' := hom_ext (F.map_comp f.1 f'.1)

/-- The functor between equivariantizations of a faithful functor is faithful. -/
instance mapFunctor_faithful [F.Faithful] : (mapFunctor hγ).Faithful where
  map_injective h := hom_ext (F.map_injective (congrArg Subtype.val h))

section Monoidal

variable [F.Monoidal] [∀ g, NatTrans.IsMonoidal (e g).hom]

/-- The unit comparison is a morphism of equivariant objects. -/
theorem isHom_ε :
    IsHom (𝟙_ (Equivariant T')) (mapObj hγ (𝟙_ (Equivariant T))) (ε F) := fun g => by
  have h := NatTrans.IsMonoidal.unit (τ := (e g).hom)
  simp only [Functor.LaxMonoidal.comp_ε, Category.assoc] at h
  change (T'.F g).map (ε F) ≫ (e g).inv.app (𝟙_ C) ≫ F.map (η (T.F g)) = η (T'.F g) ≫ ε F
  rw [← cancel_epi (ε (T'.F g)), Functor.Monoidal.ε_η_assoc, ← reassoc_of% h]
  rw [Iso.hom_inv_id_app_assoc, ← F.map_comp, Functor.Monoidal.ε_η, F.map_id, Category.comp_id]

/-- The tensor comparison is a morphism of equivariant objects. -/
theorem isHom_μ (X Y : Equivariant T) :
    IsHom (mapObj hγ X ⊗ mapObj hγ Y) (mapObj hγ (X ⊗ Y)) (μ F X.obj Y.obj) := fun g => by
  have h := NatTrans.IsMonoidal.tensor (τ := (e g).hom) X.obj Y.obj
  simp only [Functor.LaxMonoidal.comp_μ, Category.assoc, Functor.comp_obj] at h
  change (T'.F g).map (μ F X.obj Y.obj) ≫ (e g).inv.app (X.obj ⊗ Y.obj) ≫
      F.map (δ (T.F g) X.obj Y.obj ≫ ((X.u g).hom ⊗ₘ (Y.u g).hom)) =
    (δ (T'.F g) (F.obj X.obj) (F.obj Y.obj) ≫
      (((e g).inv.app X.obj ≫ F.map (X.u g).hom) ⊗ₘ
        ((e g).inv.app Y.obj ≫ F.map (Y.u g).hom))) ≫ μ F X.obj Y.obj
  rw [← cancel_epi (μ (T'.F g) (F.obj X.obj) (F.obj Y.obj)),
    ← cancel_epi ((e g).hom.app X.obj ⊗ₘ (e g).hom.app Y.obj)]
  simp only [Functor.comp_obj, Category.assoc]
  rw [← reassoc_of% h, Functor.Monoidal.μ_δ_assoc]
  rw [Iso.hom_inv_id_app_assoc, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app_assoc,
    Iso.hom_inv_id_app_assoc, ← F.map_comp, Functor.Monoidal.μ_δ_assoc, μ_natural]

/-- The comparisons of an equivariant monoidal functor make the functor between the
equivariantizations monoidal. -/
noncomputable def mapFunctorCoreMonoidal : (mapFunctor hγ).CoreMonoidal where
  εIso := isoMk (X := 𝟙_ (Equivariant T')) (Y := mapObj hγ (𝟙_ (Equivariant T)))
    (Functor.Monoidal.εIso F) (isHom_ε hγ)
  μIso X Y := isoMk (X := mapObj hγ X ⊗ mapObj hγ Y) (Y := mapObj hγ (X ⊗ Y))
    (Functor.Monoidal.μIso F X.obj Y.obj) (isHom_μ hγ X Y)
  μIso_hom_natural_left f X' := hom_ext (μ_natural_left F f.1 X'.obj)
  μIso_hom_natural_right X' f := hom_ext (μ_natural_right F X'.obj f.1)
  associativity X Y Z := hom_ext (Functor.LaxMonoidal.associativity F X.obj Y.obj Z.obj)
  left_unitality X := hom_ext (Functor.LaxMonoidal.left_unitality F X.obj)
  right_unitality X := hom_ext (Functor.LaxMonoidal.right_unitality F X.obj)

/-- The functor between the equivariantizations of an equivariant monoidal functor is
monoidal. -/
noncomputable instance mapFunctorMonoidal : (mapFunctor hγ).Monoidal :=
  (mapFunctorCoreMonoidal hγ).toMonoidal

end Monoidal

section NatTrans

variable {F' : C ⥤ D} {e' : ∀ g : G, T.F g ⋙ F' ≅ F' ⋙ T'.F g} (hγ' : CompatibleWithγ F' e')

/-- A natural transformation is compatible with the isomorphisms of two equivariant
functors. -/
def CompatibleWithAction (e : ∀ g : G, T.F g ⋙ F ≅ F ⋙ T'.F g)
    (e' : ∀ g : G, T.F g ⋙ F' ≅ F' ⋙ T'.F g) (τ : F ⟶ F') : Prop :=
  ∀ (g : G) (X : C),
    τ.app ((T.F g).obj X) ≫ (e' g).hom.app X = (e g).hom.app X ≫ (T'.F g).map (τ.app X)

variable {τ : F ⟶ F'}

/-- A compatible transformation is a morphism of equivariant objects at each of them. -/
theorem isHom_app (hτ : CompatibleWithAction e e' τ) (X : Equivariant T) :
    IsHom (mapObj hγ X) (mapObj hγ' X) (τ.app X.obj) := fun g => by
  have h := hτ g X.obj
  simp only [Functor.comp_obj] at h
  change (T'.F g).map (τ.app X.obj) ≫ (e' g).inv.app X.obj ≫ F'.map (X.u g).hom =
    ((e g).inv.app X.obj ≫ F.map (X.u g).hom) ≫ τ.app X.obj
  rw [Category.assoc, τ.naturality, ← cancel_epi ((e g).hom.app X.obj)]
  simp only [Functor.comp_obj, ← reassoc_of% h, Iso.hom_inv_id_app_assoc]

/-- The transformation between the equivariantizations of a compatible transformation. -/
def mapNatTrans (hτ : CompatibleWithAction e e' τ) : mapFunctor hγ ⟶ mapFunctor hγ' where
  app X := ⟨τ.app X.obj, isHom_app hγ hγ' hτ X⟩
  naturality _ _ f := hom_ext (τ.naturality f.1)

/-- The transformation of a monoidal transformation is monoidal. -/
theorem mapNatTrans_isMonoidal [F.Monoidal] [∀ g, NatTrans.IsMonoidal (e g).hom] [F'.Monoidal]
    [∀ g, NatTrans.IsMonoidal (e' g).hom] [NatTrans.IsMonoidal τ]
    (hτ : CompatibleWithAction e e' τ) :
    NatTrans.IsMonoidal (mapNatTrans hγ hγ' hτ) where
  unit := hom_ext (NatTrans.IsMonoidal.unit (τ := τ))
  tensor X Y := hom_ext <| by
    rw [comp_val, comp_val, tensorHom_val]
    exact NatTrans.IsMonoidal.tensor (τ := τ) X.obj Y.obj

variable {F'' : C ⥤ D} {e'' : ∀ g : G, T.F g ⋙ F'' ≅ F'' ⋙ T'.F g} {τ' : F' ⟶ F''}

/-- A composite of compatible transformations is compatible. -/
theorem CompatibleWithAction.comp (hτ : CompatibleWithAction e e' τ)
    (hτ' : CompatibleWithAction e' e'' τ') : CompatibleWithAction e e'' (τ ≫ τ') := fun g X => by
  have h := hτ g X
  have h' := hτ' g X
  simp only [Functor.comp_obj] at h h' ⊢
  simp only [NatTrans.comp_app, Category.assoc, Functor.map_comp, h', reassoc_of% h]

end NatTrans

section Comp

/-- The isomorphisms of the identity functor. -/
def idComparison (T : GroupAction G C) (g : G) : T.F g ⋙ 𝟭 C ≅ 𝟭 C ⋙ T.F g :=
  (T.F g).rightUnitor ≪≫ (T.F g).leftUnitor.symm

/-- The identity functor is equivariant. -/
theorem compatibleWithγ_id : CompatibleWithγ (𝟭 C) (idComparison T) := fun g h X => by
  simp [idComparison]

/-- The equivariantization of the identity functor is the identity. -/
def mapFunctorId : mapFunctor (compatibleWithγ_id (T := T)) ≅ 𝟭 (Equivariant T) :=
  NatIso.ofComponents
    (fun X => isoMk (X := mapObj (compatibleWithγ_id (T := T)) X) (Y := X) (Iso.refl X.obj)
      fun g => by
        change (T.F g).map (𝟙 X.obj) ≫ (X.u g).hom =
          ((idComparison T g).inv.app X.obj ≫ (X.u g).hom) ≫ 𝟙 X.obj
        simp [idComparison])
    fun f => hom_ext ((Category.comp_id f.1).trans (Category.id_comp f.1).symm)

variable {F' : D ⥤ E} {e' : ∀ g : G, T'.F g ⋙ F' ≅ F' ⋙ T''.F g}

/-- The isomorphisms of a composite of equivariant functors. -/
def compComparison (e : ∀ g : G, T.F g ⋙ F ≅ F ⋙ T'.F g)
    (e' : ∀ g : G, T'.F g ⋙ F' ≅ F' ⋙ T''.F g) (g : G) :
    T.F g ⋙ (F ⋙ F') ≅ (F ⋙ F') ⋙ T''.F g :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (e g) F' ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F (e' g) ≪≫ (Functor.associator _ _ _).symm

/-- The isomorphisms of a composite, written out. -/
theorem compComparison_hom_app (g : G) (X : C) :
    (compComparison e e' g).hom.app X =
      F'.map ((e g).hom.app X) ≫ (e' g).hom.app (F.obj X) := by
  simp [compComparison]

/-- A composite of equivariant functors is equivariant. -/
theorem CompatibleWithγ.comp (hγ : CompatibleWithγ F e) (hγ' : CompatibleWithγ F' e') :
    CompatibleWithγ (F ⋙ F') (compComparison e e') := fun g h X => by
  have h1 := hγ g h X
  have h2 := hγ' g h (F.obj X)
  have n := (e' g).hom.naturality ((e h).hom.app X)
  simp only [Functor.comp_obj, Functor.comp_map] at h1 h2 n ⊢
  simp only [compComparison_hom_app, Functor.map_comp, Category.assoc,
    Functor.comp_obj]
  rw [← reassoc_of% n, h2, ← F'.map_comp_assoc, ← F'.map_comp_assoc, Category.assoc, h1,
    F'.map_comp, Category.assoc]

/-- The equivariantization of a composite is the composite of the equivariantizations. -/
def mapFunctorComp (hγ' : CompatibleWithγ F' e') :
    mapFunctor (hγ.comp hγ') ≅ mapFunctor hγ ⋙ mapFunctor hγ' :=
  NatIso.ofComponents
    (fun X => isoMk (X := mapObj (hγ.comp hγ') X) (Y := mapObj hγ' (mapObj hγ X))
      (Iso.refl (F'.obj (F.obj X.obj))) fun g => by
        simp [mapObj, compComparison])
    fun f => hom_ext ((Category.comp_id (F'.map (F.map f.1))).trans (Category.id_comp _).symm)

end Comp

section Additive

variable [Preadditive C] [∀ g, (T.F g).Additive] [Preadditive D] [∀ g, (T'.F g).Additive]

/-- The functor between the equivariantizations of an additive functor is additive. -/
instance mapFunctor_additive [F.Additive] : (mapFunctor hγ).Additive where
  map_add := hom_ext F.map_add

/-- The functor between the equivariantizations of a linear functor is linear. -/
theorem mapFunctor_linear {k : Type*} [Semiring k] [Linear k C] [Linear k D]
    [∀ g, (T.F g).Linear k] [∀ g, (T'.F g).Linear k] [F.Linear k] :
    (mapFunctor hγ).Linear k :=
  ⟨fun f a => hom_ext (F.map_smul a f.1)⟩

end Additive

section CoherenceMonoidal

/-- The comparison of the identity functor is monoidal. -/
instance idComparison_isMonoidal (g : G) : NatTrans.IsMonoidal (idComparison T g).hom where
  unit := by simp [idComparison]
  tensor X Y := by simp [idComparison]

/-- The coherence isomorphism of the identity functor is monoidal. -/
theorem mapFunctorId_isMonoidal :
    NatTrans.IsMonoidal (mapFunctorId (T := T)).hom where
  unit := hom_ext (Category.comp_id (𝟙 (𝟙_ C)))
  tensor X Y := hom_ext <| by
    rw [comp_val, comp_val, tensorHom_val]
    change 𝟙 (X.obj ⊗ Y.obj) ≫ 𝟙 _ = (𝟙 X.obj ⊗ₘ 𝟙 Y.obj) ≫ 𝟙 _
    simp

variable {F' : D ⥤ E} {e' : ∀ g : G, T'.F g ⋙ F' ≅ F' ⋙ T''.F g}
  [F.Monoidal] [∀ g, NatTrans.IsMonoidal (e g).hom] [F'.Monoidal]
  [∀ g, NatTrans.IsMonoidal (e' g).hom]

/-- The comparison of a composite is monoidal. -/
instance compComparison_isMonoidal (g : G) :
    NatTrans.IsMonoidal (compComparison e e' g).hom where
  unit := by
    have h1 := NatTrans.IsMonoidal.unit (τ := (e g).hom)
    have h2 := NatTrans.IsMonoidal.unit (τ := (e' g).hom)
    simp only [Functor.LaxMonoidal.comp_ε, Category.assoc] at h1 h2
    have n := (e' g).hom.naturality (ε F)
    simp only [Functor.comp_obj, Functor.comp_map] at n
    simp only [Functor.LaxMonoidal.comp_ε, Category.assoc, compComparison_hom_app,
      Functor.comp_map, Functor.map_comp, Functor.comp_obj]
    rw [← F'.map_comp_assoc, ← F'.map_comp_assoc, Category.assoc, h1, F'.map_comp,
      Category.assoc, n, reassoc_of% h2]
  tensor X Y := by
    have h1 := NatTrans.IsMonoidal.tensor (τ := (e g).hom) X Y
    have h2 := NatTrans.IsMonoidal.tensor (τ := (e' g).hom) (F.obj X) (F.obj Y)
    simp only [Functor.LaxMonoidal.comp_μ, Category.assoc, Functor.comp_obj] at h1 h2
    have n := (e' g).hom.naturality (μ F X Y)
    simp only [Functor.comp_obj, Functor.comp_map] at n
    simp only [Functor.LaxMonoidal.comp_μ, Category.assoc, compComparison_hom_app,
      Functor.comp_map, Functor.map_comp, Functor.comp_obj]
    rw [← F'.map_comp_assoc, ← F'.map_comp_assoc, Category.assoc, h1, F'.map_comp,
      F'.map_comp, Category.assoc, Category.assoc, n, ← μ_natural_assoc, reassoc_of% h2,
      tensorHom_comp_tensorHom_assoc]

/-- The coherence isomorphism of a composite is monoidal. -/
theorem mapFunctorComp_isMonoidal (hγ' : CompatibleWithγ F' e') :
    NatTrans.IsMonoidal (mapFunctorComp hγ hγ').hom where
  unit := hom_ext (Category.comp_id (ε F' ≫ F'.map (ε F)))
  tensor X Y := hom_ext <| by
    rw [comp_val, comp_val, tensorHom_val]
    change (μ F' _ _ ≫ F'.map (μ F X.obj Y.obj)) ≫ 𝟙 _ =
      (𝟙 (F'.obj (F.obj X.obj)) ⊗ₘ 𝟙 (F'.obj (F.obj Y.obj))) ≫
        μ F' _ _ ≫ F'.map (μ F X.obj Y.obj)
    simp

end CoherenceMonoidal

end Equivariant

end TensorCat

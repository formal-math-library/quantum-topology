/-
Tampered comparisons of equivariantizations over the representations of the Klein group.
-/
import Canon.Lemmas.TensorCat.Gauging.EquivariantMapIota
import Canon.Lemmas.TensorCat.Gauging.RepFunctor
import Canon.Lemmas.TensorCat.Gauging.RepRestriction
import Canon.Lemmas.TensorCat.Gauging.TwistedRepEmbedding
import Canon.Lemmas.TensorCat.Gauging.CorrespondenceExamples
import Canon.TensorCat.Gauging.EquivariantFunctor
import Canon.TensorCat.GCrossed
import Canon.Lemmas.TensorCat.GradedFamilyExamples
import Canon.TensorCat.GroupAction.Examples

/-!
# Tampered comparisons

For the pseudofunctor constant at the representations of the Klein group, containing those of the
group with two elements through the first projection, the representations restricted to the first
factor and multiplied with the unit objects have the canonical comparisons `base F`. An element
`z` of the Klein group and units `S X X'` change them by `((1 + S) + (1 - S) ρ z) / 2`. The
resulting comparisons are natural in 2-morphisms; they are monoidal for `S = ±1`, agree with
composition for multiplicative `S`, with identities for `S X X = 1`, and with the embeddings when
`z` lies in the second factor.

* `TensorCat.Gauging.Tampered.comparison`: the changed comparisons.
* `TensorCat.Gauging.Tampered.embeddingSign`, `monoidalScale`, `compositionSign`: three choices of
  `S`, breaking one of the conditions each.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Bicategory

namespace TensorCat.Gauging.Tampered

open Equivariant.Twisted (Klein rho_rho rho_one rho_comm signLine)
open BraidedFusionContainingRep (signInKlein)

/-- The braided `ℤˣ`-crossed fusion categories over the rationals. -/
abbrev Obj := BraidedGCrossedFusion.{0, 0, 0, 1} ℚ ℤˣ

/-- The pseudofunctor constant at the representations of the Klein group. -/
abbrev Φ : Obj ⥤ᵖ BraidedFusionContainingRep.{0, 0, 1} ℚ ℤˣ := constantAt signInKlein

/-- Restriction to the first factor. -/
abbrev res : Rep.FinDim ℚ Klein ⥤ Rep.FinDim ℚ ℤˣ := restriction (MonoidHom.inl ℤˣ ℤˣ)

instance (X : Obj) : HasFiniteBiproducts X.carrier :=
  IsLocallyFinite.hasFiniteBiproducts ℚ X.carrier

instance (X : Obj) : MonoidalPreadditive X.carrier := IsMultitensor.monoidalPreadditiveB (k := ℚ)

instance (X : Obj) : MonoidalLinear ℚ X.carrier := IsMultitensor.monoidalLinear

/-- The functor to the equivariantization of `X`. -/
abbrev functor (X : Obj) : (Φ.obj X).carrier ⥤ Equivariant X.crossed.action :=
  (res ⋙ repFunctor (k := ℚ) X.crossed.action : Rep.FinDim ℚ Klein ⥤ _)

/-- The functor to the equivariantization is monoidal. -/
instance functorMonoidal (X : Obj) : (functor X).Monoidal :=
  inferInstanceAs (res ⋙ repFunctor (k := ℚ) X.crossed.action).Monoidal

/-- The vectors of the embedded representations. -/
def vec (X : Obj) (V : Rep.FinDim ℚ ℤˣ) :
    V.obj.V →ₗ[ℚ] (𝟙_ X.carrier ⟶ ((functor X).obj ((Φ.obj X).embedding.obj V)).obj) :=
  repVec X.carrier (res.obj ((restriction (MonoidHom.fst ℤˣ ℤˣ)).obj V))

/-- The canonical isomorphism over the representations along a 1-cell. -/
def repIso {X X' : Obj} (F : X ⟶ X') :
    repFunctor (k := ℚ) X.crossed.action ⋙ F.equivariantFunctor ≅
      repFunctor (k := ℚ) X'.crossed.action :=
  haveI := F.isTensorFunctor.additive
  haveI := F.isTensorFunctor.linear
  (isRepEmbeddingVia_repFunctor X.crossed).mapIso (isRepEmbeddingVia_repFunctor X'.crossed) F.η_γ

/-- The comparison over the representations is a monoidal isomorphism. -/
instance repIso_isMonoidal {X X' : Obj} (F : X ⟶ X') : NatTrans.IsMonoidal (repIso F).hom :=
  haveI := F.isTensorFunctor.additive
  haveI := F.isTensorFunctor.linear
  Equivariant.IsRepEmbeddingVia.mapIso_isMonoidal (isRepEmbeddingVia_repFunctor X.crossed)
    (isRepEmbeddingVia_repFunctor X'.crossed) F.η_γ

/-- The canonical isomorphism carries vectors to vectors. -/
theorem map_repIso {X X' : Obj} (F : X ⟶ X') (V : Rep.FinDim ℚ ℤˣ) (x : V.obj.V) :
    ε F.functor ≫ F.functor.map (repVec X.carrier V x) ≫ ((repIso F).hom.app V).1 =
      repVec X'.carrier V x := by
  have := F.isTensorFunctor.additive
  have := F.isTensorFunctor.linear
  exact (Category.assoc _ _ _).symm.trans
    ((isRepEmbeddingVia_repFunctor X.crossed).map_mapIso (isRepEmbeddingVia_repFunctor X'.crossed)
      F.η_γ V x)

/-- The inverse of the canonical isomorphism, on vectors. -/
theorem repVec_repIso_inv {X X' : Obj} (F : X ⟶ X') (V : Rep.FinDim ℚ ℤˣ) (x : V.obj.V) :
    repVec X'.carrier V x ≫ ((repIso F).inv.app V).1 =
      ε F.functor ≫ F.functor.map (repVec X.carrier V x) := by
  rw [← map_repIso F V x]
  have h := congrArg Subtype.val ((repIso F).hom_inv_id_app V)
  change ((repIso F).hom.app V).1 ≫ ((repIso F).inv.app V).1 = 𝟙 _ at h
  refine (Category.assoc _ _ _).trans (congrArg (ε F.functor ≫ ·) ?_)
  exact (Category.assoc _ _ _).trans
    ((congrArg (F.functor.map (repVec X.carrier V x) ≫ ·) h).trans (Category.comp_id _))

section Mix

variable (z : Klein)

/-- Twice an element of the Klein group is the identity. -/
theorem rho_self (V : Rep.FinDim ℚ Klein) (x : V.obj.V) : V.obj.ρ z (V.obj.ρ z x) = x := by
  rw [rho_rho, show z * z = 1 from Prod.ext (Int.units_mul_self _) (Int.units_mul_self _),
    rho_one]

/-- The endomorphism `((1 + s) + (1 - s) ρ z) / 2` of a representation. -/
def mixMap (s : ℚ) (V : Rep.FinDim ℚ Klein) : V.obj.V →ₗ[ℚ] V.obj.V :=
  ((1 + s) / 2) • LinearMap.id + ((1 - s) / 2) • V.obj.ρ z

/-- The endomorphism on a vector. -/
theorem mixMap_apply (s : ℚ) (V : Rep.FinDim ℚ Klein) (x : V.obj.V) :
    mixMap z s V x = ((1 + s) / 2) • x + ((1 - s) / 2) • V.obj.ρ z x := rfl

/-- The endomorphisms compose as the scalars multiply. -/
theorem mixMap_mixMap (s t : ℚ) (V : Rep.FinDim ℚ Klein) (x : V.obj.V) :
    mixMap z t V (mixMap z s V x) = mixMap z (s * t) V x := by
  simp only [mixMap_apply, map_add, map_smul, rho_self]
  module

/-- The endomorphism for the scalar `1` is the identity. -/
theorem mixMap_one (V : Rep.FinDim ℚ Klein) (x : V.obj.V) : mixMap z 1 V x = x := by
  rw [mixMap_apply]
  norm_num

/-- The endomorphism commutes with the group. -/
theorem mixMap_rho (s : ℚ) (V : Rep.FinDim ℚ Klein) (g : Klein) (x : V.obj.V) :
    mixMap z s V (V.obj.ρ g x) = V.obj.ρ g (mixMap z s V x) := by
  simp only [mixMap_apply, map_add, map_smul, rho_comm V z g]

/-- The endomorphism as a morphism of restricted representations. -/
def mixHom (s : ℚ) (V : Rep.FinDim ℚ Klein) : res.obj V ⟶ res.obj V :=
  ObjectProperty.homMk (Rep.ofHom ⟨mixMap z s V, fun g => LinearMap.ext fun x =>
    mixMap_rho z s V ((MonoidHom.inl ℤˣ ℤˣ) g) x⟩)

/-- The endomorphism of the inverse scalar is inverse. -/
theorem mixMap_inv (s : ℚˣ) (V : Rep.FinDim ℚ Klein) (x : V.obj.V) :
    mixMap z (s⁻¹ : ℚˣ) V (mixMap z s V x) = x ∧ mixMap z s V (mixMap z (s⁻¹ : ℚˣ) V x) = x := by
  rw [mixMap_mixMap, mixMap_mixMap, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel,
    inv_mul_cancel, Units.val_one, mixMap_one]
  exact ⟨rfl, rfl⟩

/-- The endomorphisms commute with morphisms of representations. -/
theorem mixMap_natural (s : ℚ) {V W : Rep.FinDim ℚ Klein} (f : V ⟶ W) (x : V.obj.V) :
    mixMap z s W (f.hom.hom x) = f.hom.hom (mixMap z s V x) := by
  have h : f.hom.hom (V.obj.ρ z x) = W.obj.ρ z (f.hom.hom x) :=
    LinearMap.congr_fun (f.hom.hom.isIntertwining' z) x
  simp only [mixMap_apply, map_add, map_smul, h]

/-- For the scalar `-1` the endomorphism is `ρ z`. -/
theorem mixMap_neg_one (V : Rep.FinDim ℚ Klein) (x : V.obj.V) :
    mixMap z ((-1 : ℚˣ) : ℚ) V x = V.obj.ρ z x := by
  rw [mixMap_apply]
  norm_num

/-- For `1` and `-1` the endomorphism of a tensor product is the product of the two. -/
theorem mixMap_tmul {s : ℚˣ} (hs : s = 1 ∨ s = -1) (V W : Rep.FinDim ℚ Klein) (x : V.obj.V)
    (y : W.obj.V) :
    mixMap z s (V ⊗ W) (x ⊗ₜ[ℚ] y) = mixMap z s V x ⊗ₜ[ℚ] mixMap z s W y := by
  obtain rfl | rfl := hs
  · rw [Units.val_one, mixMap_one, mixMap_one, mixMap_one]
  · rw [mixMap_neg_one, mixMap_neg_one, mixMap_neg_one]
    rfl

/-- For `1` and `-1` the endomorphism fixes the unit representation. -/
theorem mixMap_unit {s : ℚˣ} (hs : s = 1 ∨ s = -1) (c : ℚ) :
    mixMap z s (𝟙_ (Rep.FinDim ℚ Klein)) c = c := by
  obtain rfl | rfl := hs
  · exact mixMap_one z (𝟙_ (Rep.FinDim ℚ Klein)) c
  · exact mixMap_neg_one z (𝟙_ (Rep.FinDim ℚ Klein)) c

/-- The endomorphisms as a natural automorphism of the restriction. -/
def mix (s : ℚˣ) : res ≅ res :=
  NatIso.ofComponents
    (fun V =>
      { hom := mixHom z s V
        inv := mixHom z (s⁻¹ : ℚˣ) V
        hom_inv_id := ObjectProperty.hom_ext _ (Rep.hom_ext (DFunLike.ext _ _ fun x =>
          (mixMap_inv z s V x).1))
        inv_hom_id := ObjectProperty.hom_ext _ (Rep.hom_ext (DFunLike.ext _ _ fun x =>
          (mixMap_inv z s V x).2)) })
    (fun f => ObjectProperty.hom_ext _ (Rep.hom_ext (DFunLike.ext _ _ fun x =>
      mixMap_natural z s f x)))

/-- The automorphism is monoidal for the scalars `1` and `-1`. -/
theorem mix_isMonoidal {s : ℚˣ} (hs : s = 1 ∨ s = -1) : NatTrans.IsMonoidal (mix z s).hom where
  unit := ObjectProperty.hom_ext _ (Rep.hom_ext (DFunLike.ext _ _ fun c => by
    exact mixMap_unit z hs c))
  tensor V W := ObjectProperty.hom_ext _ (Rep.hom_ext (DFunLike.ext _ _ fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul x y => exact mixMap_tmul z hs V W x y))

end Mix

section OneCell

variable {X X' X'' : Obj} (F : X ⟶ X') {B : Rep.FinDim ℚ ℤˣ}

/-- A morphism out of a multiple of the unit object is determined on vectors. -/
theorem hom_ext_repVec {Z : X.carrier} {f g : repObjCarrier (C := X.carrier) B ⟶ Z}
    (h : ∀ x, repVec X.carrier B x ≫ f = repVec X.carrier B x ≫ g) : f = g :=
  (isUnitMultiple_repVec B).hom_ext h

/-- Vectors are embedded injectively. -/
theorem repVec_injective (X : Obj) (B : Rep.FinDim ℚ ℤˣ) :
    Function.Injective (repVec X.carrier B) :=
  ((isUnitMultiple_repVec B).bijective IsFusion.unit_end).1

/-- An endomorphism of a representation, read from the multiple in the target of a 1-cell to the
image of the one in its source. -/
def compMap (f : B ⟶ B) :
    repObjCarrier (C := X'.carrier) B ⟶ F.functor.obj (repObjCarrier (C := X.carrier) B) :=
  repMap f ≫ ((repIso F).inv.app B).1

/-- The same from the image to the multiple in the target. -/
def compInv (f : B ⟶ B) :
    F.functor.obj (repObjCarrier (C := X.carrier) B) ⟶ repObjCarrier (C := X'.carrier) B :=
  ((repIso F).hom.app B).1 ≫ repMap f

/-- The morphism `compMap` on vectors. -/
theorem repVec_compMap (f : B ⟶ B) (x : B.obj.V) :
    repVec X'.carrier B x ≫ compMap F f =
      ε F.functor ≫ F.functor.map (repVec X.carrier B (f.hom.hom x)) :=
  (repVec_comp_repMap_assoc f x _).trans (repVec_repIso_inv F B _)

/-- The morphism `compInv` on vectors. -/
theorem map_compInv (f : B ⟶ B) (x : B.obj.V) :
    ε F.functor ≫ F.functor.map (repVec X.carrier B x) ≫ compInv F f =
      repVec X'.carrier B (f.hom.hom x) :=
  (congrArg (ε F.functor ≫ ·) (Category.assoc _ _ _).symm).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ repMap f) (map_repIso F B x)).trans (repVec_comp_repMap f x)))

/-- The morphisms `compMap` are natural in 2-morphisms. -/
theorem compMap_natural {F F' : X ⟶ X'} (τ : F ⟶ F') (f : B ⟶ B) :
    compMap F f ≫ τ.app.app (repObjCarrier (C := X.carrier) B) = compMap F' f := by
  have := τ.isMonoidal
  refine hom_ext_repVec fun x => ?_
  rw [← Category.assoc, repVec_compMap, repVec_compMap, Category.assoc, τ.app.naturality,
    NatTrans.IsMonoidal.unit_assoc]

/-- The morphisms `compMap` compose as the endomorphisms do. -/
theorem compMap_comp (F' : X' ⟶ X'') (f g : B ⟶ B) :
    compMap F' g ≫ F'.functor.map (compMap F f) = compMap (F ≫ F') (g ≫ f) := by
  refine hom_ext_repVec fun x => ?_
  refine Eq.trans ?_ (repVec_compMap (F ≫ F') (g ≫ f) x).symm
  rw [← Category.assoc, repVec_compMap, Category.assoc, ← F'.functor.map_comp, repVec_compMap,
    Functor.map_comp, ← Category.assoc]
  rfl

/-- Along an identity and for the identity endomorphism `compMap` is the identity. -/
theorem compMap_id : compMap (𝟙 X) (𝟙 B) = 𝟙 _ := by
  refine hom_ext_repVec fun x => ?_
  exact (repVec_compMap (𝟙 X) (𝟙 B) x).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm)

end OneCell

variable (z : Klein) (S : Obj → Obj → ℚˣ)

/-- The changed comparison along a 1-cell. -/
def comparison (X X' : Obj) (F : X ⟶ X') :
    (Φ.map F).functor ⋙ functor X' ≅ functor X ⋙ BraidedGCrossed.Hom.equivariantFunctor F :=
  (Functor.leftUnitor (res ⋙ repFunctor (k := ℚ) X'.crossed.action) ≪≫
    Functor.isoWhiskerRight (mix z (S X X')) (repFunctor (k := ℚ) X'.crossed.action) ≪≫
    Functor.isoWhiskerLeft res (repIso F).symm ≪≫
    (Functor.associator res (repFunctor (k := ℚ) X.crossed.action) F.equivariantFunctor).symm :
    𝟭 (Rep.FinDim ℚ Klein) ⋙ res ⋙ repFunctor (k := ℚ) X'.crossed.action ≅
      (res ⋙ repFunctor (k := ℚ) X.crossed.action) ⋙ F.equivariantFunctor)

/-- The components of the comparison. -/
theorem comparison_hom_app (X X' : Obj) (F : X ⟶ X') (A : Rep.FinDim ℚ Klein) :
    ((comparison z S X X' F).hom.app A).1 = compMap F (mixHom z (S X X') A) :=
  (Category.id_comp _).trans (congrArg (repMap (mixHom z (S X X') A) ≫ ·) (Category.comp_id _))

/-- The components of the inverse of the comparison. -/
theorem comparison_inv_app (X X' : Obj) (F : X ⟶ X') (A : Rep.FinDim ℚ Klein) :
    ((comparison z S X X' F).inv.app A).1 = compInv F (mixHom z ((S X X')⁻¹ : ℚˣ) A) :=
  (Category.comp_id _).trans (congrArg (· ≫ repMap (mixHom z ((S X X')⁻¹ : ℚˣ) A))
    (Category.id_comp _))

/-- The functors send identities to identities of underlying objects. -/
theorem functor_map_id (X : Obj) (A : Rep.FinDim ℚ Klein) :
    ((res ⋙ repFunctor (k := ℚ) X.crossed.action).map (𝟙 A)).1 = 𝟙 _ :=
  congrArg Subtype.val ((res ⋙ repFunctor (k := ℚ) X.crossed.action).map_id A)

/-- The comparisons are natural in 2-morphisms. -/
theorem natural (X X' : Obj) (F F' : X ⟶ X') (τ : F ⟶ F') (A : Rep.FinDim ℚ Klein) :
    ((functor X').map ((Φ.map₂ τ).app.app A)).1 ≫ ((comparison z S X X' F').hom.app A).1 =
      ((comparison z S X X' F).hom.app A).1 ≫ τ.app.app ((functor X).obj A).obj := by
  rw [comparison_hom_app, comparison_hom_app]
  exact ((congrArg (· ≫ compMap F' (mixHom z (S X X') A)) (functor_map_id X' A)).trans
    (Category.id_comp _)).trans (compMap_natural τ _).symm

/-- The comparisons agree with identities when `S` is `1` on them. -/
theorem identity (hS : ∀ X, S X X = 1) (X : Obj) (A : Rep.FinDim ℚ Klein) :
    ((comparison z S X X (𝟙 X)).hom.app A).1 =
      ((functor X).map ((Φ.mapId X).hom.app.app A)).1 := by
  have h : mixHom z ((S X X : ℚˣ) : ℚ) A = 𝟙 (res.obj A) :=
    ObjectProperty.hom_ext _ (Rep.hom_ext (DFunLike.ext _ _ fun x => by
      rw [hS]
      exact mixMap_one z A x))
  rw [comparison_hom_app, h]
  exact compMap_id.trans (functor_map_id X A).symm

/-- The composite of two comparisons. -/
theorem composite_eq (X X' X'' : Obj) (F : X ⟶ X') (F' : X' ⟶ X'') (A : Rep.FinDim ℚ Klein) :
    ((functor X'').map ((Φ.mapComp F F').hom.app.app A)).1 ≫
        ((comparison z S X' X'' F').hom.app ((Φ.map F).functor.obj A)).1 ≫
          F'.functor.map ((comparison z S X X' F).hom.app A).1 =
      compMap (F ≫ F') (mixHom z ((S X' X'' * S X X' : ℚˣ) : ℚ) A) := by
  have h : mixHom z (S X' X'') A ≫ mixHom z (S X X') A =
      mixHom z ((S X' X'' * S X X' : ℚˣ) : ℚ) A :=
    ObjectProperty.hom_ext _ (Rep.hom_ext (DFunLike.ext _ _ fun x => by
      rw [Units.val_mul]
      exact mixMap_mixMap z _ _ A x))
  rw [← h, ← compMap_comp F F', ← comparison_hom_app z S X' X'' F' A, ← comparison_hom_app]
  exact (congrArg (· ≫ _) (functor_map_id X'' A)).trans (Category.id_comp _)

/-- The comparisons agree with composites when `S` is multiplicative. -/
theorem composite (hS : ∀ X X' X'', S X X'' = S X X' * S X' X'') (X X' X'' : Obj) (F : X ⟶ X')
    (F' : X' ⟶ X'') (A : Rep.FinDim ℚ Klein) :
    ((comparison z S X X'' (F ≫ F')).hom.app A).1 =
      ((functor X'').map ((Φ.mapComp F F').hom.app.app A)).1 ≫
        ((comparison z S X' X'' F').hom.app ((Φ.map F).functor.obj A)).1 ≫
          F'.functor.map ((comparison z S X X' F).hom.app A).1 := by
  rw [composite_eq, comparison_hom_app, hS X X' X'', mul_comm (S X X')]

/-- The comparisons carry vectors to vectors when `z` fixes the embedded representations or `S`
is `1`. -/
theorem embedded (hz : z.1 = 1 ∨ ∀ X X', S X X' = 1) (X X' : Obj) (F : X ⟶ X')
    (V : Rep.FinDim ℚ ℤˣ) (x : V.obj.V) :
    ε F.functor ≫ F.functor.map (vec X V x) ≫
        ((comparison z S X X' F).inv.app ((Φ.obj X).embedding.obj V)).1 ≫
          ((functor X').map ((Φ.map F).compIso.hom.app V)).1 =
      vec X' V x := by
  let A := (restriction (k := ℚ) (MonoidHom.fst ℤˣ ℤˣ)).obj V
  have hx : ∀ y : A.obj.V, mixMap z ((S X X')⁻¹ : ℚˣ) A y = y := fun y => by
    rcases hz with hz | hS
    · have hz' : A.obj.ρ z y = y := LinearMap.congr_fun
        ((congrArg V.obj.ρ hz).trans (map_one _)) y
      rw [mixMap_apply, hz']
      module
    · rw [hS, inv_one, Units.val_one, mixMap_one]
  refine Eq.trans ?_ ((map_compInv F (mixHom z ((S X X')⁻¹ : ℚˣ) A) x).trans
    (congrArg (repVec X'.carrier (res.obj A)) (hx x)))
  refine congrArg (fun t => ε F.functor ≫ F.functor.map (vec X V x) ≫ t) ?_
  exact (congrArg (_ ≫ ·) (functor_map_id X' A)).trans
    ((Category.comp_id _).trans (comparison_inv_app z S X X' F A))

/-- Equal morphisms `compMap` come from equal endomorphisms. -/
theorem compMap_apply_eq {X X' : Obj} {F : X ⟶ X'} {B : Rep.FinDim ℚ ℤˣ} {f g : B ⟶ B}
    (h : compMap F f = compMap F g) (x : B.obj.V) : f.hom.hom x = g.hom.hom x := by
  have := F.isTensorFunctor.faithful
  refine repVec_injective X B (F.functor.map_injective ((cancel_epi (ε F.functor)).1 ?_))
  rw [← repVec_compMap, ← repVec_compMap, h]

/-- The comparisons are monoidal for the scalars `1` and `-1`. -/
theorem isMonoidal (hS : ∀ X X', S X X' = 1 ∨ S X X' = -1) (X X' : Obj) (F : X ⟶ X') :
    NatTrans.IsMonoidal (comparison z S X X' F).hom := by
  have := mix_isMonoidal z (hS X X')
  have h₁ : NatTrans.IsMonoidal (res ⋙ repFunctor (k := ℚ) X'.crossed.action).leftUnitor.hom :=
    inferInstance
  have h₂ : NatTrans.IsMonoidal (Functor.whiskerRight (mix z (S X X')).hom
      (repFunctor (k := ℚ) X'.crossed.action)) := inferInstance
  have h₃ : NatTrans.IsMonoidal (Functor.whiskerLeft res (repIso F).inv) := inferInstance
  have h₄ : NatTrans.IsMonoidal
      (Functor.associator res (repFunctor (k := ℚ) X.crossed.action) F.equivariantFunctor).inv :=
    inferInstance
  have h₅ : NatTrans.IsMonoidal ((res ⋙ repFunctor (k := ℚ) X'.crossed.action).leftUnitor.hom ≫
      Functor.whiskerRight (mix z (S X X')).hom (repFunctor (k := ℚ) X'.crossed.action) ≫
      Functor.whiskerLeft res (repIso F).inv ≫
      (Functor.associator res (repFunctor (k := ℚ) X.crossed.action) F.equivariantFunctor).inv) :=
    inferInstance
  exact h₅

section Witnesses

/-- A braided category with all objects in degree `1` and trivial action. -/
def degreeOne (C : Type 1) [Category.{0} C] [Preadditive C] [Linear ℚ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [BraidedCategory C] : BraidedGCrossed ℚ ℤˣ C where
  grading :=
    { component := GradedFamily.trivialFamily ℤˣ C
      tensor_mem := GradedFamily.trivialFamily_tensor_mem
      eq_zero_of_ne := GradedFamily.trivialFamily_eq_zero_of_ne
      unit_mem := GradedFamily.trivialFamily_unit_mem
      exists_decomposition := GradedFamily.trivialFamily_exists_decomposition
      biproduct_mem := GradedFamily.trivialFamily_biproduct_mem
      isClosedUnderIsomorphisms :=
        GradedFamily.isClosedUnderIsomorphisms _ GradedFamily.trivialFamily_biproduct_mem
      isClosedUnderKernels :=
        GradedFamily.isClosedUnderKernels _ GradedFamily.trivialFamily_biproduct_mem
          GradedFamily.trivialFamily_eq_zero_of_ne GradedFamily.trivialFamily_exists_decomposition
      isClosedUnderCokernels :=
        GradedFamily.isClosedUnderCokernels _ GradedFamily.trivialFamily_biproduct_mem
          GradedFamily.trivialFamily_eq_zero_of_ne GradedFamily.trivialFamily_exists_decomposition
      monoidalPreadditive := inferInstance }
  action := GroupAction.trivial ℤˣ C
  braiding _ X _ Y := β_ X Y
  map_add _ _ _ _ _ := rfl
  map_smul _ _ _ _ _ := rfl
  map_component g h X hX := hX.imp (fun h1 => by rw [h1, mul_one, mul_inv_cancel]) id
  braiding_naturality_left _ _ _ _ _ f Y := BraidedCategory.braiding_naturality_left f Y
  braiding_naturality_right _ X _ _ _ f := BraidedCategory.braiding_naturality_right X f
  hexagon_forward _ X _ Y Z := by
    change (α_ X Y Z).hom ≫ (β_ X (Y ⊗ Z)).hom ≫ δ (𝟭 C) Y Z ▷ X ≫ (α_ Y Z X).hom =
      (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom
    simp
  hexagon_reverse _ _ X Y _ _ Z := by
    change (α_ X Y Z).inv ≫ (β_ (X ⊗ Y) Z).hom ≫ 𝟙 Z ▷ (X ⊗ Y) ≫ (α_ Z X Y).inv =
      X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y
    simp
  braiding_action _ _ X _ Y := by
    change (β_ X Y).hom ≫ δ (𝟭 C) Y X ≫ 𝟙 Y ▷ X = δ (𝟭 C) X Y ≫ (β_ X Y).hom ≫ (𝟙 Y ≫ 𝟙 Y) ▷ X
    simp

/-- The representations of a finite group, all in degree `1`, with trivial action. -/
def repObject (H : Type) [Group H] [Finite H] : Obj :=
  have : NeZero (Nat.card H : ℚ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  have : IsFusion ℚ (Rep.FinDim ℚ H) := Equivariant.isFusion_repFinDim ℚ H
  have : MonoidalPreadditive (Rep.FinDim ℚ H) := IsMultitensor.monoidalPreadditiveB (k := ℚ)
  { carrier := Rep.FinDim ℚ H
    crossed := degreeOne (Rep.FinDim ℚ H) }

/-- Restriction along a homomorphism, as a 1-cell. -/
def repHom {H H' : Type} [Group H] [Finite H] [Group H'] [Finite H'] (φ : H' →* H) :
    repObject H ⟶ repObject H' where
  functor := (restriction (k := ℚ) φ : Rep.FinDim ℚ H ⥤ Rep.FinDim ℚ H')
  monoidal := (inferInstance : (restriction (k := ℚ) φ).Monoidal)
  isTensorFunctor :=
    haveI : NeZero (Nat.card H : ℚ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
    haveI : NeZero (Nat.card H' : ℚ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
    isTensorFunctor_restriction φ
  map_component g X hX :=
    haveI : (restriction (k := ℚ) φ).Additive := { }
    Or.imp id (fun h0 => (restriction (k := ℚ) φ).map_isZero h0) hX
  η g := (restriction (k := ℚ) φ).leftUnitor ≪≫ (restriction (k := ℚ) φ).rightUnitor.symm
  η_monoidal g :=
    let F := restriction (k := ℚ) φ
    haveI h : NatTrans.IsMonoidal (F.leftUnitor.hom ≫ F.rightUnitor.inv) := inferInstance
    h
  η_γ g h X := by
    let F := restriction (k := ℚ) φ
    change (𝟙 (F.obj X) ≫ 𝟙 (F.obj X)) ≫ (𝟙 (F.obj X) ≫ 𝟙 (F.obj X)) ≫ 𝟙 (F.obj X) =
      F.map (𝟙 X) ≫ 𝟙 (F.obj X) ≫ 𝟙 (F.obj X)
    simp only [Category.comp_id]
    exact ((F.map_id X).symm)
  map_braiding g X hX Y := by
    let F := restriction (k := ℚ) φ
    have key : ∀ X Y : Rep.FinDim ℚ H,
        F.map (β_ X Y).hom ≫ δ F Y X ≫ (𝟙 (F.obj Y) ≫ 𝟙 (F.obj Y)) ▷ F.obj X =
          δ F X Y ≫ (β_ (F.obj X) (F.obj Y)).hom := fun X Y => by simp
    exact key X Y

/-- The category with the representations of the trivial group. -/
abbrev pointObject : Obj := repObject PUnit.{1}

/-- The category with the representations of the group with two elements. -/
abbrev signObject : Obj := repObject ℤˣ

/-- The 1-cell to the representations of the group with two elements. -/
abbrev toSign : pointObject ⟶ signObject := repHom (1 : ℤˣ →* PUnit.{1})

/-- The 1-cell to the representations of the trivial group. -/
abbrev toPoint : signObject ⟶ pointObject := repHom (1 : PUnit.{1} →* ℤˣ)

/-- An endomorphism fixing every morphism from the unit object is the identity. -/
def UnitDetects (X : Obj) : Prop :=
  ∀ (A : X.carrier) (f : A ⟶ A), (∀ x : 𝟙_ X.carrier ⟶ A, x ≫ f = x) → f = 𝟙 A

/-- Representations of the trivial group are tested on the unit object. -/
theorem unitDetects_pointObject : UnitDetects pointObject := by
  intro (A : Rep.FinDim ℚ PUnit.{1}) (f : A ⟶ A) hf
  refine ObjectProperty.hom_ext _ (Rep.hom_ext (DFunLike.ext _ _ fun v => ?_))
  let x : 𝟙_ (Rep.FinDim ℚ PUnit.{1}) ⟶ A := ObjectProperty.homMk (Rep.ofHom
    ⟨LinearMap.toSpanSingleton ℚ _ v, fun g => by
      rw [Subsingleton.elim g 1, map_one, map_one]
      rfl⟩)
  have h := congrArg (fun t => t.hom.hom (1 : ℚ)) (hf x)
  change f.hom.hom ((1 : ℚ) • v) = (1 : ℚ) • v at h
  rw [one_smul] at h
  exact h

/-- The sign representation has no morphism from the unit object but `0`. -/
theorem not_unitDetects_signObject : ¬ UnitDetects signObject := fun h => by
  let _ : Preadditive (Rep.FinDim ℚ ℤˣ) := inferInstance
  have h0 : (0 : signRep ⟶ signRep) = 𝟙 signRep := h signRep (0 : signRep ⟶ signRep) fun x => by
    have x' : 𝟙_ (Rep.FinDim ℚ ℤˣ) ⟶ signRep := x
    refine ObjectProperty.hom_ext _ (Rep.hom_ext (DFunLike.ext _ _ fun c => ?_))
    have hx := LinearMap.congr_fun (x.hom.hom.isIntertwining' (-1)) c
    change x.hom.hom c = (((-1 : ℤˣ) : ℤ) : ℚ) • x.hom.hom c at hx
    norm_num at hx
    exact (CharZero.eq_neg_self_iff (R := ℚ).mp hx).symm
  have h1 := congrArg (fun t => t.hom.hom (1 : ℚ)) h0
  change (0 : ℚ) = 1 at h1
  exact zero_ne_one h1

open scoped Classical in
/-- The scalar `1` on categories tested on the unit object and `c` on the others. -/
def weight (c : ℚˣ) (X : Obj) : ℚˣ := if UnitDetects X then 1 else c

/-- The ratio of the weights. -/
def ratio (c : ℚˣ) (X X' : Obj) : ℚˣ := weight c X' / weight c X

/-- The ratios are `1` on equal categories. -/
theorem ratio_self (c : ℚˣ) (X : Obj) : ratio c X X = 1 := div_self' _

/-- The ratios are multiplicative. -/
theorem ratio_mul (c : ℚˣ) (X X' X'' : Obj) :
    ratio c X X'' = ratio c X X' * ratio c X' X'' := by
  simp only [ratio]
  rw [mul_comm, div_mul_div_cancel]

/-- From the trivial group to the group with two elements the ratio is `c`. -/
theorem ratio_toSign (c : ℚˣ) : ratio c pointObject signObject = c := by
  rw [ratio, weight, weight, if_pos unitDetects_pointObject, if_neg not_unitDetects_signObject,
    div_one]

/-- For `z = (-1, 1)` the scalars breaking the condition on the embeddings. -/
def embeddingSign : Obj → Obj → ℚˣ := ratio (-1)

/-- For `z = (1, -1)` the scalars breaking monoidality. -/
def monoidalScale : Obj → Obj → ℚˣ := ratio (Units.mk0 2 two_ne_zero)

open scoped Classical in
/-- For `z = (1, -1)` the signs breaking the condition on composites. -/
def compositionSign (X X' : Obj) : ℚˣ := if UnitDetects X ∧ ¬ UnitDetects X' then -1 else 1

/-- The signs are `1` or `-1`. -/
theorem compositionSign_eq (X X' : Obj) : compositionSign X X' = 1 ∨ compositionSign X X' = -1 := by
  unfold compositionSign
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The signs are `1` on equal categories. -/
theorem compositionSign_self (X : Obj) : compositionSign X X = 1 :=
  if_neg fun h => h.2 h.1

/-- The ratios for `-1` are `1` or `-1`. -/
theorem embeddingSign_eq (X X' : Obj) : embeddingSign X X' = 1 ∨ embeddingSign X X' = -1 := by
  unfold embeddingSign ratio weight
  split_ifs <;> simp

/-- The comparisons for `embeddingSign` do not carry vectors to vectors. -/
theorem not_embedded :
    ¬ ∀ (X X' : Obj) (F : X ⟶ X') (V : Rep.FinDim ℚ ℤˣ) (x : V.obj.V),
      ε F.functor ≫ F.functor.map (vec X V x) ≫
          ((comparison (-1, 1) embeddingSign X X' F).inv.app ((Φ.obj X).embedding.obj V)).1 ≫
            ((functor X').map ((Φ.map F).compIso.hom.app V)).1 =
        vec X' V x := fun h => by
  let A := (restriction (k := ℚ) (MonoidHom.fst ℤˣ ℤˣ)).obj signRep
  let i := ((embeddingSign pointObject signObject)⁻¹ : ℚˣ)
  have h' : repVec signObject.carrier (res.obj A) (mixMap (-1, 1) i A (1 : ℚ)) =
      repVec signObject.carrier (res.obj A) (1 : ℚ) := by
    refine (map_compInv toSign (mixHom (-1, 1) i A) (1 : ℚ)).symm.trans
      (Eq.trans ?_ (h pointObject signObject toSign signRep (1 : ℚ)))
    refine congrArg (fun t => ε toSign.functor ≫
      toSign.functor.map (vec pointObject signRep (1 : ℚ)) ≫ t) ?_
    exact ((congrArg (_ ≫ ·) (functor_map_id signObject A)).trans ((Category.comp_id _).trans
      (comparison_inv_app (-1, 1) embeddingSign pointObject signObject toSign A))).symm
  have h'' : mixMap (-1, 1) i A (1 : ℚ) = (1 : ℚ) := repVec_injective _ _ h'
  change ((1 + (i : ℚ)) / 2) * (1 : ℚ) + ((1 - (i : ℚ)) / 2) *
    ((((-1 : ℤˣ) : ℤ) : ℚ) * 1) = 1 at h''
  simp [i, embeddingSign, ratio_toSign] at h''
  norm_num at h''

/-- The comparisons for `compositionSign` do not agree with composites. -/
theorem not_composite :
    ¬ ∀ (X X' X'' : Obj) (F : X ⟶ X') (F' : X' ⟶ X'') (A : (Φ.obj X).carrier),
      ((comparison (1, -1) compositionSign X X'' (F ≫ F')).hom.app A).1 =
        ((functor X'').map ((Φ.mapComp F F').hom.app.app A)).1 ≫
          ((comparison (1, -1) compositionSign X' X'' F').hom.app ((Φ.map F).functor.obj A)).1 ≫
            F'.functor.map ((comparison (1, -1) compositionSign X X' F).hom.app A).1 := fun h => by
  let L := signLine (MonoidHom.snd ℤˣ ℤˣ)
  have h' := (h pointObject signObject pointObject toSign toPoint L).trans
    (composite_eq (1, -1) compositionSign pointObject signObject pointObject toSign toPoint L)
  rw [comparison_hom_app] at h'
  have h'' := compMap_apply_eq h' (1 : ℚ)
  have h₁ : compositionSign pointObject pointObject = 1 := compositionSign_self _
  have h₂ : compositionSign signObject pointObject = 1 :=
    if_neg fun h => not_unitDetects_signObject h.1
  have h₃ : compositionSign pointObject signObject = -1 :=
    if_pos ⟨unitDetects_pointObject, not_unitDetects_signObject⟩
  rw [h₁, h₂, h₃, one_mul] at h''
  change mixMap (1, -1) ((1 : ℚˣ) : ℚ) L (1 : ℚ) = mixMap (1, -1) ((-1 : ℚˣ) : ℚ) L (1 : ℚ) at h''
  have h₄ : (1 : ℚ) = (((-1 : ℤˣ) : ℤ) : ℚ) • (1 : ℚ) :=
    (mixMap_one (1, -1) L (1 : ℚ)).symm.trans (h''.trans (mixMap_neg_one (1, -1) L (1 : ℚ)))
  norm_num at h₄

/-- The comparisons for `monoidalScale` are not all monoidal. -/
theorem not_isMonoidal :
    ¬ ∀ X X' F, NatTrans.IsMonoidal (comparison (1, -1) monoidalScale X X' F).hom := fun h => by
  let z : Klein := (1, -1)
  let s := monoidalScale pointObject signObject
  let R := repFunctor (k := ℚ) signObject.crossed.action
  let T := repFunctor (k := ℚ) pointObject.crossed.action
  have hm := h pointObject signObject toSign
  let i : 𝟭 (Rep.FinDim ℚ Klein) ⋙ res ⋙ R ⟶ (res ⋙ T) ⋙ toSign.equivariantFunctor :=
    (comparison z monoidalScale pointObject signObject toSign).hom
  have : NatTrans.IsMonoidal i := hm
  have e : (res ⋙ R).leftUnitor.inv ≫ i ≫ (Functor.associator res T toSign.equivariantFunctor).hom ≫
      Functor.whiskerLeft res (repIso toSign).hom = Functor.whiskerRight (mix z s).hom R := by
    simp [i, comparison, R, T, s, z, Functor.isoWhiskerLeft, Functor.isoWhiskerRight,
      ← Functor.whiskerLeft_comp]
  have hw : NatTrans.IsMonoidal (Functor.whiskerRight (mix z s).hom R) := e ▸ inferInstance
  let L := signLine (MonoidHom.snd ℤˣ ℤˣ)
  have ht := hw.tensor L L
  change (μ R (res.obj L) (res.obj L) ≫ R.map (μ res L L)) ≫ R.map ((mix z s).hom.app (L ⊗ L)) =
    (R.map ((mix z s).hom.app L) ⊗ₘ R.map ((mix z s).hom.app L)) ≫
      μ R (res.obj L) (res.obj L) ≫ R.map (μ res L L) at ht
  rw [μ_natural_assoc, Category.assoc, cancel_epi, ← R.map_comp, ← R.map_comp] at ht
  have := (repFunctor_fullyFaithful (k := ℚ) signObject.crossed.action IsFusion.unit_end).2
  have h' := congrArg (fun t => TensorProduct.lid ℚ ℚ (t.hom.hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))))
    (R.map_injective ht)
  have h'' : TensorProduct.lid ℚ ℚ (mixMap z s (L ⊗ L) ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) =
      TensorProduct.lid ℚ ℚ (mixMap z s L (1 : ℚ) ⊗ₜ[ℚ] mixMap z s L (1 : ℚ)) := h'
  change TensorProduct.lid ℚ ℚ (((1 + (s : ℚ)) / 2) • ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) +
    ((1 - (s : ℚ)) / 2) •
      (((((-1 : ℤˣ) : ℤ) : ℚ) • (1 : ℚ)) ⊗ₜ[ℚ] ((((-1 : ℤˣ) : ℤ) : ℚ) • (1 : ℚ)))) =
    TensorProduct.lid ℚ ℚ ((((1 + (s : ℚ)) / 2) • (1 : ℚ) + ((1 - (s : ℚ)) / 2) •
      ((((-1 : ℤˣ) : ℤ) : ℚ) • (1 : ℚ))) ⊗ₜ[ℚ] (((1 + (s : ℚ)) / 2) • (1 : ℚ) +
        ((1 - (s : ℚ)) / 2) • ((((-1 : ℤˣ) : ℤ) : ℚ) • (1 : ℚ)))) at h''
  simp [s, monoidalScale, ratio_toSign, TensorProduct.lid_tmul] at h''
  norm_num at h''

end Witnesses

end TensorCat.Gauging.Tampered

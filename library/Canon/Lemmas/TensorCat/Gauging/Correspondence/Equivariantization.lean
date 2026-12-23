/-
The equivariantization as a pseudofunctor.
-/
import Canon.TensorCat.Gauging.Correspondence
import Canon.Lemmas.TensorCat.Gauging.EquivariantMapBraided
import Canon.Lemmas.TensorCat.Gauging.EquivariantMapExact
import Canon.Lemmas.TensorCat.Gauging.EquivariantMapIota
import Canon.Lemmas.TensorCat.Gauging.RepFunctor
import Canon.Lemmas.TensorCat.Gauging.BicategoryIso

/-!
# The equivariantization as a pseudofunctor

A braided `G`-crossed fusion category `X` goes to `X^G` with the induced braiding and the
embedding `V ↦ V ⊗ 𝟙` of the representations, a functor `(F, η)` to the functor of
equivariantizations with the isomorphism over the representations that carries vectors to
vectors, and a transformation to the transformation with the same components.  The comparisons
for composites and identities are identities on underlying objects.

## Main definitions

* `TensorCat.Gauging.equivariantization`: the pseudofunctor.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal
open scoped CategoryTheory.Bicategory

universe w v u

namespace TensorCat.Gauging

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {G : Type w} [Group G] [Finite G]

namespace Equivariantization

variable (X : BraidedGCrossedFusion.{w, w, v, u} k G)

/-- The underlying category has finite biproducts. -/
instance hasFiniteBiproducts : HasFiniteBiproducts X.carrier :=
  IsLocallyFinite.hasFiniteBiproducts k X.carrier

/-- The tensor product of the underlying category is additive in each variable. -/
instance monoidalPreadditive : MonoidalPreadditive X.carrier :=
  IsMultitensor.monoidalPreadditiveB (k := k)

/-- The tensor product of the underlying category is linear in each variable. -/
instance monoidalLinear : MonoidalLinear k X.carrier :=
  IsMultitensor.monoidalLinear

omit [IsAlgClosed k] [CharZero k] [Finite G] in
/-- The vectors of the embedding of the representations into the equivariantization. -/
theorem repFunctor_vec :
    Equivariant.IsRepEmbeddingVia (repFunctor (k := k) X.crossed.action)
      fun V => repVec X.carrier V :=
  isRepEmbeddingVia_repFunctor X.crossed

/-- The equivariantization with the induced braiding and the embedding of the representations. -/
def obj : BraidedFusionContainingRep.{w, v, max u v w} k G where
  carrier := Equivariant X.crossed.action
  braiding := X.crossed.equivariantBraidedCategory
  isFusion := Equivariant.isFusion k X.crossed.action
  embedding := repFunctor (k := k) X.crossed.action
  embeddingBraided := repFunctorBraided X.crossed
  embedding_isTensorFunctor := isTensorFunctor_repFunctor X.crossed
  embedding_full := (repFunctor_fullyFaithful (k := k) X.crossed.action IsFusion.unit_end).1
  embedding_faithful :=
    (repFunctor_fullyFaithful (k := k) X.crossed.action IsFusion.unit_end).2

variable {X} {X' X'' : BraidedGCrossedFusion.{w, w, v, u} k G}

/-- The isomorphism over the representations that carries vectors to vectors. -/
def repIso (F : X ⟶ X') :
    repFunctor (k := k) X.crossed.action ⋙ F.equivariantFunctor ≅
      repFunctor (k := k) X'.crossed.action :=
  haveI := F.isTensorFunctor.additive
  haveI := F.isTensorFunctor.linear
  (repFunctor_vec X).mapIso (repFunctor_vec X') F.η_γ

/-- The isomorphism over the representations is monoidal. -/
instance repIso_isMonoidal (F : X ⟶ X') : NatTrans.IsMonoidal (repIso F).hom :=
  haveI := F.isTensorFunctor.additive
  haveI := F.isTensorFunctor.linear
  Equivariant.IsRepEmbeddingVia.mapIso_isMonoidal (repFunctor_vec X) (repFunctor_vec X') F.η_γ

/-- The functor of equivariantizations, braided and over the representations. -/
def map (F : X ⟶ X') : obj X ⟶ obj X' where
  functor := F.equivariantFunctor
  braided :=
    { toMonoidal := F.equivariantFunctor_monoidal
      braided := fun A B => Equivariant.hom_ext
        (haveI := F.isTensorFunctor.additive
         BraidedGCrossed.map_flipIso F.η_γ F.map_component F.map_braiding A.obj B) }
  isTensorFunctor := BraidedGCrossed.isTensorFunctor_mapFunctor F.isTensorFunctor F.η_γ
  compIso := repIso F
  compIso_monoidal := repIso_isMonoidal F

/-- The transformation of equivariantizations of a transformation. -/
def map₂ {F F' : X ⟶ X'} (τ : F ⟶ F') : map F ⟶ map F' where
  app := Equivariant.mapNatTrans F.η_γ F'.η_γ fun g A => (τ.comm g A).symm
  isMonoidal :=
    haveI := τ.isMonoidal
    Equivariant.mapNatTrans_isMonoidal F.η_γ F'.η_γ fun g A => (τ.comm g A).symm
  comm V :=
    haveI := τ.isMonoidal
    haveI := F.isTensorFunctor.additive
    haveI := F.isTensorFunctor.linear
    haveI := F'.isTensorFunctor.additive
    haveI := F'.isTensorFunctor.linear
    congrArg (fun t => NatTrans.app t V)
      ((repFunctor_vec X).whiskerLeft_mapNatTrans_mapIso (repFunctor_vec X') F.η_γ F'.η_γ
        fun g A => (τ.comm g A).symm)

/-- The comparison for a composite, identities on underlying objects. -/
def compFunctorIso (F : X ⟶ X') (F' : X' ⟶ X'') :
    (F ≫ F').equivariantFunctor ≅ F.equivariantFunctor ⋙ F'.equivariantFunctor :=
  NatIso.ofComponents
    (fun A => Equivariant.isoMk (X := (F ≫ F').equivariantFunctor.obj A)
      (Y := F'.equivariantFunctor.obj (F.equivariantFunctor.obj A))
      (Iso.refl (F'.functor.obj (F.functor.obj A.obj))) fun g => by
        change (X''.crossed.action.F g).map (𝟙 _) ≫ (F'.η g).inv.app (F.functor.obj A.obj) ≫
            F'.functor.map ((F.η g).inv.app A.obj ≫ F.functor.map (A.u g).hom) =
          (((F'.η g).inv.app (F.functor.obj A.obj) ≫ F'.functor.map ((F.η g).inv.app A.obj)) ≫
            F'.functor.map (F.functor.map (A.u g).hom)) ≫ 𝟙 _
        simp)
    fun f => Equivariant.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The comparison for an identity, identities on underlying objects. -/
def idFunctorIso (X : BraidedGCrossedFusion.{w, w, v, u} k G) :
    BraidedGCrossed.Hom.equivariantFunctor (𝟙 X) ≅ 𝟭 (Equivariant X.crossed.action) :=
  NatIso.ofComponents
    (fun A => Equivariant.isoMk
      (X := (BraidedGCrossed.Hom.equivariantFunctor (𝟙 X)).obj A) (Y := A)
      (Iso.refl A.obj) fun g => by
        change (X.crossed.action.F g).map (𝟙 _) ≫ (A.u g).hom = ((𝟙 _ ≫ 𝟙 _) ≫ (A.u g).hom) ≫ 𝟙 _
        simp)
    fun f => Equivariant.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The comparison for a composite. -/
def mapComp (F : X ⟶ X') (F' : X' ⟶ X'') : map (F ≫ F') ≅ map F ≫ map F' :=
  BraidedFusionContainingRep.isoMk (compFunctorIso F F')
    { unit := Equivariant.hom_ext (Category.comp_id _)
      tensor := fun A B => Equivariant.hom_ext <| by
        refine (Category.comp_id _).trans (Eq.trans (Category.id_comp _).symm (congrArg (· ≫ _) ?_))
        exact ((Equivariant.tensorHom_val ((compFunctorIso F F').hom.app A)
          ((compFunctorIso F F').hom.app B)).trans (id_tensorHom_id _ _)).symm }
    fun V => by
      have := F.isTensorFunctor.additive
      have := F.isTensorFunctor.linear
      have := F'.isTensorFunctor.additive
      have := F'.isTensorFunctor.linear
      have := (F ≫ F').isTensorFunctor.additive
      have := (F ≫ F').isTensorFunctor.linear
      refine Equivariant.hom_ext ((Category.id_comp _).trans ?_)
      refine (((repFunctor_vec X).comp_mapFunctor (F ≫ F').η_γ).2.1 V _).1
        (LinearMap.ext fun x => ?_)
      exact ((repFunctor_vec X).map_comp_mapIso (repFunctor_vec X') F.η_γ (repFunctor_vec X'')
        F'.η_γ V x).trans ((repFunctor_vec X).map_mapIso (repFunctor_vec X'') (F ≫ F').η_γ V x).symm

/-- The comparison for an identity. -/
def mapId (X : BraidedGCrossedFusion.{w, w, v, u} k G) : map (𝟙 X) ≅ 𝟙 (obj X) :=
  BraidedFusionContainingRep.isoMk (idFunctorIso X)
    { unit := Equivariant.hom_ext (Category.comp_id _)
      tensor := fun A B => Equivariant.hom_ext <| by
        refine (Category.comp_id _).trans (Eq.trans (Category.id_comp _).symm (congrArg (· ≫ _) ?_))
        exact ((Equivariant.tensorHom_val ((idFunctorIso X).hom.app A)
          ((idFunctorIso X).hom.app B)).trans (id_tensorHom_id _ _)).symm }
    fun V => by
      have := (𝟙 X : X ⟶ X).isTensorFunctor.additive
      have := (𝟙 X : X ⟶ X).isTensorFunctor.linear
      refine Equivariant.hom_ext ((Category.id_comp _).trans ?_)
      refine (((repFunctor_vec X).comp_mapFunctor (𝟙 X : X ⟶ X).η_γ).2.1 V _).1
        (LinearMap.ext fun x => ?_)
      refine Eq.trans ?_ ((repFunctor_vec X).map_mapIso (repFunctor_vec X) (𝟙 X : X ⟶ X).η_γ V x).symm
      change (𝟙 _ ≫ repVec X.carrier V x) ≫ 𝟙 _ = _
      simp
      rfl

end Equivariantization

open Equivariantization in
/-- The equivariantization, from braided `G`-crossed fusion categories to braided fusion
categories containing the representations of `G`. -/
def equivariantization :
    BraidedGCrossedFusion.{w, w, v, u} k G ⥤ᵖ
      BraidedFusionContainingRep.{w, v, max u v w} k G where
  obj := Equivariantization.obj
  map := Equivariantization.map
  map₂ := Equivariantization.map₂
  map₂_id _ := BraidedFusionContainingRep.hom₂_ext (NatTrans.ext (funext fun _ =>
    Equivariant.hom_ext rfl))
  map₂_comp _ _ := BraidedFusionContainingRep.hom₂_ext (NatTrans.ext (funext fun _ =>
    Equivariant.hom_ext rfl))
  mapId := Equivariantization.mapId
  mapComp := Equivariantization.mapComp
  map₂_whisker_left F F₁ F₂ τ := BraidedFusionContainingRep.hom₂_ext
    (NatTrans.ext (funext fun A => Equivariant.hom_ext (by
      change τ.app.app (F.functor.obj A.obj) = 𝟙 (F₁.functor.obj (F.functor.obj A.obj)) ≫
        τ.app.app (F.functor.obj A.obj) ≫ 𝟙 (F₂.functor.obj (F.functor.obj A.obj))
      simp)))
  map₂_whisker_right {_ _ _ F₁ F₂} τ F := BraidedFusionContainingRep.hom₂_ext
    (NatTrans.ext (funext fun A => Equivariant.hom_ext (by
      change F.functor.map (τ.app.app A.obj) = 𝟙 (F.functor.obj (F₁.functor.obj A.obj)) ≫
        F.functor.map (τ.app.app A.obj) ≫ 𝟙 (F.functor.obj (F₂.functor.obj A.obj))
      simp)))
  map₂_associator F F' F'' := BraidedFusionContainingRep.hom₂_ext
    (NatTrans.ext (funext fun A => Equivariant.hom_ext (by
      let P := F'.functor.obj (F.functor.obj A.obj)
      change 𝟙 (F''.functor.obj P) = 𝟙 (F''.functor.obj P) ≫ F''.functor.map (𝟙 P) ≫
        𝟙 (F''.functor.obj P) ≫ 𝟙 (F''.functor.obj P) ≫ 𝟙 (F''.functor.obj P)
      simp)))
  map₂_left_unitor F := BraidedFusionContainingRep.hom₂_ext
    (NatTrans.ext (funext fun A => Equivariant.hom_ext (by
      change 𝟙 (F.functor.obj A.obj) = 𝟙 (F.functor.obj A.obj) ≫ F.functor.map (𝟙 A.obj) ≫
        𝟙 (F.functor.obj A.obj)
      simp)))
  map₂_right_unitor F := BraidedFusionContainingRep.hom₂_ext
    (NatTrans.ext (funext fun A => Equivariant.hom_ext (by
      change 𝟙 (F.functor.obj A.obj) = 𝟙 (F.functor.obj A.obj) ≫ 𝟙 (F.functor.obj A.obj) ≫
        𝟙 (F.functor.obj A.obj)
      simp)))

/-- The pseudofunctor is the equivariantization. -/
theorem isEquivariantizationFunctor_equivariantization :
    IsEquivariantizationFunctor (equivariantization (k := k) (G := G) :
      BraidedGCrossedFusion.{w, w, v, u} k G ⥤ᵖ _) := by
  refine ⟨fun X => 𝟭 (Equivariant X.crossed.action),
    fun X => (inferInstance : (𝟭 (Equivariant X.crossed.action)).Monoidal),
    fun X => ⟨?_, ?_, ?_, ?_⟩,
    fun X V => repVec X.carrier V, fun X => ?_,
    fun X X' F => Iso.refl (BraidedGCrossed.Hom.equivariantFunctor F),
    fun X X' F => ?_, ?_, ?_, ?_, ?_⟩
  · exact IsTensorFunctor.id k (Equivariant X.crossed.action)
  · exact inferInstanceAs (𝟭 (Equivariant X.crossed.action)).IsEquivalence
  · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := Equivariantization.repFunctor_vec X
    exact ⟨fun V => repVec X.carrier V, h₁, h₂, h₃, h₄.trans (Category.id_comp _).symm,
      fun V V' x x' => (h₅ V V' x x').trans
        (congrArg (fun t => _ ≫ _ ≫ t) (Category.id_comp _).symm)⟩
  · exact ⟨X.crossed.equivariantBraidedCategory,
      fun A B g W hW j => X.crossed.whiskerRight_comp_equivariantBraiding A B hW j,
      fun A B => (Category.id_comp _).trans (Category.comp_id _).symm⟩
  · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := Equivariantization.repFunctor_vec X
    exact ⟨h₁, h₂, h₃, h₄.trans (Category.id_comp _).symm,
      fun V V' x x' => (h₅ V V' x x').trans
        (congrArg (fun t => _ ≫ _ ≫ t) (Category.id_comp _).symm)⟩
  · refine @NatTrans.IsMonoidal.mk _ _ _ _ _ _ _ _ _ (_) (_) ?_ ?_
    · refine Equivariant.hom_ext ?_
      change (𝟙 _ ≫ ε F.functor) ≫ 𝟙 _ = ε F.functor ≫ F.functor.map (𝟙 _)
      simp
    · intro A B
      refine Equivariant.hom_ext (Eq.trans ?_ (congrArg (· ≫ _) (Equivariant.tensorHom_val
        (𝟙 (BraidedGCrossed.Hom.equivariantFunctor F |>.obj A))
        (𝟙 (BraidedGCrossed.Hom.equivariantFunctor F |>.obj B)))).symm)
      change (𝟙 _ ≫ μ F.functor A.obj B.obj) ≫ 𝟙 _ =
        (𝟙 (F.functor.obj A.obj) ⊗ₘ 𝟙 (F.functor.obj B.obj)) ≫
          μ F.functor A.obj B.obj ≫ F.functor.map (𝟙 _)
      simp
  · intro X X' F F' τ A
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · intro X X' X'' F F' A
    let P := F.functor.obj A.obj
    change 𝟙 (F'.functor.obj P) = 𝟙 (F'.functor.obj P) ≫ 𝟙 (F'.functor.obj P) ≫ F'.functor.map (𝟙 P)
    simp
  · intro X A
    change 𝟙 A.obj = 𝟙 A.obj
    rfl
  · intro X X' F V x
    have := F.isTensorFunctor.additive
    have := F.isTensorFunctor.linear
    have h := (Equivariantization.repFunctor_vec X).map_mapIso
      (Equivariantization.repFunctor_vec X') F.η_γ V x
    refine Eq.trans ?_ h
    refine Eq.trans (congrArg (fun t => ε F.functor ≫ F.functor.map (repVec X.carrier V x) ≫ t)
      (Category.id_comp _)) ?_
    exact (Category.assoc _ _ _).symm

end TensorCat.Gauging

end

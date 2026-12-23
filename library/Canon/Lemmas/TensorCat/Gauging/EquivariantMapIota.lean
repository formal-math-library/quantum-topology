/-
Equivariantizations of functors over the representations of the group.
-/
import Canon.Lemmas.TensorCat.Gauging.EquivariantMapRep
import Canon.Lemmas.TensorCat.Gauging.RepEmbedding

/-!
# Equivariantization is functorial over the representations

An equivariant linear monoidal functor `F` gives a functor `F^G` between equivariantizations
with a monoidal isomorphism `ι ⋙ F^G ≅ ι'` over the embeddings of the representations that
carries vectors to vectors. These isomorphisms respect the composites and the compatible monoidal
transformations.

## Main definitions

* `TensorCat.Equivariant.IsRepEmbeddingVia.mapIso`: the isomorphism over the representations.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v v' v'' u u' u''

namespace TensorCat

namespace Equivariant

open Gauging

variable {k : Type w} [Field k] {G : Type w} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {T : GroupAction G C}
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] {T' : GroupAction G D}
  [∀ g, (T'.F g).Additive]
  {ι : Rep.FinDim k G ⥤ Equivariant T} [ι.Monoidal]
  {ι' : Rep.FinDim k G ⥤ Equivariant T'} [ι'.Monoidal]
  {v : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k] (𝟙_ C ⟶ (ι.obj V).obj)}
  {v' : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k] (𝟙_ D ⟶ (ι'.obj V).obj)}
  (hv : IsRepEmbeddingVia ι v) (hv' : IsRepEmbeddingVia ι' v')
  {F : C ⥤ D} [F.Monoidal] [F.Additive] [Functor.Linear k F]
  {e : ∀ g : G, T.F g ⋙ F ≅ F ⋙ T'.F g} [∀ g, NatTrans.IsMonoidal (e g).hom]
  (hγ : CompatibleWithγ F e)

/-- The isomorphism over the representations between the equivariantization of an equivariant
functor and the embeddings. -/
noncomputable def IsRepEmbeddingVia.mapIso : ι ⋙ mapFunctor hγ ≅ ι' :=
  ((hv.comp_mapFunctor hγ).exists_iso hv').choose

/-- The isomorphism over the representations is monoidal. -/
instance IsRepEmbeddingVia.mapIso_isMonoidal : NatTrans.IsMonoidal (hv.mapIso hv' hγ).hom :=
  ((hv.comp_mapFunctor hγ).exists_iso hv').choose_spec.1

/-- The isomorphism over the representations carries vectors to vectors. -/
@[reassoc]
theorem IsRepEmbeddingVia.map_mapIso (V : Rep.FinDim k G) (x : V.obj.V) :
    mapVec F (v V) x ≫ ((hv.mapIso hv' hγ).hom.app V).1 = v' V x :=
  ((hv.comp_mapFunctor hγ).exists_iso hv').choose_spec.2 V x

/-- The isomorphism over the representations is the only one carrying vectors to vectors. -/
theorem IsRepEmbeddingVia.mapIso_hom_eq {φ : ι ⋙ mapFunctor hγ ⟶ ι'}
    (hφ : ∀ V x, mapVec F (v V) x ≫ (φ.app V).1 = v' V x) :
    φ = (hv.mapIso hv' hγ).hom :=
  (hv.comp_mapFunctor hγ).natTrans_ext fun V x =>
    (hφ V x).trans (hv.map_mapIso hv' hγ V x).symm

/-- A compatible monoidal transformation respects the isomorphisms over the
representations. -/
theorem IsRepEmbeddingVia.whiskerLeft_mapNatTrans_mapIso {F' : C ⥤ D} [F'.Monoidal] [F'.Additive]
    [Functor.Linear k F'] {e' : ∀ g : G, T.F g ⋙ F' ≅ F' ⋙ T'.F g}
    [∀ g, NatTrans.IsMonoidal (e' g).hom] (hγ' : CompatibleWithγ F' e') {τ : F ⟶ F'}
    [NatTrans.IsMonoidal τ] (hτ : CompatibleWithAction e e' τ) :
    Functor.whiskerLeft ι (mapNatTrans hγ hγ' hτ) ≫ (hv.mapIso hv' hγ').hom =
      (hv.mapIso hv' hγ).hom :=
  hv.mapIso_hom_eq hv' hγ fun V x => by
    have h := hv.map_mapIso hv' hγ' V x
    rw [mapVec_apply] at h ⊢
    rw [← h, ← NatTrans.IsMonoidal.unit (τ := τ)]
    change (ε F ≫ F.map (v V x)) ≫ τ.app (ι.obj V).obj ≫ _ =
      ((ε F ≫ τ.app (𝟙_ C)) ≫ F'.map (v V x)) ≫ _
    simp only [Category.assoc]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (ε F ≫ ·) (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact τ.naturality_assoc (v V x) _

variable {B : Type u''} [Category.{v''} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear k B] {T'' : GroupAction G B}
  [∀ g, (T''.F g).Additive]
  {ι'' : Rep.FinDim k G ⥤ Equivariant T''} [ι''.Monoidal]
  {v'' : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k] (𝟙_ B ⟶ (ι''.obj V).obj)}
  (hv'' : IsRepEmbeddingVia ι'' v'')
  {F' : D ⥤ B} [F'.Monoidal] [F'.Additive] [Functor.Linear k F']
  {e' : ∀ g : G, T'.F g ⋙ F' ≅ F' ⋙ T''.F g} [∀ g, NatTrans.IsMonoidal (e' g).hom]

/-- In a composite, the isomorphisms over the representations carry vectors to vectors. -/
theorem IsRepEmbeddingVia.map_comp_mapIso (hγ' : CompatibleWithγ F' e') (V : Rep.FinDim k G)
    (x : V.obj.V) :
    mapVec (F ⋙ F') (v V) x ≫ F'.map ((hv.mapIso hv' hγ).hom.app V).1 ≫
      ((hv'.mapIso hv'' hγ').hom.app V).1 = v'' V x := by
  have h := hv.map_mapIso hv' hγ V x
  have h' := hv'.map_mapIso hv'' hγ' V x
  rw [mapVec_apply] at h h'
  have h2 : F'.map (ε F) ≫ F'.map (F.map (v V x)) ≫
      F'.map ((hv.mapIso hv' hγ).hom.app V).1 = F'.map (v' V x) :=
    ((congrArg (F'.map (ε F) ≫ ·) (F'.map_comp _ _).symm).trans (F'.map_comp _ _).symm).trans
      (congrArg F'.map ((Category.assoc _ _ _).symm.trans h))
  rw [mapVec_apply]
  change ((ε F' ≫ F'.map (ε F)) ≫ F'.map (F.map (v V x))) ≫ _ = _
  simp only [Category.assoc]
  refine Eq.trans (congrArg (ε F' ≫ ·) ?_) ((Category.assoc _ _ _).symm.trans h')
  exact (reassoc_of% h2) _

end Equivariant

end TensorCat

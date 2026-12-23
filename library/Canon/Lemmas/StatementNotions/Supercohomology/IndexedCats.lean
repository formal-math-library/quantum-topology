import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Along
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.OverReindex

/-!
# Linear Gray categories with varying sets of objects

Linear Gray categories with a central functor form one category for all sets of objects: a morphism
is a map of the sets of objects with a morphism to the restriction along it.  The relative tensor
product over super vector spaces is a functor there, on the product of the sets of objects.

## Main definitions

* `IndexedCat k E`: linear Gray categories with a central functor from `E`, on any set of objects.
* `IndexedCat.over`: the relative tensor product over super vector spaces.
-/

universe w u v₁ u₁

open CategoryTheory HigherFusion TensorCat FurtherProofs.RelativeProduct
open HigherFusion.CentralCat (reindexHom)

namespace FurtherProofs.MultifusionClassification

/-- A linear Gray category with a central functor from `E`, on any set of objects. -/
structure IndexedCat (k : Type w) [Field k] (E : Type u₁) [Category.{v₁} E] [Preadditive E]
    [Linear k E] [MonoidalCategory E] [BraidedCategory E] where
  /-- The set of objects. -/
  index : Type
  /-- The linear Gray category with its central functor. -/
  toCentralCat : CentralCat.{w, u} k index E

namespace IndexedCat

section

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E]

/-- The morphisms, with any map of the sets of objects. -/
@[ext]
structure Hom (X Y : IndexedCat.{w, u} k E) where
  /-- The map of the sets of objects. -/
  onIndex : X.index → Y.index
  /-- The morphism to the restriction. -/
  toHom : X.toCentralCat ⟶ Y.toCentralCat.reindex onIndex

instance : Category (IndexedCat.{w, u} k E) where
  Hom := Hom
  id X := ⟨id, 𝟙 X.toCentralCat⟩
  comp f g := ⟨g.onIndex ∘ f.onIndex, f.toHom ≫ reindexHom f.onIndex g.toHom⟩
  id_comp f := Hom.ext rfl (heq_of_eq (Category.id_comp f.toHom))
  comp_id f := Hom.ext rfl (heq_of_eq (Category.comp_id f.toHom))
  assoc f _ _ := Hom.ext rfl (heq_of_eq (Category.assoc f.toHom _ _))

end

variable {k : Type u} [Field k] [IsAlgClosed k]

section

variable {ι κ μ : Type} {X Y : CentralCat.{u, u} k μ (SuperVec k).1}
  {X' Y' : CentralCat.{u, u} k κ (SuperVec k).1} {X'' Y'' : CentralCat.{u, u} k ι (SuperVec k).1}

/-- The product of two morphisms to restrictions. -/
noncomputable def overReindexed (c : μ → κ) (f : X ⟶ X'.reindex c) (g : Y ⟶ Y'.reindex c) :
    MultifusionClassification.over X Y ⟶ (MultifusionClassification.over X' Y').reindex c :=
  overMap f g ≫ (productOverReindex c X' (𝟭 _) Y').hom

theorem overReindexed_id (X Y : CentralCat.{u, u} k μ (SuperVec k).1) :
    overReindexed (X' := X) (Y' := Y) id (𝟙 X) (𝟙 Y) = 𝟙 (MultifusionClassification.over X Y) := by
  have h := eq_of_heq (productOverReindex_id (t := 𝟭 (SuperVec k).1) X Y)
  exact (congrArg₂ (· ≫ ·) (overMap_id X Y) h).trans (Category.comp_id _)

theorem overReindexed_comp (c : μ → κ) (d : κ → ι) (f : X ⟶ X'.reindex c) (g : Y ⟶ Y'.reindex c)
    (f' : X' ⟶ X''.reindex d) (g' : Y' ⟶ Y''.reindex d) :
    overReindexed (X' := X'') (Y' := Y'') (d ∘ c) (f ≫ reindexHom c f') (g ≫ reindexHom c g') =
      overReindexed c f g ≫ reindexHom c (overReindexed d f' g') := by
  have h := eq_of_heq (productOverReindex_comp (t := 𝟭 (SuperVec k).1) d X'' Y'' c)
  have h' : overMap (reindexHom c f') (reindexHom c g') ≫
      (productOverReindex c (X''.reindex d) (𝟭 _) (Y''.reindex d)).hom =
        (productOverReindex c X' (𝟭 _) Y').hom ≫ reindexHom c (overMap f' g') :=
    productOverReindex_naturality c _ (overIdentity f') g'
  refine (congrArg₂ (· ≫ ·) (overMap_comp f (reindexHom c f') g (reindexHom c g')) h).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h').trans (Category.assoc _ _ _)))).trans (Category.assoc _ _ _).symm)

end

/-- The relative tensor product over super vector spaces, on the product of the sets of objects. -/
noncomputable def over : IndexedCat.{u, u} k (SuperVec k).1 × IndexedCat.{u, u} k (SuperVec k).1 ⥤
    IndexedCat.{u, u} k (SuperVec k).1 where
  obj X := ⟨X.1.index × X.2.index, MultifusionClassification.over
    (X.1.toCentralCat.reindex Prod.fst) (X.2.toCentralCat.reindex Prod.snd)⟩
  map {X Y} f := ⟨Prod.map f.1.onIndex f.2.onIndex,
    overReindexed (X' := Y.1.toCentralCat.reindex Prod.fst) (Y' := Y.2.toCentralCat.reindex Prod.snd)
      (Prod.map f.1.onIndex f.2.onIndex)
      (reindexHom (Prod.fst : X.1.index × X.2.index → _) f.1.toHom)
      (reindexHom (Prod.snd : X.1.index × X.2.index → _) f.2.toHom)⟩
  map_id _ := Hom.ext rfl (heq_of_eq (overReindexed_id _ _))
  map_comp {X Y Z} f g := Hom.ext rfl (heq_of_eq (overReindexed_comp
    (X'' := Z.1.toCentralCat.reindex Prod.fst) (Y'' := Z.2.toCentralCat.reindex Prod.snd)
    (X' := Y.1.toCentralCat.reindex Prod.fst) (Y' := Y.2.toCentralCat.reindex Prod.snd)
    (Prod.map f.1.onIndex f.2.onIndex) (Prod.map g.1.onIndex g.2.onIndex)
      (reindexHom (Prod.fst : X.1.index × X.2.index → _) f.1.toHom)
      (reindexHom (Prod.snd : X.1.index × X.2.index → _) f.2.toHom)
      (reindexHom (Prod.fst : Y.1.index × Y.2.index → _) g.1.toHom)
      (reindexHom (Prod.snd : Y.1.index × Y.2.index → _) g.2.toHom)))

end IndexedCat

end FurtherProofs.MultifusionClassification

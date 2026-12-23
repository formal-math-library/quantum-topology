import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.DenseIso
import Canon.Lemmas.StatementNotions.Supercohomology.ArrowSummands
import Canon.Lemmas.StatementNotions.Supercohomology.IndexedUnit

/-!
# Summands of 1-morphisms, for varying sets of objects

Linear Gray categories with a central functor, on any set of objects, are completed by summands of
1-morphisms.

## Main definitions

* `IndexedCat.arrowSummands`: the completion, as a functor.
* `IndexedCat.arrowSummandsInclusion`: the inclusion.
-/

universe w u v₁ u₁

open CategoryTheory HigherFusion
open HigherFusion.CentralCat (reindexHom)

namespace FurtherProofs.MultifusionClassification.IndexedCat

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] {ι κ : Type}

section

variable {X Y : CentralCat.{w, u} k ι E} {X' Y' : CentralCat.{w, u} k κ E}

/-- A morphism that fixes the objects. -/
def ofHom (p : X ⟶ Y) : (⟨ι, X⟩ : IndexedCat.{w, u} k E) ⟶ ⟨ι, Y⟩ := ⟨id, p⟩

theorem ofHom_naturality {c : ι → κ} {p : X ⟶ Y} {p' : X' ⟶ Y'} {f : X ⟶ X'.reindex c}
    {g : Y ⟶ Y'.reindex c} (h : p ≫ g = f ≫ reindexHom c p') :
    (⟨c, f⟩ : (⟨ι, X⟩ : IndexedCat.{w, u} k E) ⟶ ⟨κ, X'⟩) ≫ ofHom p' =
      ofHom p ≫ (⟨c, g⟩ : (⟨ι, Y⟩ : IndexedCat.{w, u} k E) ⟶ ⟨κ, Y'⟩) :=
  Hom.ext rfl (heq_of_eq h.symm)

/-- Morphisms with equal functors and equal composites with a morphism are equal. -/
theorem hom_ext_of_comp {p : X ⟶ Y} {Z : IndexedCat.{w, u} k E}
    {F G : (⟨ι, Y⟩ : IndexedCat.{w, u} k E) ⟶ Z} (h : F.onIndex = G.onIndex)
    (h₁ : F.toHom.functor ≍ G.toHom.functor) (h₂ : ofHom p ≫ F = ofHom p ≫ G) : F = G := by
  obtain ⟨c, F⟩ := F
  obtain ⟨d, G⟩ := G
  obtain rfl : c = d := h
  have h₃ : p ≫ F = p ≫ G := eq_of_heq (Hom.mk.inj h₂).2
  exact congrArg (Hom.mk c) (MultifusionClassification.hom_ext_of_comp (eq_of_heq h₁) h₃)

end

variable {X : CentralCat.{w, u} k ι E} {Y : CentralCat.{w, u} k κ E} (c : ι → κ)
  (f : X ⟶ Y.reindex c)

variable (X) in
/-- The inclusion in the summands of 1-morphisms. -/
noncomputable abbrev toArrowSummands : X ⟶ MultifusionClassification.arrowSummands.obj X :=
  MultifusionClassification.arrowSummandsInclusion.app X

variable (X) in
theorem isAdditivelyDense_toArrowSummands : IsAdditivelyDense (toArrowSummands X).functor :=
  isAdditivelyDense_arrowInclusion X.toGrayCat

theorem functor_comp_toArrowSummands : (f ≫ reindexHom c (toArrowSummands Y)).functor =
    (toArrowSummands X).functor ≫ arrowFunctor.map f.functor :=
  arrowInclusion.naturality f.functor

/-- Morphisms to restrictions extend to the summands of 1-morphisms. -/
noncomputable def extendArrows : MultifusionClassification.arrowSummands.obj X ⟶
    (MultifusionClassification.arrowSummands.obj Y).reindex c :=
  factorHom (isAdditivelyDense_toArrowSummands X) (functor_comp_toArrowSummands c f)

theorem toArrowSummands_extendArrows :
    toArrowSummands X ≫ extendArrows c f = f ≫ reindexHom c (toArrowSummands Y) :=
  comp_factorHom (isAdditivelyDense_toArrowSummands X) (functor_comp_toArrowSummands c f)

section

variable {X Y Z : IndexedCat.{w, u} k E} (f : X ⟶ Y)

/-- The map on the summands of 1-morphisms. -/
noncomputable def mapArrows : IndexedCat.mk X.index
      (MultifusionClassification.arrowSummands.obj X.toCentralCat) ⟶
    ⟨Y.index, MultifusionClassification.arrowSummands.obj Y.toCentralCat⟩ :=
  ⟨f.onIndex, extendArrows f.onIndex f.toHom⟩

theorem comp_ofHom_toArrowSummands : f ≫ ofHom (toArrowSummands Y.toCentralCat) =
    ofHom (toArrowSummands X.toCentralCat) ≫ mapArrows f :=
  ofHom_naturality (toArrowSummands_extendArrows f.onIndex f.toHom)

variable (X) in
theorem mapArrows_id : mapArrows (𝟙 X) = 𝟙 _ :=
  hom_ext_of_comp (p := toArrowSummands X.toCentralCat) rfl HEq.rfl
    ((comp_ofHom_toArrowSummands (𝟙 X)).symm.trans
      ((Category.id_comp _).trans (Category.comp_id _).symm))

theorem mapArrows_comp (g : Y ⟶ Z) : mapArrows (f ≫ g) = mapArrows f ≫ mapArrows g := by
  refine hom_ext_of_comp (p := toArrowSummands X.toCentralCat) rfl HEq.rfl ?_
  rw [← comp_ofHom_toArrowSummands, Category.assoc, comp_ofHom_toArrowSummands, ← Category.assoc,
    comp_ofHom_toArrowSummands, Category.assoc]

end

/-- The summands of 1-morphisms, as a functor. -/
noncomputable def arrowSummands : IndexedCat.{w, u} k E ⥤ IndexedCat.{w, u} k E where
  obj X := ⟨X.index, MultifusionClassification.arrowSummands.obj X.toCentralCat⟩
  map := mapArrows
  map_id := mapArrows_id
  map_comp := mapArrows_comp

/-- The inclusion in the summands of 1-morphisms. -/
noncomputable def arrowSummandsInclusion : 𝟭 (IndexedCat.{w, u} k E) ⟶ arrowSummands where
  app X := ofHom (toArrowSummands X.toCentralCat)
  naturality _ _ := comp_ofHom_toArrowSummands

/-- The summands of 1-morphisms carry twists to twists. -/
theorem arrowSummands_map_twist (θ : MonoidalInvolution E) (X : IndexedCat.{w, u} k E) :
    arrowSummands.map ((twist θ).app X) = (twist θ).app (arrowSummands.obj X) :=
  hom_ext_of_comp (p := toArrowSummands X.toCentralCat) rfl (heq_of_eq (arrowFunctor.map_id _))
    ((comp_ofHom_toArrowSummands ((twist θ).app X)).symm.trans ((twist θ).naturality _).symm)

end FurtherProofs.MultifusionClassification.IndexedCat

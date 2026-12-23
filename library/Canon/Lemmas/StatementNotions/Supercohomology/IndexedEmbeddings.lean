import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.DenseIsomorphisms
import Canon.Lemmas.StatementNotions.Supercohomology.ArrowSummandMaps
import Canon.Lemmas.StatementNotions.Supercohomology.IndexedSummands

/-!
# Dense embeddings on varying sets of objects

Products over super vector spaces of dense embeddings are dense embeddings, and dense embeddings are
weak equivalences of the summands of 1-morphisms, for morphisms with any map of the sets of objects.

## Main results

* `IndexedCat.isDenseEmbedding_over_map`: products of dense embeddings.
* `IndexedCat.weakEquivalences_arrowSummands_map`: summands of 1-morphisms.
-/

universe w u v₁ u₁

open CategoryTheory HigherFusion TensorCat
open HigherFusion.CentralCat (reindexHom weakEquivalences)

namespace FurtherProofs.MultifusionClassification

/-- Restrictions of dense embeddings are dense embeddings. -/
theorem IsDenseEmbedding.reindex {k : Type w} [Field k] {ι κ : Type}
    {D D' : LinearGrayCat.{w, u} k ι} {Φ : D ⟶ D'} (hΦ : IsDenseEmbedding Φ) (c : κ → ι) :
    IsDenseEmbedding ((LinearGrayCat.reindexFunctor c).map Φ) where
  faithful := hΦ.faithful
  full := hΦ.full
  exists_retract := hΦ.exists_retract
  exists_retract_id := hΦ.exists_retract_id

namespace IndexedCat

/-- Products over super vector spaces of dense embeddings are dense embeddings. -/
theorem isDenseEmbedding_over_map {k : Type u} [Field k] [IsAlgClosed k]
    {X Y X' Y' : IndexedCat.{u, u} k (SuperVec k).1} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : IsDenseEmbedding f.toHom.functor) (hg : IsDenseEmbedding g.toHom.functor) :
    IsDenseEmbedding (IndexedCat.over.map (X := (X, Y)) (Y := (X', Y')) (f, g)).toHom.functor :=
  (isDenseEmbedding_overMap (Φ := reindexHom (Prod.fst : X.index × Y.index → X.index) f.toHom)
    (Ψ := reindexHom (Prod.snd : X.index × Y.index → Y.index) g.toHom) (hf.reindex Prod.fst)
      (hg.reindex Prod.snd)).comp (isDenseEmbedding_hom (RelativeProduct.reindexProduct
        (Prod.map f.onIndex g.onIndex) (X'.toCentralCat.reindex Prod.fst)
          (restricted (𝟭 _) (Y'.toCentralCat.reindex Prod.snd))))

/-- Dense embeddings are weak equivalences of the summands of 1-morphisms. -/
theorem weakEquivalences_arrowSummands_map {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E]
    [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E]
    {X Y : IndexedCat.{w, u} k E} {f : X ⟶ Y} (hf : IsDenseEmbedding f.toHom.functor) :
    weakEquivalences (arrowSummands.map f).toHom :=
  isEquivalence_endMap (hf.arrowFunctor_map.isWeakEquivalence fun _ _ =>
    isIdempotentComplete_arrowFunctor)

end IndexedCat

end FurtherProofs.MultifusionClassification

import Canon.Lemmas.StatementNotions.Supercohomology.WittProduct

/-!
# The unit of the product in the Witt space

Super vector spaces are a unit of the product in the Witt space: the morphism `x ↦ (x, 1)` to the
product with them is a weak equivalence, natural in `x`.

## Main definitions

* `HigherFusion.WittObject.toProduct`: this morphism.
* `StatementNotions.superObject`: super vector spaces, in the Witt space.

## Main results

* `StatementNotions.zigzag_product_superObject`: super vector spaces are a unit.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory HigherFusion TensorCat
open FurtherProofs.MultifusionClassification
open FurtherProofs.RelativeProduct (IsCompletedDelooping IsDelooping)

noncomputable section

namespace FurtherProofs.MultifusionClassification.IndexedCat

section

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] {X Y Z : IndexedCat.{w, u} k E}

theorem isDenseEmbedding_comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsDenseEmbedding f.toHom.functor)
    (hg : IsDenseEmbedding g.toHom.functor) : IsDenseEmbedding (f ≫ g).toHom.functor :=
  hf.comp (hg.reindex f.onIndex)

variable (X) in
theorem isDenseEmbedding_inclusion :
    IsDenseEmbedding (IndexedCat.arrowSummandsInclusion.app X).toHom.functor :=
  isDenseEmbedding_arrowSummandsInclusion X.toCentralCat

end

variable {k : Type u} [Field k] [IsAlgClosed k] {U : IndexedCat.{u, u} k (SuperVec k).1}
  [Subsingleton U.index] (u : U.index)

/-- The morphism `x ↦ (x, 1)` to the completed product with a linear Gray category with one
object. -/
def completedLeg : 𝟭 _ ⟶ Prod.sectL _ U ⋙ IndexedCat.over ⋙ IndexedCat.arrowSummands :=
  leg U u ≫ Functor.whiskerLeft (Prod.sectL _ U ⋙ IndexedCat.over)
    IndexedCat.arrowSummandsInclusion

variable (hU : IsCompletedDelooping U.toCentralCat) (T : IndexedCat.{u, u} k (SuperVec k).1)

include hU

theorem isDenseEmbedding_leg : IsDenseEmbedding ((leg U u).app T).toHom.functor :=
  (isDenseEmbedding_overLeg Prod.snd (T.toCentralCat.reindex Prod.fst) hU).reindex fun i => (i, u)

theorem isDenseEmbedding_completedLeg :
    IsDenseEmbedding ((completedLeg u).app T).toHom.functor :=
  isDenseEmbedding_comp (isDenseEmbedding_leg u hU T) (isDenseEmbedding_inclusion _)

end FurtherProofs.MultifusionClassification.IndexedCat

namespace HigherFusion.WittObject

/-- A unit of a functor in two variables is one after restriction. -/
def restrictUnit {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (J : C ⥤ D)
    {P : D × D ⥤ D} {U : C} (t : 𝟭 D ⟶ Prod.sectL D (J.obj U) ⋙ P) :
    𝟭 C ⋙ J ⟶ Prod.sectL C U ⋙ J.prod J ⋙ P where
  app X := t.app (J.obj X)
  naturality X _ f := (t.naturality (J.map f)).trans (congrArg
    (fun g => t.app (J.obj X) ≫ P.map (Prod.mkHom (J.map f) g)) (J.map_id U).symm)

instance {k : Type w} [Field k] (U : WittObject.{w, u} k) [Subsingleton U.index] :
    Subsingleton (toIndexed.obj U).index :=
  ‹Subsingleton U.index›

/-- The equivalence `x ↦ (x, 1)` to the product with super vector spaces. -/
def toProduct {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {U : WittObject.{u, u} k} [Subsingleton U.index]
    (hU : IsCompletedDelooping U.toCentralCat) (u : U.index) :
    𝟭 (WittObject.{u, u} k) ⟶ Prod.sectL _ U ⋙ product :=
  toLift isWitt_productIndexed weakEquivalences_productIndexed
    (restrictUnit toIndexed (IndexedCat.completedLeg (U := toIndexed.obj U) u)) fun T =>
      isEquivalence_endMap ((IndexedCat.isDenseEmbedding_completedLeg (U := toIndexed.obj U) u hU
        (toIndexed.obj T)).isWeakEquivalence fun _ _ x y =>
          (T.isMoritaSimplex.isFiniteSemisimple x y).1.toIsIdempotentComplete)

end HigherFusion.WittObject

namespace StatementNotions

/-- Super vector spaces, with one object. -/
def superObject : WittObject.{0, 0} ℂ :=
  ((WittObject.chooseAll ℂ 0).obj
    (Delooping.context (ComplementaryLemmas.SuperFusion.smallSuper ℂ))).base

instance : Subsingleton superObject.index :=
  inferInstanceAs (Subsingleton (Fin 1))

theorem isCompletedDelooping_superObject : IsCompletedDelooping superObject.toCentralCat :=
  IsDelooping.isCompletedDelooping
    { subsingleton i j := ⟨fun _ _ => rfl⟩
      isEquivalence i := by
        rw [Subsingleton.elim i (0 : Fin 1)]
        exact isSuper_smallSuper }

/-- Super vector spaces are a unit of the product in the Witt space. -/
theorem zigzag_product_superObject :
    Zigzag (CategoryTheory.Prod.sectL _ superObject ⋙ WittObject.product) (𝟭 _) :=
  .of_inv (WittObject.toProduct isCompletedDelooping_superObject (0 : Fin 1))

end StatementNotions

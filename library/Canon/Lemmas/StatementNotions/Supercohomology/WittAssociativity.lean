import Canon.Lemmas.StatementNotions.Supercohomology.ArrowDuals
import Canon.Lemmas.StatementNotions.Supercohomology.IndexedEmbeddings
import Canon.Lemmas.StatementNotions.Supercohomology.ProductAssociativity
import Canon.Lemmas.StatementNotions.Supercohomology.WittProduct
import Canon.Lemmas.StatementNotions.Supercohomology.WittSources

/-!
# Associativity of products in the Witt space

The product of two linear 3-categories of the Witt space is the product over super vector spaces,
completed by the summands of its arrows. The product of three factors without the inner completion
maps to both completed products of the three: to the one with brackets on the left by completing the
inner product, and to the one with brackets on the right by the associativity
`IndexedCat.assoc` first. Both maps are weak equivalences.

## Main definitions

* `CompletedProduct.toLeft`, `CompletedProduct.toRight`: the two maps.

## Main results

* `WittObject.zigzag_product_assoc V W`: the functors `T ↦ (T × V) × W` and `T ↦ T × (V × W)` are
  connected by a zigzag of natural transformations.
-/

universe w u v₁ u₁

open CategoryTheory

namespace FurtherProofs.CompletedProduct

variable {C : Type u₁} [Category.{v₁} C] (P : C × C ⥤ C)

/-- The product of two morphisms. -/
abbrev mapTwo {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') : P.obj (A, B) ⟶ P.obj (A', B') :=
  P.map (X := (A, B)) (Y := (A', B')) (f, g)

theorem mapTwo_comp {A A' A'' B B' B'' : C} (f : A ⟶ A') (f' : A' ⟶ A'') (g : B ⟶ B')
    (g' : B' ⟶ B'') : mapTwo P f g ≫ mapTwo P f' g' = mapTwo P (f ≫ f') (g ≫ g') :=
  (P.map_comp (X := (A, B)) (Y := (A', B')) (Z := (A'', B'')) (f, g) (f', g')).symm

/-- Two squares above each other. -/
theorem comp_eq_of_squares {A A' B B' D D' : C} {x : A ⟶ A'} {a' : A' ⟶ B'} {a : A ⟶ B}
    {y : B ⟶ B'} {z : B ⟶ D} {z' : B' ⟶ D'} {w : D ⟶ D'} (h : x ≫ a' = a ≫ y)
    (h' : y ≫ z' = z ≫ w) : x ≫ a' ≫ z' = (a ≫ z) ≫ w := by
  rw [reassoc_of% h, h', Category.assoc]

variable {L : C ⥤ C} (η : 𝟭 C ⟶ L) (V W : C)

/-- The product of three objects maps to the completed one, with brackets on the left. -/
def toLeft : Prod.sectL C V ⋙ P ⋙ Prod.sectL C W ⋙ P ⋙ L ⟶
    Prod.sectL C V ⋙ (P ⋙ L) ⋙ Prod.sectL C W ⋙ P ⋙ L where
  app T := L.map (mapTwo P (η.app (P.obj (T, V))) (𝟙 W))
  naturality T T' f := by
    change L.map (mapTwo P (mapTwo P f (𝟙 V)) (𝟙 W)) ≫ L.map (mapTwo P (η.app _) (𝟙 W)) =
      L.map (mapTwo P (η.app _) (𝟙 W)) ≫ L.map (mapTwo P (L.map (mapTwo P f (𝟙 V))) (𝟙 W))
    rw [← L.map_comp, ← L.map_comp, mapTwo_comp, mapTwo_comp]
    exact congrArg (fun a => L.map (mapTwo P a _)) (η.naturality (mapTwo P f (𝟙 V)))

variable {P} in
/-- The product of three objects maps to the completed one, with brackets on the right. -/
def toRight (a : Prod.sectL C V ⋙ P ⋙ Prod.sectL C W ⋙ P ⟶ Prod.sectL C (P.obj (V, W)) ⋙ P) :
    Prod.sectL C V ⋙ P ⋙ Prod.sectL C W ⋙ P ⋙ L ⟶
      Prod.sectL C ((P ⋙ L).obj (V, W)) ⋙ P ⋙ L where
  app T := L.map (a.app T ≫ mapTwo P (𝟙 T) (η.app (P.obj (V, W))))
  naturality T T' f := by
    refine (L.map_comp _ _).symm.trans ((congrArg (L.map ·) (comp_eq_of_squares (a.naturality f)
      ?_)).trans (L.map_comp _ _))
    change mapTwo P f (𝟙 _) ≫ mapTwo P (𝟙 T') (η.app _) =
      mapTwo P (𝟙 T) (η.app _) ≫ mapTwo P f (𝟙 _)
    rw [mapTwo_comp, mapTwo_comp, Category.comp_id, Category.comp_id, Category.id_comp,
      Category.id_comp]

end FurtherProofs.CompletedProduct

namespace HigherFusion.WittObject

open FurtherProofs FurtherProofs.MultifusionClassification TensorCat
open LinearGrayCat.Functor (IsWeakEquivalence)
open FurtherNotions.MugerFibre (isMoritaSimplex_of_isWeakEquivalence)

/-- A morphism of linear Gray categories on any sets of objects that is a dense embedding in the
restriction. -/
abbrev IsDense {k : Type w} [Field k] {X Y : IndexedCat.{w, u} k (SuperVec k).1} (f : X ⟶ Y) :
    Prop := IsDenseEmbedding f.toHom.functor

theorem IsDense.comp {k : Type w} [Field k] {X Y Z : IndexedCat.{w, u} k (SuperVec k).1}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsDense f) (hg : IsDense g) : IsDense (f ≫ g) :=
  IsDenseEmbedding.comp hf (hg.reindex f.onIndex)

theorem IsDense.id {k : Type w} [Field k] (X : IndexedCat.{w, u} k (SuperVec k).1) :
    IsDense (𝟙 X) := isDenseEmbedding_id _

variable {k : Type u} [Field k]

/-- The source of a weak equivalence to a linear 3-category of the Witt space is another one if it
has duals. -/
theorem IsWitt.of_isWeakEquivalence {X Y : IndexedCat.{u, u} k (SuperVec k).1} (f : X ⟶ Y)
    (hf : IsWeakEquivalence f.toHom.functor) (hY : IsWitt Y) (hX : Nonempty X.index)
    (hX' : X.toCentralCat.toGrayCat.HasDuals) : IsWitt X :=
  have h := isMoritaSimplex_of_isWeakEquivalence f.toHom hf hX' (hY.isMoritaSimplex.reindex _)
    fun i => hY.isNondegenerateOver (f.onIndex i)
  ⟨hX, h.1, h.2⟩

section

variable {P : IndexedCat.{u, u} k (SuperVec k).1 × IndexedCat.{u, u} k (SuperVec k).1 ⥤
    IndexedCat.{u, u} k (SuperVec k).1}
  {L : IndexedCat.{u, u} k (SuperVec k).1 ⥤ IndexedCat.{u, u} k (SuperVec k).1} {η : 𝟭 _ ⟶ L}
  (hC : ∀ X, IsWitt ((toIndexed.prod toIndexed ⋙ P ⋙ L).obj X))
  (hC' : ∀ {X Y} (f : X ⟶ Y),
    CentralCat.weakEquivalences ((toIndexed.prod toIndexed ⋙ P ⋙ L).map f).toHom)
  (V W : WittObject.{u, u} k)

/-- A completed product is associative up to zigzags if the product is. -/
theorem zigzag_assoc (hη : ∀ X, IsDense (η.app X))
    (hP : ∀ {X X' Y Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}, IsDense f → IsDense g →
      IsDense (CompletedProduct.mapTwo P f g))
    (hL : ∀ {X Y} {f : X ⟶ Y}, IsDense f → IsWeakEquivalence (L.map f).toHom.functor)
    {a : Prod.sectL _ (toIndexed.obj V) ⋙ P ⋙ Prod.sectL _ (toIndexed.obj W) ⋙ P ⟶
      Prod.sectL _ (P.obj (toIndexed.obj V, toIndexed.obj W)) ⋙ P} (ha : ∀ T, IsDense (a.app T))
    (h : ∀ T : WittObject k, Nonempty (L.obj (P.obj (P.obj (toIndexed.obj T, toIndexed.obj V),
      toIndexed.obj W))).index)
    (h' : ∀ T : WittObject k, (L.obj (P.obj (P.obj (toIndexed.obj T, toIndexed.obj V),
      toIndexed.obj W))).toCentralCat.toGrayCat.HasDuals) :
    Zigzag (Prod.sectL _ V ⋙ lift hC hC' ⋙ Prod.sectL _ W ⋙ lift hC hC')
      (Prod.sectL _ ((lift hC hC').obj (V, W)) ⋙ lift hC hC') := by
  have h₁ (T : WittObject k) := hL (hP (hη (P.obj (toIndexed.obj T, toIndexed.obj V)))
    (IsDense.id (toIndexed.obj W)))
  have h₂ (T : WittObject k) := hL ((ha (toIndexed.obj T)).comp (hP (IsDense.id (toIndexed.obj T))
    (hη (P.obj (toIndexed.obj V, toIndexed.obj W)))))
  exact zigzag_of_span (fun T => .of_isWeakEquivalence _ (h₁ T)
      (hC ((lift hC hC').obj (T, V), W)) (h T) (h' T))
    (toIndexed.whiskerLeft (CompletedProduct.toLeft P η (toIndexed.obj V) (toIndexed.obj W)))
    (toIndexed.whiskerLeft (CompletedProduct.toRight η (toIndexed.obj V) (toIndexed.obj W) a))
    (fun T => isEquivalence_endMap (h₁ T)) fun T => isEquivalence_endMap (h₂ T)

end

variable [IsAlgClosed k]

theorem hasDuals_over {X V : IndexedCat.{u, u} k (SuperVec k).1}
    (hX : X.toCentralCat.toGrayCat.HasDuals) (hV : V.toCentralCat.toGrayCat.HasDuals) :
    (IndexedCat.over.obj (X, V)).toCentralCat.toGrayCat.HasDuals :=
  RelativeProduct.hasDuals_relativeProduct (X := X.toCentralCat.reindex Prod.fst)
    (D := restricted (𝟭 (SuperVec k).1) (V.toCentralCat.reindex Prod.snd)) (fun x => hX x)
      fun x => hV x

variable [CharZero k]

/-- **Products over super vector spaces are associative** up to zigzags. -/
theorem zigzag_product_assoc (V W : WittObject.{u, u} k) :
    Zigzag (Prod.sectL _ V ⋙ product ⋙ Prod.sectL _ W ⋙ product)
      (Prod.sectL _ (product.obj (V, W)) ⋙ product) :=
  zigzag_assoc (η := IndexedCat.arrowSummandsInclusion) isWitt_productIndexed
    weakEquivalences_productIndexed V W
    (fun X => isDenseEmbedding_arrowSummandsInclusion X.toCentralCat)
    IndexedCat.isDenseEmbedding_over_map
    (fun hf => hf.arrowFunctor_map.isWeakEquivalence fun _ _ => isIdempotentComplete_arrowFunctor)
    (a := IndexedCat.assoc _ _)
    (fun T => IndexedCat.isDenseEmbedding_assocTo T.toCentralCat V.toCentralCat W.toCentralCat)
    (fun T => ⟨((T.nonempty.some, V.nonempty.some), W.nonempty.some)⟩)
    fun T => hasDuals_arrowFunctor (hasDuals_over (hasDuals_over T.isMoritaSimplex.hasDuals
      V.isMoritaSimplex.hasDuals) W.isMoritaSimplex.hasDuals)

end HigherFusion.WittObject

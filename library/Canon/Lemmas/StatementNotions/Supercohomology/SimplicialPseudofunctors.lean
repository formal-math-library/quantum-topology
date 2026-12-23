import Canon.Lemmas.StatementNotions.Supercohomology.SimplicialSuperspaces

/-!
# Pseudofunctors of simplicial categories

Functors between the levels of two simplicial categories may commute with restriction only up to
isomorphism.

## Main definitions

* `HigherFusion.SimplicialPseudofunctor V W`: such functors.
* `HigherFusion.EquivariantPseudofunctor V W`: those which respect the involutions.
-/

universe u

open CategoryTheory
open FurtherProofs.MultifusionClassification (InvolutiveCat)

namespace HigherFusion

/-- Functors between the levels of two simplicial categories, which commute with restriction up to
coherent isomorphisms. -/
structure SimplicialPseudofunctor (V W : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u}) where
  /-- The functor on a level. -/
  functor (n : SimplexCategoryᵒᵖ) : (V.obj n).carrier ⥤ (W.obj n).carrier
  /-- The functors commute with restriction. -/
  restrict {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) :
    (V.map φ).1 ⋙ functor n ≅ functor m ⋙ (W.map φ).1
  restrict_id {n : SimplexCategoryᵒᵖ} (X : (V.obj n).carrier) :
    (restrict (𝟙 n)).hom.app X ≍ 𝟙 ((functor n).obj X)
  restrict_comp {l m n : SimplexCategoryᵒᵖ} (φ : l ⟶ m) (ψ : m ⟶ n) (X : (V.obj l).carrier) :
    (restrict (φ ≫ ψ)).hom.app X ≍
      (restrict ψ).hom.app ((V.map φ).1.obj X) ≫ (W.map ψ).1.map ((restrict φ).hom.app X)

/-- Pseudofunctors of simplicial categories which respect the involutions. -/
structure EquivariantPseudofunctor (V W : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u}) extends
    SimplicialPseudofunctor V W where
  map_involution {n : SimplexCategoryᵒᵖ} (X : (V.obj n).carrier) :
    (functor n).map ((V.obj n).involution.app X) = (W.obj n).involution.app ((functor n).obj X)

end HigherFusion

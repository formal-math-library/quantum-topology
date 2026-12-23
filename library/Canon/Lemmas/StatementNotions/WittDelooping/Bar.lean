import Canon.HigherFusion.FusionTwo.Classification.Superspace
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Kan.ActionPresheaf
import Mathlib.Algebra.Category.MonCat.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# The bar construction of a simplicial monoid with an action

A simplicial monoid on which a simplicial monoid `G` acts by homomorphisms is a functor from the
simplices with an action to monoids.  A functor from monoids to simplicial sets gives it a
simplicial set with an action of `G`, by the diagonal.

## Main definitions

* `FurtherProofs.ActionSimplex.diagonal`: the diagonal of a functor to simplicial sets.
* `StatementNotions.mulRight`: the right translation of a simplicial monoid by a vertex.
* `StatementNotions.monoidClassifyingSpace`: the classifying space of a monoid.
* `StatementNotions.monoidPaths`: the contractible space over it whose fibre is the monoid.
-/

universe v w u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherFusion

namespace FurtherProofs.ActionSimplex

variable {G : SSet.{u}} [MonObj G] {D : Type w} [Category.{v} D]

/-- The diagonal of a functor `Φ` to simplicial sets on an object with an action of `G`. -/
def diagonal (M : (ActionSimplex G)ᵒᵖ ⥤ D) : (D ⥤ SSet.{u}) ⥤ (ActionSimplex G)ᵒᵖ ⥤ Type u where
  obj Φ :=
    { obj := fun n => (Φ.obj (M.obj n)).obj (op n.unop.of)
      map := fun {m n} p => (Φ.map (M.map p)).app _ ≫ (Φ.obj (M.obj n)).map p.unop.2.op
      map_id := fun n => by
        ext x
        refine ((Φ.obj (M.obj n)).map_id_apply _ _).trans ?_
        rw [M.map_id, Φ.map_id]
        rfl
      map_comp := fun {l m n} p q => by
        ext x
        refine ((Φ.obj (M.obj n)).map_comp_apply p.unop.2.op q.unop.2.op _).trans
          (congrArg ((Φ.obj (M.obj n)).map q.unop.2.op) ?_)
        rw [M.map_comp, Φ.map_comp]
        exact (NatTrans.naturality_apply (Φ.map (M.map q)) p.unop.2.op _).symm }
  map {Φ Ψ} τ :=
    { app := fun n => (τ.app (M.obj n)).app _
      naturality := fun {m n} p => by
        ext x
        refine (NatTrans.naturality_apply (τ.app (M.obj n)) p.unop.2.op _).trans
          (congrArg ((Ψ.obj (M.obj n)).map p.unop.2.op) ?_)
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (τ.naturality (M.map p)) _) x }

end FurtherProofs.ActionSimplex

namespace StatementNotions

/-- The right translation of a simplicial monoid by a vertex. -/
def mulRight (N : SimplexCategoryᵒᵖ ⥤ MonCat.{u}) (a : N.obj (op ⦋0⦌)) :
    (N ⋙ forget MonCat : SSet.{u}) ⟶ N ⋙ forget MonCat where
  app n := ↾fun m : N.obj n => m * N.map (SimplexCategory.const n.unop ⦋0⦌ 0).op a
  naturality n l f := by
    have h := ConcreteCategory.congr_hom
      (N.map_comp (SimplexCategory.const n.unop ⦋0⦌ 0).op f) a
    refine ConcreteCategory.hom_ext _ _ fun (m : N.obj n) => ?_
    exact (congrArg (N.map f m * ·) h).trans (map_mul (N.map f).hom m _).symm

/-- The classifying space of a monoid. -/
def monoidClassifyingSpace : MonCat.{u} ⥤ SSet.{u} := MonCat.toCat ⋙ nerveFunctor

/-- The space of paths in the classifying space of a monoid to its vertex. -/
def monoidPaths : MonCat.{u} ⥤ SSet.{u} where
  obj M := nerve (Over (SingleObj.star M))
  map {M N} f := nerveMap (Over.post (X := SingleObj.star M) (SingleObj.mapHom M N f.hom))

/-- The start of a path. -/
def monoidPaths.start : monoidPaths.{u} ⟶ monoidClassifyingSpace where
  app M := { app := fun n => ↾fun x => (x ⋙ Over.forget (SingleObj.star M) :
    ComposableArrows (SingleObj M) _) }

end StatementNotions

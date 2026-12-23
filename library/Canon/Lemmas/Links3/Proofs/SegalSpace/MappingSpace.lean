import Canon.Lemmas.HigherCat.OneFold
import Canon.Lemmas.Links3.SegalSpace.MappingSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.EdgesBetween

/-!
# The edges between two objects of a simplicial space

The edges of a simplicial space `X` between two objects, `Canon.SimplicialSpace.edgesBetween`, are
the mapping space `Published3.SegalSpace.mappingSpace` of the 1-uple simplicial space of `X`.

## Main results

* `Published3.Links.MappingSpace.mappingSpace_obj_eq`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace Published3.Links.MappingSpace

variable (X : Canon.SimplicialSpace.{u}) (x y : (X _⦋0⦌) _⦋0⦌) (k : (Fin 0 → SimplexCategory)ᵒᵖ)

/-- An object of a simplicial space is its own image in the only level of objects. -/
theorem objectImage_ofSimplicial : SegalSpace.objectImage (ofSimplicial.obj X) x k = x :=
  (congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ => (X.map f.op).app (op ⦋0⦌) x)
    (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans (congrArg (fun f => f.app (op ⦋0⦌) x) (X.map_id _))

/-- The edges between two objects are the chains of one edge through them, inside `X_1`. -/
theorem level_eq_edgesBetween : SegalSpace.chainSpace.level (ofSimplicial.obj X) ![x, y] k =
    Canon.SimplicialSpace.edgesBetween x y := by
  refine (SegalSpace.level_pair (X := ofSimplicial.obj X) x y k).trans ?_
  rw [objectImage_ofSimplicial X x k, objectImage_ofSimplicial X y k]
  rfl

/-- **The mapping space** of a simplicial space, a simplicial set, is the space of edges between the
two objects. -/
theorem mappingSpace_obj_eq : (SegalSpace.mappingSpace (ofSimplicial.obj X) x y).obj k =
    (Canon.SimplicialSpace.edgesBetween x y : SSet.{u}) :=
  congrArg (fun A : (X _⦋1⦌).Subcomplex => (A : SSet.{u})) (level_eq_edgesBetween X x y k)

end Published3.Links.MappingSpace

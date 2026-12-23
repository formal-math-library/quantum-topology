/-
Trifunctors out of the simplices of a diagram of Segal spaces, on classes of 2-morphisms.
-/
import Canon.Lemmas.StatementNotions.HomotopyBicategory.ComponentFunctor
import Canon.Lemmas.StatementNotions.Trifunctor.Classes
import Canon.StatementNotions.HomotopyBicategoryMap.Diagram

/-!
# Trifunctors on path components of arrows

A diagram of n-fold Segal spaces over labelled simplices has a diagram of homotopy 2-categories. A
trifunctor out of it is defined on the path components of arrows of the first direction.

## Main definitions

* `StatementNotions.firstHoCats T h`: the homotopy categories of the first direction of a diagram `T`.
* `StatementNotions.Trifunctor.edge`, `StatementNotions.Trifunctor.glue`,
  `StatementNotions.Trifunctor.unit`: the values of a trifunctor on the edges, with the comparisons of
  composites and identities.
* `StatementNotions.Trifunctor.reading`: their laws.
-/

universe w' v' u' u₀ u v w

noncomputable section

open CategoryTheory Bicategory Opposite HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie
open FieldTheoryResults CobordismLurie.IsSegalDiagram

namespace StatementNotions

section Diagram

variable {J : Type w} [Category.{v} J] {n : ℕ} (T : J ⥤ NUpleSimplicialSpace.{u} (n + 2))

/-- The homotopy categories of the first direction of the values of a diagram. -/
def firstHoCats (h : ∀ j, IsSegalSpace (T.obj j).zeroSlice) : J ⥤ Cat.{u, u} where
  obj j := Cat.of (FirstHoCat (T.obj j) (h j))
  map f := (FirstHoCat.map (T.map f)).toCatHom
  map_id j := by
    rw [T.map_id, FirstHoCat.map_id]
    rfl
  map_comp f g := by
    rw [T.map_comp, FirstHoCat.map_comp (h' := h _)]
    rfl

variable (hT : ∀ j, IsNFoldSegal (T.obj j)) (h : ∀ j, IsSegalSpace (T.obj j).zeroSlice)

/-- The path components of arrows of a value, as classes of 1-morphisms. -/
def firstClasses (j : J) :
    (firstHoCats T h).obj j ⥤ HomotopyOneCategory ((homotopyBicategories T hT).obj j) :=
  componentFunctor (hT j) (h j)

/-- It is natural. -/
theorem firstClasses_map {j j' : J} (f : j ⟶ j') :
    ((firstHoCats T h).map f).toFunctor ⋙ firstClasses T hT h j' =
      firstClasses T hT h j ⋙ HomotopyOneCategory.map ((homotopyBicategories T hT).map f) :=
  (componentFunctor_comp_map (T.map f)).symm

end Diagram

/-- The laws of the values of a trifunctor on the path components of arrows. -/
def Trifunctor.reading {O : Type w} {n : ℕ}
    {T : (LabelledSimplex O)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 2)}
    {hT : ∀ j, IsNFoldSegal (T.obj j)} (h : ∀ j, IsSegalSpace (T.obj j).zeroSlice)
    {𝒯 : AlgebraicTricategory.{w', v', u', u₀}} (E : Trifunctor (homotopyBicategories T hT) 𝒯) :
    SimplexReading (firstHoCats T h) (TricategoryClasses 𝒯) :=
  E.classes.pull (fun s => firstClasses T hT h (op s)) fun e => firstClasses_map T hT h e.op

end StatementNotions

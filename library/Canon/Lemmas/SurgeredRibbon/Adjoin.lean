/-
Closed ribbons adjoined to a ribbon diagram over the square.
-/
import Canon.Lemmas.RibbonGraph.Juxtaposition
import Canon.RibbonGraph.Monoidal

/-!
# Adjoining closed ribbons to a ribbon diagram

A ribbon diagram over the square and a ribbon diagram without ends that have no point in common
form one diagram, between the boundaries of the first: its figure is the union of the two
figures.

## Main results

* `RibbonGraphB.Diagram.exists_figure_eq_sup`: the diagram formed by a diagram and a diagram
  without ends that does not meet it.
-/

open CategoryTheory MonoidalCategory Set

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- A diagram and a diagram without ends that have no point in common form one diagram with the
boundaries of the first, whose figure is the union of the two figures. -/
theorem exists_figure_eq_sup (F : Diagram A B) (G : Diagram (Boundary.empty : Boundary C)
    Boundary.empty) (h : Disjoint F.support G.support) :
    ∃ E : Diagram A B, E.figure = F.figure ⊔ G.figure :=
  ⟨F.union G h (union_empty _).symm (union_empty _).symm, F.figure_union G h _ _⟩

end Diagram

end RibbonGraphB

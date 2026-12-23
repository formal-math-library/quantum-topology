/-
The cap and the cup of an object of the category of coloured ribbon diagrams over the square
(Cooke, Excision of skein categories and factorisation homology, Remark 1.7).
-/
import Canon.Lemmas.RibbonGraph.ArcsPush
import Canon.Lemmas.RibbonGraph.PathHom

/-!
# The cap and the cup of an object

The cap of an object of the category of coloured ribbon diagrams over the square consists of
the arcs with both ends on the top face that join each point of the object to the same point of
its dual, and the cup of the arcs with both ends on the bottom face. The arcs are pushed apart
by an admissible number (`RibbonGraphB.Boundary.IsPush`); the morphisms do not depend on it.

## Main definitions

* `RibbonGraphB.RibbonCat.capHom`, `RibbonGraphB.RibbonCat.cupHom`: the cap and the cup of an
  object, the morphisms of every diagram of its arcs pushed by an admissible number
  (`RibbonGraphB.RibbonCat.capHom_eq`, `RibbonGraphB.RibbonCat.cupHom_eq`).
-/

open CategoryTheory MonoidalCategory Set

universe w v u

noncomputable section

namespace RibbonGraphB

namespace RibbonCat

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- The cap of an object `P`, from the unit object to `P ⊗ Pᘁ`: the class of the diagrams of
the arcs over `P` with both ends on the top face, pushed by an admissible number. -/
def capHom (P : Boundary C) : RibbonCat.Hom k Boundary.empty (P.tensor P.dual) :=
  (exists_diagram_arcs true P P.exists_isPush.choose_spec Boundary.empty (P.tensor P.dual) rfl
    rfl).choose.toHom k

/-- The cap of an object is the morphism of every diagram whose figure is the figure of the
arcs over the object on the top face, pushed by an admissible number. -/
theorem capHom_eq (P : Boundary C) {c : ℝ} (hc : P.IsPush c)
    {E : Diagram Boundary.empty (P.tensor P.dual)} (hE : E.figure = P.arcsFigure true c) :
    capHom k P = E.toHom k :=
  Diagram.toHom_eq_of_isomorphic k (Relation.EqvGen.rel _ _
    (isotopic_arcs_of_isPush true P P.exists_isPush.choose_spec hc
      (exists_diagram_arcs true P P.exists_isPush.choose_spec Boundary.empty (P.tensor P.dual) rfl
        rfl).choose_spec hE))

/-- The cup of an object `P`, from `Pᘁ ⊗ P` to the unit object: the class of the diagrams of
the arcs over `P` with both ends on the bottom face, pushed by an admissible number. -/
def cupHom (P : Boundary C) : RibbonCat.Hom k (P.dual.tensor P) Boundary.empty :=
  (exists_diagram_arcs false P P.exists_isPush.choose_spec (P.dual.tensor P) Boundary.empty rfl
    rfl).choose.toHom k

/-- The cup of an object is the morphism of every diagram whose figure is the figure of the
arcs over the object on the bottom face, pushed by an admissible number. -/
theorem cupHom_eq (P : Boundary C) {c : ℝ} (hc : P.IsPush c)
    {E : Diagram (P.dual.tensor P) Boundary.empty} (hE : E.figure = P.arcsFigure false c) :
    cupHom k P = E.toHom k :=
  Diagram.toHom_eq_of_isomorphic k (Relation.EqvGen.rel _ _
    (isotopic_arcs_of_isPush false P P.exists_isPush.choose_spec hc
      (exists_diagram_arcs false P P.exists_isPush.choose_spec (P.dual.tensor P) Boundary.empty
        rfl rfl).choose_spec hE))

end RibbonCat

end RibbonGraphB

end

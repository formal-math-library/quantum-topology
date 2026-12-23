import Canon.Lemmas.RibbonGraph.Surface.BorderedSquare
import Canon.Lemmas.RibbonGraph.Surface.Category

/-!
# Isomorphic ribbon diagrams over the square

Ribbon diagrams over the square have a relation of their own, `RibbonGraphB.Diagram.Isomorphic`. The
open square is also one of the surfaces that are given as a set in the plane, whose diagrams are
moved by the motions of space of `RibbonGraphB.DiagramIn.JoinedByMotions`. Together with the
smooth deformations through ribbon diagrams these motions give the relation over the square.

## Main results

* `SharedLemmasB.isomorphic_iff_toIn`: the agreement.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB

universe v u

namespace SharedLemmasB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- **One relation over the square.** Two ribbon diagrams over the square are isomorphic exactly
when they are isomorphic as diagrams of the open square, read as a set in the plane. -/
theorem isomorphic_iff_toIn (D D' : Diagram A B) :
    D.Isomorphic D' ↔
      Relation.EqvGen (fun F G =>
        (F.toIn (S := (openSquareOpens : Set (ℝ × ℝ))) Subset.rfl).JoinedByMotions
          (G.toIn Subset.rfl) ∨
        FurtherNotions.RibbonGraphB.SurfaceDiagram.IsDeformationStep F G)
        D.toSurface D'.toSurface := by
  refine (Diagram.isomorphic_toSurface_iff D D').symm.trans ⟨fun h => ?_, fun h => ?_⟩
  · have lift (F G : SurfaceDiagram openSquareOpens A.toSurface B.toSurface)
        (hFG : Relation.EqvGen (fun F G => F.Isomorphic G ∨
          FurtherNotions.RibbonGraphB.SurfaceDiagram.IsDeformationStep F G) F G) :
        Relation.EqvGen (fun F G =>
          (F.toIn (S := (openSquareOpens : Set (ℝ × ℝ))) Subset.rfl).JoinedByMotions
            (G.toIn Subset.rfl) ∨
          FurtherNotions.RibbonGraphB.SurfaceDiagram.IsDeformationStep F G) F G := by
      induction hFG with
      | rel F G r =>
        rcases r with r | r
        · induction r with
          | rel F G r =>
            rcases r with ⟨H, hH⟩ | r
            · exact Relation.EqvGen.rel _ _
                (Or.inl (Relation.EqvGen.rel _ _ ⟨H, hH.toIn Subset.rfl⟩))
            · exact Relation.EqvGen.rel _ _ (Or.inr r)
          | refl F => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
        · exact Relation.EqvGen.rel _ _ (Or.inr r)
      | refl F => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
    exact lift _ _ h
  · refine Relation.EqvGen.mono ?_ _ _ h
    intro F G r
    rcases r with r | r
    · exact Or.inl (SurfaceDiagram.isomorphic_of_toIn_openSquare r)
    · exact Or.inr r

end SharedLemmasB

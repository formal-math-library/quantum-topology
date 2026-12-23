import Canon.Lemmas.FurtherNotions.Proofs.RibbonPresentation
import Canon.Lemmas.RibbonGraph.Eval.Drawing.OppositeArcs
import Canon.Lemmas.RibbonGraph.Pushdown.Drawn

/-!
# Opposite arcs are nested cups and caps

The arc of the duality of a point with the direction `-` can be deformed into the drawing of the
nested cup or cap of the letter, which is composed of a cup or cap, a crossing and a twist.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.isDeformableTo_nestedCup`,
  `ComparisonTheorems.RibbonTangleFunctor.isDeformableTo_nestedCap`: arcs are nested cups and caps.
-/

open Set CategoryTheory MonoidalCategory RibbonGraphB RibbonDiagramB

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor

universe v u

attribute [local instance] RibbonDiagramB.Row.rightRigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : FreeMonoidalCategory (C × Bool)}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The figure of the arc of the duality of a point in the middle. -/
theorem arcsFigure_middle (top : Bool) (a : C × Bool) :
    Boundary.arcsFigure top 0 (point a) =
      arcFigure top 0 (1 / 2, 1 / 2) (1, 0) (-outward a.2) a.1 := by
  simp [Boundary.arcsFigure, point]

/-- The lifted arc of the duality of a point. -/
theorem figure_liftOpen_arc {D : Diagram (boundary X) (boundary Y)} {top : Bool} {a : C × Bool}
    (hD : D.figure = Boundary.arcsFigure top 0 (point a)) :
    (Export.liftOpen (A' := boundary (liftRow X)) (B' := boundary (liftRow Y))
      (boundary_liftRow_pts X) (boundary_liftRow_pts Y) D).figure =
        Boundary.arcsFigure top 0 (point (liftColour a.1, a.2)) := by
  have h := Export.isLiftFigure_liftOpen (A' := boundary (liftRow X)) (B' := boundary (liftRow Y))
    (hA := boundary_liftRow_pts X) (hB := boundary_liftRow_pts Y) D
  rw [hD, arcsFigure_middle] at h
  rw [arcsFigure_middle]
  refine Prod.ext (h.1.trans (Set.ext fun z => ⟨?_, ?_⟩)) (eq_empty_of_forall_notMem fun w hw => ?_)
  · rintro ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩
    exact ⟨s, hs, a, ha, b, hb, e, rfl⟩
  · rintro ⟨s, hs, a, ha, b, hb, e, rfl⟩
    exact ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩
  · obtain ⟨_, h1, -⟩ := h.2.1 w hw
    exact h1

/-- A diagram whose lift has the value of a lifted expression can be deformed into the drawing of
the expression. -/
theorem isDeformableTo_of_value {T : RibbonDiagramB C X Y}
    {D D' : Diagram (boundary X) (boundary Y)} (hD' : D'.figure = T.figure)
    (h : (Export.liftOpen (A' := boundary (liftRow X)) (B' := boundary (liftRow Y))
      (boundary_liftRow_pts X) (boundary_liftRow_pts Y) D).presentedVal
        (isRibbon_graphTwist (C := C)) (isCentred_boundary _) (isCentred_boundary _) =
      (rowEval _).hom ≫ eval graphTwist (liftExpr T) ≫ (rowEval _).inv) : D.IsDeformableTo D' := by
  obtain ⟨S, E, hE, hdef⟩ := D.exists_isDeformableTo_drawn
  refine hdef.trans (FurtherNotions.RibbonPresentation.isDeformableTo_of_isotopicB ?_ hE hD')
  have hv := (Export.isDeformableTo_liftOpen (hA := boundary_liftRow_pts X)
    (hB := boundary_liftRow_pts Y) hdef).presentedVal_eq (isRibbon_graphTwist (C := C))
      (isCentred_boundary _) (isCentred_boundary _)
  have e := hasValue_presentedVal (isRibbon_graphTwist (C := C)) (liftExpr S) _
    (FurtherNotions.RibbonPresentation.figure_liftOpen hE)
  have hev : eval (graphTwist (C := C)) (liftExpr S) = eval graphTwist (liftExpr T) :=
    (cancel_mono (rowEval _).inv).1
      ((cancel_epi (rowEval _).hom).1 (e.symm.trans (hv.symm.trans h)))
  have hc : Arrow.mk (classHom S) = Arrow.mk (classHom T) := by
    rw [← arrow_eval_liftExpr, ← arrow_eval_liftExpr, hev]
  exact Row.isotopic (FreeAb.single_injective (Arrow.mk_injective _ _ hc))

/-- **Arcs on the top face are nested cups.** -/
theorem isDeformableTo_nestedCup (a : C × Bool) {D D' : Diagram (boundary FreeMonoidalCategory.unit)
      (boundary ((FreeMonoidalCategory.of a).tensor (dualRow (FreeMonoidalCategory.of a))))}
    (hD : D.figure = Boundary.arcsFigure true 0 (point a))
    (hD' : D'.figure = (nestedCup (FreeMonoidalCategory.of a)).figure) : D.IsDeformableTo D' := by
  obtain ⟨a, _ | _⟩ := a
  · have h := presentedVal_oppositeCup (isRibbon_graphTwist (C := C)) (liftColour a) _
      (figure_liftOpen_arc hD)
    refine isDeformableTo_of_value (T := nestedCup (FreeMonoidalCategory.of (a, false))) hD' ?_
    exact h
  · exact Diagram.isDeformableTo_of_figure_eq (hD.trans hD'.symm)

/-- **Arcs on the bottom face are nested caps.** -/
theorem isDeformableTo_nestedCap (a : C × Bool) {D D' : Diagram
      (boundary ((dualRow (FreeMonoidalCategory.of a)).tensor (FreeMonoidalCategory.of a)))
      (boundary FreeMonoidalCategory.unit)}
    (hD : D.figure = Boundary.arcsFigure false 0 (point a))
    (hD' : D'.figure = (nestedCap (FreeMonoidalCategory.of a)).figure) : D.IsDeformableTo D' := by
  obtain ⟨a, _ | _⟩ := a
  · have h := presentedVal_oppositeCap (isRibbon_graphTwist (C := C)) (liftColour a) _
      (figure_liftOpen_arc hD)
    refine isDeformableTo_of_value (T := nestedCap (FreeMonoidalCategory.of (a, false))) hD' ?_
    exact h
  · exact Diagram.isDeformableTo_of_figure_eq (hD.trans hD'.symm)

end ComparisonTheorems.RibbonTangleFunctor

end

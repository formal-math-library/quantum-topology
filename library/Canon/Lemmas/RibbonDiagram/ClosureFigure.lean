/-
The figure of the closure of an expression in elementary graphs: a single closed ribbon.
-/
import Canon.Lemmas.RibbonDiagram.FigureDiagram
import Canon.Lemmas.RibbonGraph.Horizontal

/-!
# The figure of the closure of an expression

For an expression `T` with one incoming and one outgoing end whose figure has no coupon and no
point with a horizontal tangent (parallel strands, twists), the figure of the closure of `T` has
no coupon and exactly two candidates for points with a horizontal tangent: the lowest point of
the cup and the highest point of the cap.  So a ribbon diagram of the cube with this figure has
one ribbon, which is closed.  Recolouring the expression recolours the figure.

## Main results

* `RibbonGraphB.Figure.paint V T`: the figure `T` with all its points coloured `V`.
* `RibbonDiagramB.figure_closure_snd`, `RibbonDiagramB.horizontal_figure_closure`,
  `RibbonDiagramB.paint_figure_closure`: the coupons, the points with a horizontal tangent and
  the recolouring of the figure of a closure.
* `RibbonDiagramB.subsingleton_ribbons_of_figure_eq_closure`: a ribbon diagram of the cube with
  the figure of such a closure has at most one ribbon.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]

/-- The figure `T` with all the points of its ribbons coloured `V`: the same points, with the
same tangent and framing directions, and the same coupons. -/
def Figure.paint (V : C) (T : Figure C) : Figure C :=
  ({z | ∃ X : C, (z.1, z.2.1, z.2.2.1, X) ∈ T.1 ∧ z.2.2.2 = V}, T.2)

theorem Figure.paint_sup (V : C) (T U : Figure C) :
    Figure.paint V (T ⊔ U) = Figure.paint V T ⊔ Figure.paint V U := by
  refine Prod.ext ?_ rfl
  ext z
  simp only [Figure.paint, Prod.fst_sup, sup_eq_union, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨X, hX | hX, h⟩
    · exact Or.inl ⟨X, hX, h⟩
    · exact Or.inr ⟨X, hX, h⟩
  · rintro (⟨X, hX, h⟩ | ⟨X, hX, h⟩)
    · exact ⟨X, Or.inl hX, h⟩
    · exact ⟨X, Or.inr hX, h⟩

theorem Figure.paint_map (V : C) (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (T : Figure C) :
    Figure.paint V (T.map h) = (Figure.paint V T).map h := by
  refine Prod.ext ?_ rfl
  ext z
  constructor
  · rintro ⟨X, ⟨w, hw, e⟩, hV⟩
    refine ⟨(w.1, w.2.1, w.2.2.1, V), ⟨w.2.2.2, hw, rfl⟩, ?_⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3, -⟩ := e
    exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 hV.symm))
  · rintro ⟨w, ⟨X, hw, hV⟩, rfl⟩
    exact ⟨X, ⟨(w.1, w.2.1, w.2.2.1, X), hw, rfl⟩, hV⟩

end RibbonGraphB

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The arcs over the single point of `RibbonDiagramB.point`. -/
theorem arcsFigure_point (top : Bool) (a : C × Bool) :
    (point a).arcsFigure top 0 = arcFigure top 0 (1 / 2, 1 / 2) (1, 0) (-outward a.2) a.1 := by
  simp [Boundary.arcsFigure, point]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Vertical ribbons over a point, recoloured. -/
theorem paint_cylinder_point (V X : C) (d : Bool) :
    Figure.paint V (point (X, d)).cylinder = (point (V, d)).cylinder := by
  refine Prod.ext ?_ rfl
  ext z
  constructor
  · rintro ⟨Y, ⟨a, ha, t, ht, x, hx, y, hy, w, e⟩, hV⟩
    rw [show a = ((1 / 2, 1 / 2), ((1 : ℝ), (0 : ℝ)), X, d) from ha] at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3, -⟩ := e
    exact ⟨((1 / 2, 1 / 2), ((1 : ℝ), (0 : ℝ)), V, d), rfl, t, ht, x, hx, y, hy, w,
      Prod.ext e1 (Prod.ext e2 (Prod.ext e3 hV))⟩
  · rintro ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
    rw [show a = ((1 / 2, 1 / 2), ((1 : ℝ), (0 : ℝ)), V, d) from ha]
    exact ⟨X, ⟨((1 / 2, 1 / 2), ((1 : ℝ), (0 : ℝ)), X, d), rfl, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- An arc, recoloured. -/
theorem paint_arcFigure (V X : C) (top : Bool) (c : ℝ) (p v : ℝ × ℝ) (σ : ℝ) :
    Figure.paint V (arcFigure top c p v σ X) = arcFigure top c p v σ V := by
  refine Prod.ext ?_ rfl
  ext z
  constructor
  · rintro ⟨Y, ⟨s, hs, a, ha, b, hb, e, h⟩, hV⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨e1, e2, e3, -⟩ := h
    exact ⟨s, hs, a, ha, b, hb, e, Prod.ext e1 (Prod.ext e2 (Prod.ext e3 hV))⟩
  · rintro ⟨s, hs, a, ha, b, hb, e, rfl⟩
    exact ⟨X, ⟨s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩

section Closure

variable {V : C}
  (T : RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true)))

/-- The figure of a closure: the arc of the cup in the lower half of the cube; above it the
figure of `T` followed by a full turn, next to a vertical ribbon; then the crossing and the arc
of the cap. -/
theorem figure_closure :
    T.closure.figure =
      (arcFigure true 0 (1 / 2, 1 / 2) (1, 0) (-outward true) V).map (squeeze false) ⊔
        (((T.figure.map (squeeze false) ⊔
              ((point (V, true)).tubeFigure Block.fullTurn).map (squeeze true)).map
                (Block.tube fun _ => Block.lHalf) ⊔
            (point (V, false)).cylinder.map (Block.tube fun _ => Block.rHalf)).map
              (squeeze false) ⊔
          (((point (V, true)).braidFigure (point (V, false))).map (squeeze false) ⊔
            (arcFigure false 0 (1 / 2, 1 / 2) (1, 0) (-outward true) V).map (squeeze true)).map
              (squeeze true)).map (squeeze true) := by
  simp only [closure, nestedCup, nestedCap, dualRow, figure, boundary, arcsFigure_point]

/-- The closure of an expression without coupons has no coupons. -/
theorem figure_closure_snd (hT : T.figure.2 = ∅) : T.closure.figure.2 = ∅ := by
  rw [figure_closure]
  simp [Figure.map, hT, Boundary.tubeFigure_snd, Boundary.cylinder, Boundary.braidFigure,
    arcFigure]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem contDiff_cross (h m m' : Block) : ContDiff ℝ ∞ (Block.cross h m m') :=
  Block.contDiff_slide3 _ _ _ _

/-- If the figure of `T` has no point with a horizontal tangent, the only points of the figure
of its closure with a horizontal tangent are the lowest point of the cup and the highest point
of the cap. -/
theorem horizontal_figure_closure (hT : Figure.horizontal T.figure = ∅) :
    Figure.horizontal T.closure.figure ⊆
      {squeeze false (arc true 0 (1 / 2, 1 / 2) (1 / 2)),
        squeeze true (squeeze true (squeeze true (arc false 0 (1 / 2, 1 / 2) (1 / 2))))} := by
  rw [figure_closure]
  simp only [Figure.horizontal_sup, Figure.horizontal_map_squeeze,
    Figure.horizontal_map_tube_const, hT, Boundary.horizontal_cylinder,
    Boundary.horizontal_tubeFigure _ Block.contDiff_fullTurn, Boundary.braidFigure,
    Boundary.horizontal_tubeFigure _ (contDiff_cross _ _ _), image_empty, union_empty,
    empty_union]
  have ho : -outward true ≠ 0 := by simp [outward]
  rintro p (⟨q, hq, rfl⟩ | ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩)
  · rw [horizontal_arcFigure _ _ _ _ ho _ hq]
    exact Or.inl rfl
  · rw [horizontal_arcFigure _ _ _ _ ho _ hq]
    exact Or.inr rfl

/-- A ribbon diagram of the cube with the figure of the closure of an expression that has no
coupon and no point with a horizontal tangent has at most one ribbon. -/
theorem subsingleton_ribbons_of_figure_eq_closure (hT2 : T.figure.2 = ∅)
    (hT : Figure.horizontal T.figure = ∅)
    (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty) (hΛ : Λ.figure = T.closure.figure) :
    Subsingleton (Fin Λ.graph.ribbons) :=
  Λ.subsingleton_ribbons_of_horizontal (by rw [hΛ]; exact figure_closure_snd T hT2) _ _
    (by rw [hΛ]; exact horizontal_figure_closure T hT)

/-- The figure of a closure has a point: the lowest point of the cup. -/
theorem figure_closure_fst_nonempty : T.closure.figure.1.Nonempty := by
  rw [figure_closure]
  refine ⟨_, Or.inl ⟨(arc true 0 (1 / 2, 1 / 2) (1 / 2),
    ((1 : ℝ) * -outward true) • deriv (arc true 0 (1 / 2, 1 / 2)) (1 / 2),
    (1 : ℝ) • arcFraming (1, 0) (1 / 2) + (0 : ℝ) • deriv (arc true 0 (1 / 2, 1 / 2)) (1 / 2), V),
    ⟨1 / 2, by norm_num, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩⟩

/-- A ribbon diagram of the cube with the figure of a closure has a ribbon. -/
theorem nonempty_ribbons_of_figure_eq_closure {A B : Boundary C} (Λ : Diagram A B)
    (hΛ : Λ.figure = T.closure.figure) : Nonempty (Fin Λ.graph.ribbons) := by
  obtain ⟨z, hz⟩ := figure_closure_fst_nonempty T
  rw [← hΛ] at hz
  obtain ⟨ρ, -⟩ := hz
  exact ⟨ρ⟩

/-- Recolouring an expression recolours its closure. -/
theorem paint_figure_closure {X : C}
    (T' : RibbonDiagramB C (FreeMonoidalCategory.of (X, true)) (FreeMonoidalCategory.of (X, true)))
    (h : T.figure = Figure.paint V T'.figure) :
    T.closure.figure = Figure.paint V T'.closure.figure := by
  rw [figure_closure, figure_closure, h]
  simp only [Figure.paint_sup, Figure.paint_map, Boundary.tubeFigure, Boundary.braidFigure,
    paint_cylinder_point, paint_arcFigure]

end Closure

/-! ### Parallel strands and twists of one colour -/

theorem figure_id_snd (X : FreeMonoidalCategory (C × Bool)) :
    (RibbonDiagramB.id X : RibbonDiagramB C X X).figure.2 = ∅ :=
  rfl

theorem horizontal_figure_id (X : FreeMonoidalCategory (C × Bool)) :
    Figure.horizontal (RibbonDiagramB.id X : RibbonDiagramB C X X).figure = ∅ :=
  Boundary.horizontal_cylinder _

theorem paint_figure_id (V X : C) (d : Bool) :
    (RibbonDiagramB.id (FreeMonoidalCategory.of (V, d)) : RibbonDiagramB C _ _).figure =
      Figure.paint V (RibbonDiagramB.id (FreeMonoidalCategory.of (X, d)) :
        RibbonDiagramB C _ _).figure :=
  (paint_cylinder_point V X d).symm

theorem figure_twist_snd (X : FreeMonoidalCategory (C × Bool)) :
    (RibbonDiagramB.twist X : RibbonDiagramB C X X).figure.2 = ∅ :=
  Boundary.tubeFigure_snd _ _

theorem horizontal_figure_twist (X : FreeMonoidalCategory (C × Bool)) :
    Figure.horizontal (RibbonDiagramB.twist X : RibbonDiagramB C X X).figure = ∅ :=
  Boundary.horizontal_tubeFigure _ Block.contDiff_fullTurn

theorem paint_figure_twist (V X : C) (d : Bool) :
    (RibbonDiagramB.twist (FreeMonoidalCategory.of (V, d)) : RibbonDiagramB C _ _).figure =
      Figure.paint V (RibbonDiagramB.twist (FreeMonoidalCategory.of (X, d)) :
        RibbonDiagramB C _ _).figure := by
  simp only [figure, boundary, Boundary.tubeFigure, Figure.paint_map, paint_cylinder_point]

theorem figure_twistInv_snd (X : FreeMonoidalCategory (C × Bool)) :
    (RibbonDiagramB.twistInv X : RibbonDiagramB C X X).figure.2 = ∅ :=
  Boundary.tubeFigure_snd _ _

theorem horizontal_figure_twistInv (X : FreeMonoidalCategory (C × Bool)) :
    Figure.horizontal (RibbonDiagramB.twistInv X : RibbonDiagramB C X X).figure = ∅ :=
  Boundary.horizontal_tubeFigure _
    (Block.contDiff_fullTurn.comp (contDiff_const.sub contDiff_id))

theorem paint_figure_twistInv (V X : C) (d : Bool) :
    (RibbonDiagramB.twistInv (FreeMonoidalCategory.of (V, d)) : RibbonDiagramB C _ _).figure =
      Figure.paint V (RibbonDiagramB.twistInv (FreeMonoidalCategory.of (X, d)) :
        RibbonDiagramB C _ _).figure := by
  simp only [figure, boundary, Boundary.tubeFigure, Figure.paint_map, paint_cylinder_point]

end RibbonDiagramB

end

import Canon.Lemmas.RibbonDiagram.FigureDiagram
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lemmas.RibbonGraph.MovingHomotopy

/-!
# Deformations of diagrams of moving points

Finitely many framed points that move in the square without collisions sweep out a ribbon diagram.
If the points may be moved straight from one motion to another without collisions, and their framing
vectors without vanishing, then the two diagrams can be deformed into each other.

## Main definitions

* `ComparisonTheorems.RibbonTangleFunctor.letterPoints`: the motion of the points of finitely many letters
  that are carried along a path of blocks.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.isDeformableTo_of_segment`: the statement.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor

universe v u

variable {C : Type u} {n : ℕ}

/-- The motion at the time `u` of the straight deformation of one motion of framed points into
another one. -/
def segmentPoints (W W' : MovingPoints (Fin n) C) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1)
    (hinj : ∀ i j t, (1 - u) • W.pos i t + u • W'.pos i t = (1 - u) • W.pos j t + u • W'.pos j t →
      i = j)
    (hframe : ∀ i t, (1 - u) • W.frame i t + u • W'.frame i t ≠ 0) : MovingPoints (Fin n) C where
  pos i t := (1 - u) • W.pos i t + u • W'.pos i t
  frame i t := (1 - u) • W.frame i t + u • W'.frame i t
  colour := W.colour
  dir := W.dir
  pos_contDiff i := ((W.pos_contDiff i).const_smul _).add ((W'.pos_contDiff i).const_smul _)
  frame_contDiff i := ((W.frame_contDiff i).const_smul _).add ((W'.frame_contDiff i).const_smul _)
  pos_mem i t := MovingPoints.combo_mem_openSquare (W.pos_mem i t) (W'.pos_mem i t) hu.1 hu.2
  frame_ne_zero := hframe
  pos_injective := hinj
  const_near := by
    obtain ⟨δ, hδ, h⟩ := W.const_near
    obtain ⟨δ', hδ', h'⟩ := W'.const_near
    refine ⟨min δ δ', lt_min hδ hδ', fun i t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · have e := (h i t).1 (ht.trans (min_le_left _ _))
      have e' := (h' i t).1 (ht.trans (min_le_right _ _))
      rw [e.1, e.2, e'.1, e'.2]
      exact ⟨rfl, rfl⟩
    · have e := (h i t).2 (le_trans (by linarith [min_le_left δ δ']) ht)
      have e' := (h' i t).2 (le_trans (by linarith [min_le_right δ δ']) ht)
      rw [e.1, e.2, e'.1, e'.2]
      exact ⟨rfl, rfl⟩

/-- The letters of a family and the points of their places. -/
def letterIndex (x : Fin n → C × Bool) : Fin n ≃ Σ j, (point (x j)).pts where
  toFun j := ⟨j, ⟨((1 / 2, 1 / 2), (1, 0), (x j).1, (x j).2), rfl⟩⟩
  invFun s := s.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨j, ⟨p, hp⟩⟩
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Eq.symm hp)))

/-- The motion of the points of finitely many letters, one at the centre of each block of a path of
block configurations. -/
def letterPoints (x : Fin n → C × Bool) {P : ℝ → Fin n → Block} (hP : Block.IsPath P) :
    MovingPoints (Fin n) C :=
  (tubePoints (fun j => point (x j)) hP).reindex (letterIndex x)

variable [Category.{v} C]

/-- The points of letters that are carried along a path of blocks draw the tubes of the letters. -/
theorem figure_letterPoints (x : Fin n → C × Bool) {P : ℝ → Fin n → Block} (hP : Block.IsPath P) :
    (letterPoints x hP).figure = ⨆ j, (point (x j)).tubeFigure fun t => P t j :=
  (MovingPoints.figure_reindex _ _).trans (tubePoints_figure _ _)

variable [MonoidalCategory C] [RightRigidCategory C]

/-- A diagram between two objects with the shape of the diagram of moving points has the figure of
the moving points. -/
theorem figure_of_shape_eq {W : MovingPoints (Fin n) C} {X Y : Boundary C}
    (hX : X.pts = (W.boundary 0).pts) (hY : Y.pts = (W.boundary 1).pts) {E : Diagram X Y}
    (hE : E.shape = Shape.mk (strands n W.dir)
      { ribbon := W.colour, coupon := fun c => c.elim0 } W.curve W.normal fun c => c.elim0) :
    E.figure = W.figure := by
  obtain rfl : X = W.boundary 0 := Boundary.eq_of_pts_eq hX
  obtain rfl : Y = W.boundary 1 := Boundary.eq_of_pts_eq hY
  rw [show E = W.diagram from Diagram.shape_injective hE, W.figure_diagram]

/-- **Straight deformations of moving points.** Two motions `W` and `W'` of framed points have the
same colours and directions and the same positions and framing vectors at the times `0` and `1`. If
the points do not collide and the framing vectors do not vanish while `W` is moved straight into
`W'`, then a diagram with the figure of `W` can be deformed into a diagram with the figure of `W'`.
-/
theorem isDeformableTo_of_segment (W W' : MovingPoints (Fin n) C) (hcol : W'.colour = W.colour)
    (hdir : W'.dir = W.dir) (h0 : ∀ i, W'.pos i 0 = W.pos i 0 ∧ W'.frame i 0 = W.frame i 0)
    (h1 : ∀ i, W'.pos i 1 = W.pos i 1 ∧ W'.frame i 1 = W.frame i 1)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j t,
      (1 - u) • W.pos i t + u • W'.pos i t = (1 - u) • W.pos j t + u • W'.pos j t → i = j)
    (hframe : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, (1 - u) • W.frame i t + u • W'.frame i t ≠ 0)
    {X Y : Boundary C} (hX : X.pts = (W.boundary 0).pts) (hY : Y.pts = (W.boundary 1).pts)
    {D D' : Diagram X Y} (hD : D.figure = W.figure) (hD' : D'.figure = W'.figure) :
    D.IsDeformableTo D' := by
  have hends : ∀ u (hu : u ∈ Icc (0 : ℝ) 1),
      X.pts = ((segmentPoints W W' u hu (hinj u hu) (hframe u hu)).boundary 0).pts ∧
        Y.pts = ((segmentPoints W W' u hu (hinj u hu) (hframe u hu)).boundary 1).pts := by
    intro u hu
    refine ⟨hX.trans (congrArg range (funext fun i => ?_)),
      hY.trans (congrArg range (funext fun i => ?_))⟩
    · simp only [segmentPoints, (h0 i).1, (h0 i).2, ← add_smul, sub_add_cancel, one_smul]
    · simp only [segmentPoints, (h1 i).1, (h1 i).2, ← add_smul, sub_add_cancel, one_smul]
  have hc : ∀ {f f' : ℝ → ℝ × ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ f' →
      ContDiff ℝ ∞ fun z : ℝ × ℝ => (1 - z.1) • f z.2 + z.1 • f' z.2 := fun hf hf' =>
    ((contDiff_const.sub contDiff_fst).smul (hf.comp contDiff_snd)).add
      (contDiff_fst.smul (hf'.comp contDiff_snd))
  let F : Diagram.Family X Y (Icc (0 : ℝ) 1) :=
    { graph := strands n W.dir
      colouring := { ribbon := W.colour, coupon := fun c => c.elim0 }
      strand := fun r z => (((1 - z.1) • W.pos r z.2 + z.1 • W'.pos r z.2).1,
        ((1 - z.1) • W.pos r z.2 + z.1 • W'.pos r z.2).2, z.2)
      framing := fun r z => (((1 - z.1) • W.frame r z.2 + z.1 • W'.frame r z.2).1,
        ((1 - z.1) • W.frame r z.2 + z.1 • W'.frame r z.2).2, 0)
      plaque := fun c => c.elim0
      strand_contDiffOn := fun r => ((hc (W.pos_contDiff r) (W'.pos_contDiff r)).fst.prodMk
        ((hc (W.pos_contDiff r) (W'.pos_contDiff r)).snd.prodMk contDiff_snd)).contDiffOn
      framing_contDiffOn := fun r => ((hc (W.frame_contDiff r) (W'.frame_contDiff r)).fst.prodMk
        ((hc (W.frame_contDiff r) (W'.frame_contDiff r)).snd.prodMk contDiff_const)).contDiffOn
      plaque_contDiffOn := fun c => c.elim0
      exists_diagram := fun u hu => by
        obtain ⟨E, hE⟩ := (segmentPoints W W' u hu (hinj u hu)
          (hframe u hu)).exists_diagram_shape (hends u hu).1 (hends u hu).2
        refine ⟨E, hE.trans ?_⟩
        congr 4
        exact funext fun c => c.elim0 }
  have key : ∀ u (hu : u ∈ Icc (0 : ℝ) 1) (Z : MovingPoints (Fin n) C),
      Z.pos = (fun i t => (1 - u) • W.pos i t + u • W'.pos i t) →
      Z.frame = (fun i t => (1 - u) • W.frame i t + u • W'.frame i t) →
      Z.colour = W.colour → Z.dir = W.dir → (F.diagram u hu).figure = Z.figure := by
    intro u hu Z hp hf hcol hdir
    refine (figure_of_shape_eq (W := segmentPoints W W' u hu (hinj u hu) (hframe u hu))
      (hends u hu).1 (hends u hu).2 ?_).trans ?_
    · show Shape.mk _ _ _ _ _ = _
      congr 4
      exact funext fun c => c.elim0
    · simp only [MovingPoints.figure, MovingPoints.curve, MovingPoints.velocity,
        MovingPoints.normal, hp, hf, hcol, hdir]
      rfl
  have e0 := key 0 (left_mem_Icc.2 zero_le_one) W (by simp) (by simp) rfl rfl
  have e1 := key 1 (right_mem_Icc.2 zero_le_one) W' (by simp) (by simp) hcol hdir
  exact ((Diagram.isDeformableTo_of_figure_eq (hD.trans e0.symm)).trans F.isDeformableTo).trans
    (Diagram.isDeformableTo_of_figure_eq (e1.trans hD'.symm))

end ComparisonTheorems.RibbonTangleFunctor

end

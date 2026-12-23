/-
The vertical ribbon twisted by a full turn is the twist of the object with one point.
-/
import Canon.Lemmas.RibbonGraph.FullTwist
import Canon.Lemmas.RibbonGraph.TubePoints

/-!
# The twisted ribbon and the full turn of the square

The explicit diagram `RibbonGraphB.Diagram.fullTwist` has the figure that defines the twist of
the object with one point at the centre of the square, framed by the first coordinate direction:
the figure of the vertical ribbon carried along `RibbonGraphB.Block.fullTurn`.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

/-- The ribbon twisted by a full turn has the figure that defines the twist of the object with
one point at the centre of the square: the figure of the vertical ribbon carried along the full
turn of the square. -/
theorem fullTwist_figure (X : C) (ε : Bool) :
    (fullTwist X ε).figure =
      (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X ε).tubeFigure
        Block.fullTurn := by
  have hA : (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X ε).pts =
      {((1 / 2, 1 / 2), (1, 0), X, ε)} := rfl
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · rw [mem_fullTwist_figure, Boundary.mem_tubeFigure_single hA Block.contDiff_fullTurn]
    have e : (fun s => Block.tube Block.fullTurn
        (((1 / 2 : ℝ), (1 / 2 : ℝ)).1, ((1 / 2 : ℝ), (1 / 2 : ℝ)).2, s)) =
        fun s => ((1 / 2 : ℝ), (1 / 2 : ℝ), s) := by
      funext s
      simp only [Block.tube, Block.fullTurn_app_centre]
    simp only [e]
    have hd : ∀ t : ℝ, deriv (fun s : ℝ => (((1 / 2 : ℝ), (1 / 2 : ℝ), s) : ℝ × ℝ × ℝ)) t =
        (0, 0, 1) := deriv_vertical_line (1 / 2, 1 / 2)
    have hlin : ∀ t : ℝ, (Block.fullTurn t).lin (1, 0) =
        ((1 - (smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 2) *
          Real.cos (twistAngle t),
        (1 - (smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 2) *
          Real.sin (twistAngle t)) := by
      intro t
      simp [Block.fullTurn, Block.spin, Block.lin, twistAngle]
    constructor
    · rintro ⟨s, hs, a, ha, b, hb, e, rfl⟩
      have hc := Block.fullTurn_scale_pos s
      refine ⟨s, hs, a, ha, b / (1 - (smoothStep (1 / 9) (2 / 9) s -
        smoothStep (7 / 9) (8 / 9) s) / 2), div_pos hb hc, e, ?_⟩
      rw [hd, hlin]
      refine Prod.ext (by simp only [Block.tube, Block.fullTurn_app_centre]) (Prod.ext ?_
        (Prod.ext ?_ rfl))
      · simp
      · refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero, add_zero]
          rw [← mul_assoc, div_mul_cancel₀ b hc.ne']
        · simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero, add_zero]
          rw [← mul_assoc, div_mul_cancel₀ b hc.ne']
        · simp
    · rintro ⟨s, hs, x, hx, y, hy, w, rfl⟩
      have hc := Block.fullTurn_scale_pos s
      refine ⟨s, hs, x, hx, y * (1 - (smoothStep (1 / 9) (2 / 9) s -
        smoothStep (7 / 9) (8 / 9) s) / 2), mul_pos hy hc, w, ?_⟩
      rw [hd, hlin]
      refine Prod.ext (by simp only [Block.tube, Block.fullTurn_app_centre]) (Prod.ext ?_
        (Prod.ext ?_ rfl))
      · simp
      · refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero, add_zero]
          ring
        · simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero, add_zero]
          ring
        · simp
  · rw [Boundary.tubeFigure_snd]
    ext w
    simp only [figure, couponFigure, mem_range, mem_empty_iff_false, iff_false]
    rintro ⟨c, -⟩
    exact c.elim0

/-- The explicit vertical ribbon over a point of the square is a diagram of vertical ribbons
over the boundary with this one point. -/
theorem vertical_isVertical (p : ℝ × ℝ) (hp : p ∈ openSquare) (v : ℝ × ℝ) (hv : v ≠ 0) (X : C)
    (ε : Bool) : (vertical p hp v hv X ε).IsVertical := by
  rw [IsVertical, vertical_figure]
  refine Prod.ext (Set.ext fun z => ?_) rfl
  simp [Boundary.cylinder, Boundary.single]

end Diagram

end RibbonGraphB

end

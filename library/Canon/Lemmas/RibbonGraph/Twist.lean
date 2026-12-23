/-
The linking integral of a ribbon with its push-off along the framing, for the single ribbons
over the centre of the square: the definition, and the values for the vertical ribbon and for
the ribbon twisted by a full turn.
-/
import Canon.Lemmas.RibbonGraph.TubePoints
import Canon.Lemmas.Analysis.GaussLinking.PushOff

/-!
# The twist of a single ribbon over the centre of the square

A figure that consists of a single ribbon from the centre of the bottom face of the cube to the
centre of the top face, framed at both ends by the first coordinate direction, has a linking
integral with its small push-offs along the framing (`GaussLinking.pushLinking`, computed after
a quarter turn of space that brings the ribbon into the position of a framed arc).

* `RibbonGraphB.Twist.HasTwist F L`: the figure `F` is such a ribbon, and `L` is that integral
  for some way of running through it.
* `RibbonGraphB.Twist.hasTwist_cylinder`: the vertical ribbon has the value `0`.
* `RibbonGraphB.Twist.hasTwist_fullTurn`: the ribbon twisted by a full turn has the value `4π`.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]

namespace Twist

/-- The quarter turn of space about the vertical line through the centre of the square that
carries the first coordinate direction to the opposite of the second: the centre line goes to
the vertical line through the origin. -/
def turn (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (q.2.1 - 1 / 2, 1 / 2 - q.1, q.2.2)

/-- The linear part of the quarter turn `RibbonGraphB.Twist.turn`. -/
def turnL (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (w.2.1, -w.1, w.2.2)

/-- The figure of a single ribbon of colour `X` along the curve `c`, for parameters in `[0, 1]`,
framed by the field `v`, and directed along the curve when `d` is `+` and against it when `d`
is `-`; there are no coupons. -/
def ribbonFigure (c v : ℝ → ℝ × ℝ × ℝ) (X : C) (d : Bool) : Figure C :=
  ({z | ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ,
    z = (c s, (a * outward d) • deriv c s, b • v s + e • deriv c s, X)}, ∅)

/-- The curve `c` with the field `v` is a framed ribbon from the centre of the bottom face of
the cube to the centre of the top face, framed at both ends by the first coordinate direction:
both are smooth, and after the quarter turn `RibbonGraphB.Twist.turn` they form a framed arc in
the sense of the linking integral. -/
structure IsParam (c v : ℝ → ℝ × ℝ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ c
  contDiff_frame : ContDiff ℝ ∞ v
  isFramedArc : GaussLinking.IsFramedArc (fun s => turn (c s)) fun s => turnL (v s)
  start : c 0 = (1 / 2, 1 / 2, 0)
  finish : c 1 = (1 / 2, 1 / 2, 1)

/-- The figure `F` is a single framed ribbon from the centre of the bottom face to the centre of
the top face, and `L` is the linking integral of the ribbon, run through in some way, with its
small push-offs along the framing. -/
def HasTwist (F : Figure C) (L : ℝ) : Prop :=
  ∃ (c v : ℝ → ℝ × ℝ × ℝ) (X : C) (d : Bool), IsParam c v ∧ F = ribbonFigure c v X d ∧
    ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀,
      GaussLinking.pushLinking (fun s => turn (c s)) (fun s => turnL (v s)) ε = L

/-- The quarter turn carries the vertical line through the centre of the square to the vertical
line through the origin. -/
theorem turn_centre (s : ℝ) : turn (1 / 2, 1 / 2, s) = (0, 0, s) := by
  simp [turn]

/-- The vertical line through the centre of the square, with a horizontal field of unit vectors
that is the first coordinate direction at both ends, is a framed ribbon. -/
theorem isParam_centre {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h0 : Real.sin (φ 0) = 0)
    (h0' : Real.cos (φ 0) = 1) (h1 : Real.sin (φ 1) = 0) (h1' : Real.cos (φ 1) = 1) :
    IsParam (fun s : ℝ => ((1 / 2 : ℝ), (1 / 2 : ℝ), s))
      fun s => (Real.cos (φ s), Real.sin (φ s), 0) where
  contDiff := by fun_prop
  contDiff_frame :=
    (Real.contDiff_cos.comp hφ).prodMk ((Real.contDiff_sin.comp hφ).prodMk contDiff_const)
  isFramedArc := by
    have e : (fun s : ℝ => turn (1 / 2, 1 / 2, s)) = fun s => ((0 : ℝ), (0 : ℝ), s) := by
      funext s
      exact turn_centre s
    rw [e]
    refine ⟨fun s _ t _ h => by simpa using h, fun t _ => ?_, by simp [turnL, h0, h0'],
      by simp [turnL, h1, h1'], rfl, rfl, fun t _ => by simp, fun t _ e _ _ h => h⟩
    rw [show deriv (fun s : ℝ => (((0 : ℝ), (0 : ℝ), s) : ℝ × ℝ × ℝ)) t = (0, 0, 1) from
      deriv_vertical_line (0, 0) t]
    rw [LinearIndependent.pair_iff]
    intro a b hab
    simp only [turnL, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, zero_add,
      add_zero, Prod.mk_eq_zero, mul_neg, neg_eq_zero] at hab
    obtain ⟨hs, hc, ha⟩ := hab
    have hb : b = 0 := by
      calc b = b * (Real.sin (φ t) ^ 2 + Real.cos (φ t) ^ 2) := by
            rw [Real.sin_sq_add_cos_sq, mul_one]
        _ = b * Real.sin (φ t) * Real.sin (φ t) + b * Real.cos (φ t) * Real.cos (φ t) := by ring
        _ = 0 := by rw [hs, hc]; ring
    exact ⟨ha, hb⟩
  start := rfl
  finish := rfl

/-- The figure of the ribbon along the vertical line through the centre of the square, framed
by a horizontal field of unit vectors: its points, with their tangent and framing vectors. -/
theorem mem_ribbonFigure_centre (φ : ℝ → ℝ) (X : C) (d : Bool)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ (ribbonFigure (fun s : ℝ => ((1 / 2 : ℝ), (1 / 2 : ℝ), s))
      (fun s => (Real.cos (φ s), Real.sin (φ s), 0)) X d).1 ↔
      ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ,
        z = ((1 / 2, 1 / 2, s), (0, 0, a * outward d),
          (b * Real.cos (φ s), b * Real.sin (φ s), e), X) := by
  simp only [ribbonFigure, mem_ofPred_eq]
  refine exists_congr fun s => and_congr_right fun _ => exists_congr fun a =>
    and_congr_right fun _ => exists_congr fun b => and_congr_right fun _ => exists_congr fun e => ?_
  rw [show deriv (fun s : ℝ => (((1 / 2 : ℝ), (1 / 2 : ℝ), s) : ℝ × ℝ × ℝ)) s = (0, 0, 1) from
    deriv_vertical_line (1 / 2, 1 / 2) s]
  simp

/-- The vertical ribbon over the centre of the square has linking integral `0` with its
push-offs along the framing. -/
theorem hasTwist_cylinder {X : C} {d : Bool} {A : Boundary C}
    (hA : A.pts = {((1 / 2, 1 / 2), (1, 0), X, d)}) : HasTwist A.cylinder 0 := by
  have hp := isParam_centre (φ := fun _ => 0) contDiff_const (by simp) (by simp) (by simp)
    (by simp)
  refine ⟨_, _, X, d, hp, ?_, 1, one_pos, fun ε hε => ?_⟩
  · refine Prod.ext (Set.ext fun z => ?_) rfl
    rw [mem_ribbonFigure_centre]
    simp only [Boundary.cylinder, hA, mem_singleton_iff, exists_eq_left, mem_ofPred_eq]
    refine exists_congr fun s => and_congr_right fun _ => exists_congr fun a =>
      and_congr_right fun _ => exists_congr fun b => and_congr_right fun _ =>
        exists_congr fun e => ?_
    simp
  · have e1 : (fun s : ℝ => turn (1 / 2, 1 / 2, s)) = fun s => ((0 : ℝ), (0 : ℝ), s) := by
      funext s
      exact turn_centre s
    have e2 : (fun _ : ℝ => turnL (Real.cos 0, Real.sin 0, 0)) =
        fun _ => ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) := by
      funext s
      simp [turnL]
    rw [e1, e2]
    exact GaussLinking.pushLinking_eq_zero_of_planar (by fun_prop) (fun t _ => rfl) hε.1

/-- The ribbon over the centre of the square twisted by a full turn has linking integral `4π`
with its push-offs along the framing. -/
theorem hasTwist_fullTurn {X : C} {d : Bool} {A : Boundary C}
    (hA : A.pts = {((1 / 2, 1 / 2), (1, 0), X, d)}) :
    HasTwist (A.tubeFigure Block.fullTurn) (4 * Real.pi) := by
  have hs0 : smoothStep (4 / 9) (5 / 9) 0 = 0 := smoothStep_of_le (by norm_num) (by norm_num)
  have hs1 : smoothStep (4 / 9) (5 / 9) 1 = 1 := smoothStep_of_ge (by norm_num) (by norm_num)
  have hφ : ContDiff ℝ ∞ fun s => 2 * Real.pi * smoothStep (4 / 9) (5 / 9) s :=
    contDiff_const.mul (contDiff_smoothStep _ _)
  have hp := isParam_centre hφ (by simp [hs0]) (by simp [hs0]) (by simp [hs1]) (by simp [hs1])
  refine ⟨_, _, X, d, hp, ?_, 1, one_pos, fun ε hε => ?_⟩
  · refine Prod.ext (Set.ext fun z => ?_) (Boundary.tubeFigure_snd A _)
    rw [mem_ribbonFigure_centre, Boundary.mem_tubeFigure_single hA Block.contDiff_fullTurn]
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
          Real.cos (2 * Real.pi * smoothStep (4 / 9) (5 / 9) t),
        (1 - (smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 2) *
          Real.sin (2 * Real.pi * smoothStep (4 / 9) (5 / 9) t)) := by
      intro t
      simp [Block.fullTurn, Block.spin, Block.lin]
    constructor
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
  · have e1 : (fun s : ℝ => turn (1 / 2, 1 / 2, s)) = fun s => ((0 : ℝ), (0 : ℝ), 1 * s) := by
      funext s
      rw [turn_centre, one_mul]
    have e2 : (fun s : ℝ => turnL (Real.cos (2 * Real.pi * smoothStep (4 / 9) (5 / 9) s),
        Real.sin (2 * Real.pi * smoothStep (4 / 9) (5 / 9) s), 0)) =
        fun s => (-Real.sin (-(2 * Real.pi * smoothStep (4 / 9) (5 / 9) s)),
          -Real.cos (-(2 * Real.pi * smoothStep (4 / 9) (5 / 9) s)), (0 : ℝ)) := by
      funext s
      simp [turnL]
    rw [e1, e2, GaussLinking.pushLinking_vertical_up (θ := fun s =>
      -(2 * Real.pi * smoothStep (4 / 9) (5 / 9) s)) (hφ.neg.of_le (by simp)) 0 one_pos hε.1
      (by linarith [hε.2]) (by simp [hs0]) (by simp [hs0]) (by simp [hs1]) (by simp [hs1])]
    simp only [hs0, hs1]
    ring

end Twist

end RibbonGraphB

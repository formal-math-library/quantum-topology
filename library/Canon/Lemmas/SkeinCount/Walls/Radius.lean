/-
The curves about a crossing, smoothed with any radii.
-/
import Canon.Lemmas.SkeinCount.Elliptic.Family
import Canon.Lemmas.SkeinCount.Hyperbolic.Family
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smoothings with any radii

At the time `t` there is the curve of a crossing with the parameter `t`, and after the time zero
there is also its smoothing with the radius `r t`, for a function `r` which is positive there, as
`e^{-1/t}` is.

## Main definitions and results

* `SkeinsOnBranes.Elliptic.curveOf`: the discs and the annuli of an elliptic crossing.
* `SkeinsOnBranes.Hyperbolic.curveOf`: the pairs of discs and the discs of a hyperbolic crossing.
* `SkeinsOnBranes.Wall.expNegInvGlue_grows`: the function `e^{-1/t}` grows from zero.
-/

noncomputable section

open Set
open Canon.Models.CayleyDisc SkeinsOnBranes.Wall
open scoped Manifold ContDiff

namespace SkeinsOnBranes

/-- The function `e^{-1/t}` grows continuously from zero. -/
theorem Wall.expNegInvGlue_grows : ContinuousOn expNegInvGlue (Ici 0) ∧
    StrictMonoOn expNegInvGlue (Ici 0) ∧ expNegInvGlue 0 = 0 := by
  refine ⟨(expNegInvGlue.contDiff (n := 0)).continuous.continuousOn, fun x (hx : 0 ≤ x) y _ hxy => ?_,
    expNegInvGlue.zero⟩
  rcases hx.eq_or_lt with rfl | hx
  · exact expNegInvGlue.zero.trans_lt (expNegInvGlue.pos_of_pos hxy)
  · simpa [expNegInvGlue, hx.not_ge, (hx.trans hxy).not_ge] using inv_strictAnti₀ hx hxy

/-- At a positive number it is `e^{-1/t}`. -/
theorem Wall.expNegInvGlue_abs {t : ℝ} (ht : 0 < t) : expNegInvGlue |t| = Real.exp (-1 / t) := by
  rw [abs_of_pos ht, expNegInvGlue, if_neg ht.not_ge, neg_inv, ← one_div, div_neg, ← neg_div]

open Classical in
/-- The family of the discs, and of the annuli with the radius `r g`, which begin as the disc with a
node at its centre. -/
def Elliptic.curveOf (r : ℝ → ℝ) : ℝ ⊕ Ici (0 : ℝ) → NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) :=
  Sum.elim (fun t => disc t ∅ (isNodeSet_empty _)) fun g =>
    if (g : ℝ) = 0 then disc 0 {s(Disc.middle, Disc.middle)} isNodeSet_middle else annulus (r g)

/-- The annuli begin as the disc with a node at its centre. -/
theorem Elliptic.isomorphicWithNodes_curveOf (r : ℝ → ℝ) :
    (curveOf r (half 0)).IsomorphicWithNodes (curveOf r (Sum.inl 0))
      {s(Disc.middle, Disc.middle)} := by
  have h : curveOf r (half 0) = curve (half 0) :=
    (if_pos (max_self 0)).trans (if_pos (max_self 0)).symm
  rw [h]
  exact isomorphicWithNodes_half

/-- In the chart the annuli are the smoothings with the radius `r g`. -/
theorem Elliptic.isModelPiece_curveOf {r : ℝ → ℝ} {g : ℝ} (hg : 0 < g) (hr : 0 < r g) :
    (curveOf r (half g)).IsModelPiece {x | square x < 1} (Flat.expand square)
      (ellipticDomain (r g)) fun _ : Unit => ellipticSmoothing (r g) := by
  have h : curveOf r (half g) = annulus (r (max g 0)) :=
    if_neg ((max_eq_left hg.le).trans_ne hg.ne')
  rw [h, max_eq_left hg.le]
  exact isModelPiece_annulus hr

open Classical in
/-- The family of the pairs of discs, and of the single discs with the radius `r g`, which begin as
the pair with a node. -/
def Hyperbolic.curveOf (r : ℝ → ℝ) : ℝ ⊕ Ici (0 : ℝ) → NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) :=
  Sum.elim branches fun g => if h : (g : ℝ) ≠ 0 ∧ 0 < r g then smoothing h.2 else nodal

/-- The single discs begin as the pair with a node. -/
theorem Hyperbolic.isomorphicWithNodes_curveOf (r : ℝ → ℝ) :
    (curveOf r (half 0)).IsomorphicWithNodes (curveOf r (Sum.inl 0)) {node} := by
  have h : curveOf r (half 0) = curve (half 0) :=
    (dif_neg fun h => h.1 (max_self 0)).trans (if_pos (max_self 0)).symm
  rw [h]
  exact isomorphicWithNodes_half

/-- In the chart the single discs are the smoothings with the radius `r g`. -/
theorem Hyperbolic.isModelPiece_curveOf {r : ℝ → ℝ} {g : ℝ} (hg : 0 < g) (hr : 0 < r g) :
    (curveOf r (half g)).IsModelPiece Torus.region Torus.chart hyperbolicDomain
      fun _ : Unit => hyperbolicSmoothing (r g) := by
  have hmax : max g 0 = g := max_eq_left hg.le
  have hr' : 0 < r (max g 0) := by rwa [hmax]
  have h : curveOf r (half g) = smoothing hr' := dif_pos ⟨hmax.trans_ne hg.ne', hr'⟩
  rw [h]
  simpa only [hmax] using isModelPiece_smoothing hr'

end SkeinsOnBranes

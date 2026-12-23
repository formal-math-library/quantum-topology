/-
The unit ball of four-space with the empty attaching link.
-/
import Canon.Lemmas.Manifold.Morse
import Canon.Lemmas.Published5.Cerf.SolidTori
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The unit ball

The unit ball of four-space is a 0-handle, to which 2-handles can be attached.

## Main definitions

* `Published5.Cerf.Ball.emptyLink`: the empty attaching link in the unit sphere.
-/

open Manifold Metric Set
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Published5.Cerf.Ball

/-- The derivative of the function that cuts out the unit ball. -/
theorem hasFDerivAt_norm_sq_sub (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) => ‖x‖ ^ 2 - 1)
      ((2 • innerSL ℝ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) x) x :=
  (HasStrictFDerivAt.hasFDerivAt (hasStrictFDerivAt_norm_sq x)).sub_const 1

/-- The second derivative of the function that cuts out the unit ball. -/
theorem chartHessianB_norm_sq_sub (x u v : EuclideanSpace ℝ (Fin 4)) :
    chartHessianB (𝓡 4) (fun x : EuclideanSpace ℝ (Fin 4) => ‖x‖ ^ 2 - 1) x u v = 2 * ⟪u, v⟫ := by
  rw [chartHessian_eq_fderiv_fderiv,
    show fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 4) => ‖x‖ ^ 2 - 1) = _ from
      funext fun x => (hasFDerivAt_norm_sq_sub x).fderiv, ContinuousLinearMap.fderiv]
  simp
  rfl

/-- The empty attaching link in the boundary of the unit ball of four-space. -/
def emptyLink : AttachingLink (EuclideanSpace ℝ (Fin 4)) where
  cut x := ‖x‖ ^ 2 - 1
  contMDiff_cut := contMDiff_iff_contDiff.2 ((contDiff_norm_sq ℝ).sub contDiff_const)
  isRegularValue_cut x hx := by
    have hx1 : ‖x‖ ^ 2 = 1 := sub_eq_zero.1 hx
    refine ⟨(hasFDerivAt_norm_sq_sub x).differentiableAt.mdifferentiableAt, ?_⟩
    rw [mfderiv_eq_fderiv, (hasFDerivAt_norm_sq_sub x).fderiv]
    intro (r : ℝ)
    refine ⟨(r / 2) • x, ?_⟩
    show (2 • innerSL ℝ x) ((r / 2) • x) = r
    simp [hx1]
  isCompact_nonpos := by
    have h : {x : EuclideanSpace ℝ (Fin 4) | ‖x‖ ^ 2 - 1 ≤ 0} = closedBall 0 1 := by
      ext x
      rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg x)]
      exact (sub_nonpos (a := ‖x‖ ^ 2) (b := 1))
    rw [h]
    exact isCompact_closedBall _ _
  isNondegenerate_of_neg x hx _ := hx.isNondegenerateCriticalPoint
    BoundarylessManifold.isInteriorPoint fun u hu =>
      ⟨u, by
        rw [chartHessianB_norm_sq_sub, real_inner_self_eq_norm_sq]
        have := norm_pos_iff.2 hu
        positivity⟩
  index_le_one_of_neg x _ _ := (morseIndex_eq_zero_of_nonneg fun u => by
    rw [chartHessianB_norm_sq_sub, real_inner_self_eq_norm_sq]
    positivity).trans_le zero_le_one
  numTubes := 0
  tube := Fin.elim0
  isTubeFamily := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩

/-- A point of the level. -/
theorem cut_single : emptyLink.cut (EuclideanSpace.single 0 1) = 0 := by simp [emptyLink]

/-- The level is the unit sphere. -/
theorem norm_eq_one {x : EuclideanSpace ℝ (Fin 4)} (hx : emptyLink.cut x = 0) : ‖x‖ = 1 := by
  have h : ‖x‖ ^ 2 - 1 = 0 := hx
  nlinarith [norm_nonneg x]

end Published5.Cerf.Ball

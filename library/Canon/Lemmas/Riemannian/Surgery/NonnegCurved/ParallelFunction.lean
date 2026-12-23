/-
Functions with vanishing Hessian in coordinates.
-/
import Canon.Lemmas.Riemannian.Geodesic.Exponential
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.ConeSmooth.Coordinate
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Functions that are affine along geodesics

* `Riemannian.IsExpNear.hess_eq_zero_of_affine`: a smooth function that is affine along the short
  radial geodesics from a point has vanishing Hessian there, and its differential is the slope.
* `Riemannian.IsMetricOn.exists_gradient`: the gradient, with the curvature annihilating it.
* `Riemannian.IsMetricOn.sectionalCurvature_eq_zero_of_finrank_two`: in dimension two a vector
  annihilated by the curvature makes the curvature vanish.
-/

open Set Filter Metric
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {f : E → ℝ} {y : E} {r : ℝ} {Ex Lg : E × E → E}

/-- A smooth function that is affine along the short radial geodesics from `y` has vanishing
Hessian at `y`, and its differential is its slope along them. -/
theorem IsExpNear.hess_eq_zero_of_affine (hE : IsExpNear g U y r Ex Lg) (hg : IsMetricOn g U)
    (hf : ContDiffOn ℝ ∞ f U) {δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r)
    (haff : ∀ w ∈ ball (0 : E) δ, ∀ t ∈ Icc (0 : ℝ) 1,
      f (Ex (y, t • w)) = (1 - t) * f y + t * f (Ex (y, w))) :
    (∀ u v, fderiv ℝ (fderiv ℝ f) y u v = fderiv ℝ f y (christoffel g y u v)) ∧
      ∀ w ∈ ball (0 : E) δ, fderiv ℝ f y w = f (Ex (y, w)) - f y := by
  have hy : y ∈ ball y r := mem_ball_self hE.pos
  have hyU : y ∈ U := hE.ball_subset hy
  set H := fderiv ℝ (fderiv ℝ f) y
  have hfd : ∀ z ∈ U, HasFDerivAt f (fderiv ℝ f z) z := fun z hz =>
    ((hf.contDiffAt (hg.isOpen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hfd2 : HasFDerivAt (fderiv ℝ f) H y :=
    (((hf.contDiffAt (hg.isOpen.mem_nhds hyU)).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)).hasFDerivAt
  have key : ∀ w ∈ ball (0 : E) δ,
      fderiv ℝ f y w = f (Ex (y, w)) - f y ∧ H w w = fderiv ℝ f y (christoffel g y w w) := by
    intro w hw
    set c : ℝ → E := fun t => Ex (y, t • w) with hcdef
    have hc := hE.geodesic y hy w
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, t • w ∈ ball (0 : E) r := fun t ht => by
      rw [mem_ball_zero_iff] at hw ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact ((mul_le_of_le_one_left (norm_nonneg w) ht.2).trans_lt hw).trans_le hδr
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have hc0 : c 0 = y := by simp [hcdef, hE.map_zero y hy]
    have hd0 : deriv c 0 = w := hE.deriv_zero y hy w
    -- the derivative is constant on `[0,1]`
    have hconst : EqOn (fun t => fderiv ℝ f (c t) (deriv c t))
        (fun _ => f (Ex (y, w)) - f y) (Icc 0 1) := fun t ht => by
      have h1 := ((hfd _ (hc.mem t (hmem t ht))).comp_hasDerivAt t
        (hc.hasDerivAt t (hmem t ht))).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
      have h2 : HasDerivWithinAt (f ∘ c) (f (Ex (y, w)) - f y) (Icc 0 1) t :=
        ((((hasDerivAt_id t).const_sub 1).mul_const (f y)).add
          ((hasDerivAt_id t).mul_const (f (Ex (y, w))))).hasDerivWithinAt.congr
            (fun s hs => haff w hw s hs) (haff w hw t ht) |>.congr_deriv (by simp; ring)
      exact (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ h1 h2
    refine ⟨by simpa [hc0, hd0] using hconst h0, ?_⟩
    have e1 : HasDerivAt (fun t => fderiv ℝ f (c t)) (H w) 0 := by
      have hfd2' : HasFDerivAt (fderiv ℝ f) H (c 0) := by rw [hc0]; exact hfd2
      have := hfd2'.comp_hasDerivAt 0 (hc.hasDerivAt 0 (hmem 0 h0))
      rw [show deriv (fun t : ℝ => Ex (y, t • w)) 0 = w from hd0] at this
      exact this
    have e2 := (e1.clm_apply (hc.hasDerivAt_deriv 0 (hmem 0 h0))).hasDerivWithinAt
      (s := Icc (0 : ℝ) 1)
    have e3 := (uniqueDiffOn_Icc zero_lt_one 0 h0).eq_deriv _ e2
      ((hasDerivWithinAt_const (0 : ℝ) _ _).congr hconst (hconst h0))
    rw [show deriv (fun t : ℝ => Ex (y, t • w)) 0 = w from hd0] at e3
    simp only [hc0, zero_smul, hE.map_zero y hy, map_neg] at e3
    linarith
  refine ⟨?_, fun w hw => (key w hw).1⟩
  have hdiag : ∀ w, H w w = fderiv ℝ f y (christoffel g y w w) := fun w => by
    set s : ℝ := δ / 2 / (‖w‖ + 1) with hsdef
    have hs0 : 0 < s := by positivity
    have := (key (s • w) (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs0, hsdef,
        div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg w])).2
    simp only [← christoffelCLM_apply, map_smul, smul_apply, smul_eq_mul] at this ⊢
    exact mul_left_cancel₀ (mul_pos hs0 hs0).ne' (by linear_combination this)
  intro u v
  have hH : ∀ a b, H a b = H b a := ((hf.contDiffAt (hg.isOpen.mem_nhds hyU)).of_le
    (m := 2) (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt (by simp) |>.eq
  have hsum := hdiag (u + v)
  have h1 := hdiag u
  have h2 := hdiag v
  simp only [← christoffelCLM_apply, map_add, add_apply] at hsum h1 h2 ⊢
  rw [hg.christoffelCLM_comm y v u, hH v u] at hsum
  linarith

namespace IsMetricOn

/-- The gradient of a function of vanishing Hessian, annihilated by the curvature. -/
theorem exists_gradient (hg : IsMetricOn g U) (hf : ContDiffOn ℝ ∞ f U)
    (hh : ∀ z ∈ U, ∀ u v, fderiv ℝ (fderiv ℝ f) z u v = fderiv ℝ f z (christoffel g z u v))
    (hy : y ∈ U) :
    ∃ T, (∀ v, g y T v = fderiv ℝ f y v) ∧ ∀ u v w, g y (curvature g y u v w) T = 0 := by
  refine ⟨ContinuousLinearMap.inverse (g y) (fderiv ℝ f y), fun v => ?_, fun u v w => ?_⟩
  · rw [(hg.isInvertible hy).self_apply_inverse]
  · rw [hg.symm y, (hg.isInvertible hy).self_apply_inverse]
    exact fderiv_curvature_eq_zero hg hf (κ := 0) (fun z hz u v => by rw [hh z hz]; ring) hy u v w

/-- In dimension two a non-zero vector annihilated by the curvature makes it vanish. -/
theorem sectionalCurvature_eq_zero_of_finrank_two (hg : IsMetricOn g U) (hy : y ∈ U)
    (h2 : Module.finrank ℝ E = 2) {T : E} (hT : T ≠ 0)
    (hR : ∀ u v w, g y (curvature g y u v w) T = 0) (u v : E) :
    sectionalCurvature g y u v = 0 := by
  have hsk : ∀ a b w, g y (curvature g y a b T) w = 0 := fun a b w => by
    rw [hg.apply_curvature_swap hy, hR, neg_zero]
  -- a second basis vector
  obtain ⟨w, hw⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := ℝ) (by omega) hT
  have hspan : ∀ z : E, ∃ a c : ℝ, a • T + c • w = z := fun z => by
    have := hw.span_eq_top_of_card_eq_finrank (by simp [h2])
    exact Submodule.mem_span_pair.1 (by
      rw [show ({T, w} : Set E) = range ![T, w] by simp [Set.pair_comm]] at *
      rw [this]; trivial)
  have hlin : ∀ p q (a b : ℝ),
      curvature g y p q (a • T + b • w) = a • curvature g y p q T + b • curvature g y p q w :=
    fun p q a b => by
      simp only [hg.curvature_eq hy, map_add, map_smul]
      module
  obtain ⟨a, b, hu⟩ := hspan u
  obtain ⟨c, d, hv⟩ := hspan v
  have hww : g y (curvature g y u v w) w = 0 := by
    linarith [hg.apply_curvature_swap hy u v w w]
  have h0 : g y (curvature g y u v u) v = 0 := by
    refine (congrArg (g y (curvature g y u v u)) hv.symm).trans ?_
    rw [show curvature g y u v u = a • curvature g y u v T + b • curvature g y u v w by
      rw [← hlin, hu]]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsk, hR, hww]
    ring
  rw [sectionalCurvature, h0, neg_zero, zero_div]

end IsMetricOn

end Riemannian

/-
Pushing the graph of a square root along the gradient.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Pushing the graph of a square root along the gradient

For a smooth function `F` on space the half hypersurface `b² = F q`, `b ≥ 0`, has a corner-free
projection to the domain `F ≥ 0`: the map `(q, b) ↦ q + ε b ∇F q` for small `ε > 0`.  Unlike
`(q, b) ↦ q` it is regular over the zero set, where it is the identity.  These are the estimates
for one pair of points: injectivity, regularity, and the sign of `F` at the image.

## Main results

* `Manifold3.GenusBound.exists_gradient_bound`: the constant of a ball.
* `Manifold3.GenusBound.push_injective`, `Manifold3.GenusBound.push_regular`,
  `Manifold3.GenusBound.abs_push_sub_le`: the three estimates.
-/

open scoped ContDiff RealInnerProductSpace
open Metric

noncomputable section

namespace Manifold3.GenusBound

/-- The gradient of a function on space. -/
def gradField (F : EuclideanSpace ℝ (Fin 3) → ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ
    (Fin 3) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm (fderiv ℝ F q)

/-- The gradient represents the differential. -/
theorem inner_gradField (F : EuclideanSpace ℝ (Fin 3) → ℝ) (q w : EuclideanSpace ℝ (Fin 3)) :
    ⟪gradField F q, w⟫ = fderiv ℝ F q w :=
  InnerProductSpace.toDual_symm_apply

/-- The gradient of a smooth function is smooth. -/
theorem contDiff_gradField {F : EuclideanSpace ℝ (Fin 3) → ℝ} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞
    (gradField F) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.contDiff.comp (hF.fderiv_right (by
      simp))

/-- Bounds for the gradient, its variation and the error of the linear approximation in a
ball. -/
theorem exists_gradient_bound {F : EuclideanSpace ℝ (Fin 3) → ℝ} (hF : ContDiff ℝ ∞ F) (R : ℝ) :
    ∃ L, 0 ≤ L ∧ ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ‖gradField F q‖ ≤ L ∧ ‖fderiv ℝ (gradField F) q‖ ≤ L ∧
      ∀ q' ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, ‖gradField F q - gradField F q'‖ ≤ L * ‖q
          - q'‖ ∧
        |F q - F q' - ⟪gradField F q', q - q'⟫| ≤ L * ‖q - q'‖ ^ 2 := by
  have hg := contDiff_gradField hF
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3))
      R).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3))
      R).exists_bound_of_continuousOn
    (hg.continuous_fderiv (by simp)).continuousOn
  refine ⟨max (max A C) 0, le_max_right _ _, fun q hq => ?_⟩
  have hlip : ∀ a ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, ∀ b ∈ closedBall (0 :
      EuclideanSpace ℝ (Fin 3)) R,
      ‖gradField F a - gradField F b‖ ≤ max (max A C) 0 * ‖a - b‖ := fun a ha b hb =>
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (hg.differentiable (by simp)) x)
      (fun x hx => (hC x hx).trans (le_max_of_le_left (le_max_right _ _))) hb ha
  refine ⟨(hA q hq).trans (le_max_of_le_left (le_max_left _ _)),
    (hC q hq).trans (le_max_of_le_left (le_max_right _ _)), fun q' hq' => ⟨hlip q hq q' hq', ?_⟩⟩
  have hseg : segment ℝ q' q ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R :=
    (convex_closedBall _ _).segment_subset hq' hq
  have h := (convex_segment q' q).norm_image_sub_le_of_norm_fderiv_le'
    (φ := fderiv ℝ F q') (C := max (max A C) 0 * ‖q - q'‖)
    (fun x _ => (hF.differentiable (by simp)) x) (fun x hx => by
      rw [← (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.norm_map, map_sub]
      refine (hlip x (hseg hx) q' hq').trans
        (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
      exact norm_sub_le_of_mem_segment hx) (left_mem_segment ℝ q' q) (right_mem_segment ℝ q' q)
  rw [inner_gradField, pow_two, ← mul_assoc, ← Real.norm_eq_abs]
  exact h

variable {F : EuclideanSpace ℝ (Fin 3) → ℝ} {L B ε : ℝ}

/-- **Injectivity of the push.**  Two points of the half hypersurface with the same image
coincide. -/
theorem push_injective {q q' : EuclideanSpace ℝ (Fin 3)} {b b' : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (hεL
    : ε * B * L < 1 / 2)
    (hb : b ∈ Set.Icc 0 B) (hb' : b' ∈ Set.Icc 0 B) (hq : b ^ 2 = F q) (hq' : b' ^ 2 = F q')
    (hlip : ‖gradField F q - gradField F q'‖ ≤ L * ‖q - q'‖)
    (htay : |F q - F q' - ⟪gradField F q', q - q'⟫| ≤ L * ‖q - q'‖ ^ 2)
    (heq : q + (ε * b) • gradField F q = q' + (ε * b') • gradField F q') : q = q' ∧ b = b' := by
  set d := q - q' with hd
  set u := gradField F q - gradField F q'
  set i := ⟪gradField F q', d⟫
  have h1 : ‖d‖ ^ 2 + ε * b * ⟪u, d⟫ + ε * (b - b') * i = 0 := by
    have h0 : d + (ε * b) • u + (ε * (b - b')) • gradField F q' = 0 := by
      have := sub_eq_zero.2 heq
      rw [← this]
      simp only [d, u, smul_sub, mul_sub, sub_smul]
      abel
    have := congrArg (fun w => ⟪w, d⟫) h0
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      inner_zero_left] at this
    linarith
  have h2 : -(L * ‖d‖ ^ 2) ≤ ⟪u, d⟫ := by
    have := (abs_real_inner_le_norm u d).trans
      (mul_le_mul_of_nonneg_right hlip (norm_nonneg d))
    linarith [neg_abs_le ⟪u, d⟫]
  have hsum : (b - b') * i ≥ -(B * L * ‖d‖ ^ 2) := by
    have hi : i = (b - b') * (b + b') - (F q - F q' - i) := by
      rw [← hq, ← hq']
      ring
    have h3 : (b - b') * (F q - F q' - i) ≤ B * (L * ‖d‖ ^ 2) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (abs_le.2 ⟨by linarith [hb.1, hb'.2], by linarith [hb'.1, hb.2]⟩) htay
        (abs_nonneg _) (hb.1.trans hb.2)
    have h4 : 0 ≤ (b - b') * (b - b') * (b + b') :=
      mul_nonneg (mul_self_nonneg _) (by linarith [hb.1, hb'.1])
    rw [hi]
    linarith
  have hd0 : ‖d‖ ^ 2 ≤ 0 := by
    have h5 : -(ε * B * L * ‖d‖ ^ 2) ≤ ε * b * ⟪u, d⟫ := by
      have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hε hb.1)
      have h6 : ε * b * (L * ‖d‖ ^ 2) ≤ ε * B * (L * ‖d‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb.2 hε) (by positivity)
      linarith
    have h7 : -(ε * B * L * ‖d‖ ^ 2) ≤ ε * (b - b') * i := by
      have := mul_le_mul_of_nonneg_left hsum hε
      linarith
    nlinarith
  have hqq : q = q' := by
    rw [← sub_eq_zero, ← norm_eq_zero]
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hd0 (sq_nonneg _))
  exact ⟨hqq, (pow_left_inj₀ hb.1 hb'.1 two_ne_zero).1 (by rw [hq, hq', hqq])⟩

/-- **Regularity of the push.**  A tangent vector `(w, t)` of the half hypersurface which the
differential of the push annihilates is zero. -/
theorem push_regular {q w : EuclideanSpace ℝ (Fin 3)} {b t : ℝ} (hε : 0 < ε) (hεL : ε * B * L < 1)
    (hb : b ∈ Set.Icc 0 B) (hL : ‖fderiv ℝ (gradField F) q‖ ≤ L)
    (hreg : F q = 0 → gradField F q ≠ 0) (hq : b ^ 2 = F q)
    (hw : 2 * b * t = ⟪gradField F q, w⟫)
    (h0 : w + (ε * t) • gradField F q + (ε * b) • fderiv ℝ (gradField F) q w = 0) :
    w = 0 ∧ t = 0 := by
  have h1 : ‖w‖ ^ 2 + ε * t * (2 * b * t) + ε * b * ⟪fderiv ℝ (gradField F) q w, w⟫ = 0 := by
    have := congrArg (fun v => ⟪v, w⟫) h0
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, ← hw,
      inner_zero_left] at this
    linarith
  have h2 : -(L * ‖w‖ ^ 2) ≤ ⟪fderiv ℝ (gradField F) q w, w⟫ := by
    have := (abs_real_inner_le_norm (fderiv ℝ (gradField F) q w) w).trans
      (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ w).trans
        (mul_le_mul_of_nonneg_right hL (norm_nonneg _))) (norm_nonneg w))
    linarith [neg_abs_le ⟪fderiv ℝ (gradField F) q w, w⟫]
  have hw0 : w = 0 := by
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hε.le hb.1)
    have h4 : ε * b * (L * ‖w‖ ^ 2) ≤ ε * B * (L * ‖w‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb.2 hε.le)
        (mul_nonneg ((norm_nonneg _).trans hL) (sq_nonneg _))
    have h5 : 0 ≤ ε * t * (2 * b * t) := by
      have := mul_nonneg (mul_nonneg hε.le hb.1) (mul_self_nonneg t)
      linarith
    have h6 : ‖w‖ ^ 2 ≤ 0 := by nlinarith
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h6 (sq_nonneg _)))
  refine ⟨hw0, ?_⟩
  subst hw0
  simp only [map_zero, smul_zero, add_zero, zero_add, inner_zero_right] at h0 hw
  rcases mul_eq_zero.1 hw with hb0 | ht
  · have hb0' : b = 0 := by linarith [(mul_eq_zero.1 hb0).resolve_left two_ne_zero]
    have hg := hreg (by rw [← hq, hb0']; ring)
    rcases smul_eq_zero.1 h0 with h | h
    · exact (mul_eq_zero.1 h).resolve_left hε.ne'
    · exact absurd h hg
  · exact ht

/-- **The value of `F` at the image of the push**, up to the error of the linear
approximation. -/
theorem abs_push_sub_le {q : EuclideanSpace ℝ (Fin 3)} {b : ℝ} (hq : b ^ 2 = F q)
    (htay : |F (q + (ε * b) • gradField F q) - F q -
      ⟪gradField F q, q + (ε * b) • gradField F q - q⟫| ≤
        L * ‖q + (ε * b) • gradField F q - q‖ ^ 2) :
    |F (q + (ε * b) • gradField F q) - (b ^ 2 + ε * b * ‖gradField F q‖ ^ 2)| ≤
      L * ε ^ 2 * b ^ 2 * ‖gradField F q‖ ^ 2 := by
  rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs, mul_pow] at htay
  rw [hq] at htay ⊢
  refine le_trans (le_of_eq (congrArg _ (by ring))) (htay.trans (le_of_eq (by ring)))

end Manifold3.GenusBound

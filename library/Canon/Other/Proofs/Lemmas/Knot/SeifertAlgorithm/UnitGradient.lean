import Canon.Other.Proofs.Knot.Diagram.Projection
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Unit normals of level sets in space

The unit gradient of a function is the normal of its level set. For a level set cut off by a
second function along a curve, the side to which the cross product of the normal and the velocity
points is read off from the derivatives of the two functions in a vertical and a horizontal
direction.
-/

noncomputable section

open scoped ContDiff RealInnerProductSpace Matrix Gradient
open Set InnerProductSpace

namespace Canon.SeifertBand

/-- The plane part of a point of space. -/
def ground : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))

/-- The point of space over a point of the plane at a height. -/
def spacePoint (x : ℝ × ℝ) (z : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[x.1, x.2, z]

lemma ground_apply (y : EuclideanSpace ℝ (Fin 3)) : ground y = (y 0, y 1) := rfl

@[simp] lemma spacePoint_two (x : ℝ × ℝ) (z : ℝ) : spacePoint x z 2 = z := rfl

lemma ground_spacePoint (x : ℝ × ℝ) (z : ℝ) : ground (spacePoint x z) = x := rfl

lemma spacePoint_ground (y : EuclideanSpace ℝ (Fin 3)) : spacePoint (ground y) (y 2) = y := by
  ext j
  fin_cases j <;> rfl

lemma eq_spacePoint {y : EuclideanSpace ℝ (Fin 3)} {x : ℝ × ℝ} {z : ℝ} (hx : ground y = x)
    (hz : y 2 = z) : y = spacePoint x z := by
  rw [← hx, ← hz, spacePoint_ground]

lemma continuous_spacePoint : Continuous fun v : (ℝ × ℝ) × ℝ => spacePoint v.1 v.2 := by
  unfold spacePoint
  fun_prop

/-- The gradient of a function, scaled to length one. -/
def unitGradient (f : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  NormedSpace.normalize (∇ f x)

variable {f g : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}

lemma inner_gradient (v : EuclideanSpace ℝ (Fin 3)) : ⟪∇ f x, v⟫ = fderiv ℝ f x v :=
  toDual_symm_apply

lemma gradient_ne_zero (h : fderiv ℝ f x ≠ 0) : ∇ f x ≠ 0 := fun h0 =>
  h ((LinearIsometryEquiv.map_eq_zero_iff _).1 h0)

lemma norm_unitGradient (h : fderiv ℝ f x ≠ 0) : ‖unitGradient f x‖ = 1 :=
  NormedSpace.norm_normalize_eq_one_iff.2 (gradient_ne_zero h)

lemma fderiv_unitGradient_pos (h : fderiv ℝ f x ≠ 0) :
    0 < fderiv ℝ f x (unitGradient f x) := by
  have h0 := norm_pos_iff.2 (gradient_ne_zero h)
  rw [← inner_gradient, unitGradient, NormedSpace.normalize, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  positivity

lemma fderiv_eq_zero_of_inner_unitGradient (h : fderiv ℝ f x ≠ 0) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : ⟪unitGradient f x, v⟫ = 0) : fderiv ℝ f x v = 0 := by
  rw [unitGradient, NormedSpace.normalize, real_inner_smul_left, inner_gradient,
    mul_eq_zero] at hv
  exact hv.resolve_left (inv_ne_zero (norm_ne_zero_iff.2 (gradient_ne_zero h)))

lemma unitGradient_eq_of_smul {c : ℝ} (hc : 0 < c) (h : fderiv ℝ f x = c • fderiv ℝ g x) :
    unitGradient f x = unitGradient g x := by
  rw [unitGradient, unitGradient, gradient, gradient, h, map_smulₛₗ, conj_trivial,
    NormedSpace.normalize_smul_of_pos hc]

lemma continuousOn_unitGradient {U s : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hs : s ⊆ U) (h : ∀ y ∈ s, fderiv ℝ f y ≠ 0) :
    ContinuousOn (unitGradient f) s := by
  have hg : ContinuousOn (fun y => ∇ f y) s :=
    (toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp_continuousOn
      ((hf.continuousOn_fderiv_of_isOpen hU (by simp)).mono hs)
  exact (hg.norm.inv₀ fun y hy => norm_ne_zero_iff.2 (gradient_ne_zero (h y hy))).smul hg

/-- If two functions are constant in the direction `v`, the sign of the derivative of the second
on the cross product of the normal of the first and `v` is read off in two directions. -/
lemma fderiv_cross_unitGradient_pos {h : EuclideanSpace ℝ (Fin 3) → ℝ}
    {v : EuclideanSpace ℝ (Fin 3)} {T : ℝ × ℝ} (hfv : fderiv ℝ f x v = 0)
    (hhv : fderiv ℝ h x v = 0)
    (hpos : 0 < (fderiv ℝ h x (spacePoint 0 1) * fderiv ℝ f x (spacePoint T 0) -
      fderiv ℝ h x (spacePoint T 0) * fderiv ℝ f x (spacePoint 0 1)) *
        Link.planeCross T (ground v)) :
    0 < fderiv ℝ h x
      (WithLp.toLp 2 (WithLp.ofLp (unitGradient f x) ⨯₃ WithLp.ofLp v)) := by
  have hf : fderiv ℝ f x ≠ 0 := fun h0 => by simp [h0] at hpos
  have hn : 0 < ‖∇ f x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (gradient_ne_zero hf))
  simp only [← inner_gradient] at *
  simp only [unitGradient, NormedSpace.normalize]
  generalize ∇ h x = A at *
  generalize ∇ f x = B at *
  generalize ‖B‖⁻¹ = r at *
  simp [PiLp.inner_apply, Fin.sum_univ_three, cross_apply, spacePoint, ground_apply,
    Link.planeCross] at *
  set P := A 0 * (B 1 * v 2 - B 2 * v 1) + A 1 * (B 2 * v 0 - B 0 * v 2) +
    A 2 * (B 0 * v 1 - B 1 * v 0)
  have key : P * (T.1 * v 1 - T.2 * v 0) ^ 2 = (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) *
      ((A 2 * (T.1 * B 0 + T.2 * B 1) - (T.1 * A 0 + T.2 * A 1) * B 2) *
        (T.1 * v 1 - T.2 * v 0)) := by
    simp only [P]
    grobner
  have hv : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    by_contra! hle
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    simp [h0, h1] at hpos
  have hP : 0 < P := pos_of_mul_pos_left (key ▸ mul_pos hv (by linarith)) (sq_nonneg _)
  nlinarith [mul_pos hn hP]

/-- Two forms on the plane that kill `T` and are positive on `R` are positive multiples of one
another. -/
lemma exists_pos_smul_eq {A B : ℝ × ℝ →L[ℝ] ℝ} {T R : ℝ × ℝ}
    (hTR : Link.planeCross T R ≠ 0) (hA : A T = 0) (hB : B T = 0) (hAR : 0 < A R)
    (hBR : 0 < B R) : ∃ c : ℝ, 0 < c ∧ A = c • B := by
  refine ⟨A R / B R, div_pos hAR hBR, ContinuousLinearMap.ext fun w => ?_⟩
  have key : Link.planeCross T R • w = Link.planeCross w R • T + Link.planeCross T w • R := by
    refine Prod.ext ?_ ?_ <;> simp [Link.planeCross] <;> ring
  have hA' := congrArg A key
  have hB' := congrArg B key
  simp [hA, hB] at hA' hB' ⊢
  field_simp
  apply mul_left_cancel₀ hTR
  linear_combination (B R) * hA' - (A R) * hB'

end Canon.SeifertBand

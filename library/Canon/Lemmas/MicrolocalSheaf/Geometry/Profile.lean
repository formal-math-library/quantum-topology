/-
Small hypersurface profiles and their gradients.
-/
import Canon.Lemmas.MicrolocalSheaf.Geometry.SphereEquation
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Profiles of hypersurface families

A profile is a function `χ : P × E × E → ℝ`; it stands for the family of hypersurfaces
`{(x, z) | ‖z - x‖ ^ 2 = 1 + χ (p, x, z - x)}` of `E × E`, a perturbation of the unit distance
hypersurface.  A covector `(x, ξ)` is transformed to `(z, ζ)` when `(-ξ, ζ)` is a positive normal
of the hypersurface of the parameter at `(x, z)`.

## Main definitions

* `MicrolocalSheaf.IsSmallProfile χ`: `χ` is smooth, small, and has slowly varying gradients.
* `MicrolocalSheaf.Transforms χ p v v'`: the relation of the conormal of the hypersurface.
-/

open scoped ContDiff RealInnerProductSpace NNReal

noncomputable section

namespace MicrolocalSheaf

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- The unit vector in the direction of `ξ`. -/
def direction (ξ : E) : E := ‖ξ‖⁻¹ • ξ

/-- A direction has norm one. -/
theorem norm_direction {ξ : E} (h : ξ ≠ 0) : ‖direction ξ‖ = 1 := norm_smul_inv_norm h

/-- A vector is its norm times its direction. -/
theorem norm_smul_direction (ξ : E) : ‖ξ‖ • direction ξ = ξ := by
  rcases eq_or_ne ξ 0 with rfl | h
  · simp [direction]
  · rw [direction, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]

/-- A positive multiple has the same direction. -/
theorem direction_smul {c : ℝ} (hc : 0 < c) (ξ : E) : direction (c • ξ) = direction ξ := by
  rw [direction, direction, norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
  congr 1
  rw [mul_inv]
  field_simp

/-- The direction depends smoothly on a non-zero vector. -/
theorem contDiffAt_direction {ξ : E} (h : ξ ≠ 0) : ContDiffAt ℝ ∞ (direction : E → E) ξ :=
  ((contDiffAt_norm ℝ h).inv (norm_ne_zero_iff.2 h)).smul contDiffAt_id

/-- Moving the base point by the differential of the direction does not change the pairing. -/
theorem inner_fderiv_direction {ξ : E} (h : ξ ≠ 0) (v : E) :
    ⟪ξ, fderiv ℝ (direction : E → E) ξ v⟫ = 0 := by
  have hd : DifferentiableAt ℝ (direction : E → E) ξ :=
    (contDiffAt_direction h).differentiableAt (by simp)
  have hev : (fun η : E => ⟪direction η, direction η⟫) =ᶠ[nhds ξ] fun _ => (1 : ℝ) := by
    filter_upwards [isOpen_ne.mem_nhds h] with η hη
    rw [real_inner_self_eq_norm_sq, norm_direction hη, one_pow]
  have h1 := fderiv_inner_apply ℝ hd hd v
  rw [hev.fderiv_eq, real_inner_comm (direction ξ) (fderiv ℝ direction ξ v)] at h1
  simp only [fderiv_fun_const, Pi.zero_apply, zero_apply] at h1
  have h2 : ⟪ξ, fderiv ℝ direction ξ v⟫ = ⟪‖ξ‖ • direction ξ, fderiv ℝ direction ξ v⟫ := by
    rw [norm_smul_direction ξ]
  rw [h2, real_inner_smul_left, show ⟪direction ξ, fderiv ℝ direction ξ v⟫ = 0 by linarith, mul_zero]

variable [CompleteSpace E]

/-- The gradient of a profile in the base point `x`. -/
def gradBase (χ : P × E × E → ℝ) (q : P × E × E) : E :=
  (InnerProductSpace.toDual ℝ E).symm
    ((fderiv ℝ χ q).comp ((ContinuousLinearMap.inr ℝ P (E × E)).comp (.inl ℝ E E)))

/-- The gradient of a profile in the displacement `w = z - x`. -/
def gradFib (χ : P × E × E → ℝ) (q : P × E × E) : E :=
  (InnerProductSpace.toDual ℝ E).symm
    ((fderiv ℝ χ q).comp ((ContinuousLinearMap.inr ℝ P (E × E)).comp (.inr ℝ E E)))

/-- The differential of a profile in the parameter. -/
def timeDeriv (χ : P × E × E → ℝ) (q : P × E × E) : P →L[ℝ] ℝ :=
  (fderiv ℝ χ q).comp (.inl ℝ P (E × E))

/-- The pairing with the gradient in the base point. -/
theorem inner_gradBase (χ : P × E × E → ℝ) (q : P × E × E) (b : E) :
    ⟪gradBase χ q, b⟫ = fderiv ℝ χ q (0, b, 0) := by
  simp [gradBase]

/-- The pairing with the gradient in the displacement. -/
theorem inner_gradFib (χ : P × E × E → ℝ) (q : P × E × E) (c : E) :
    ⟪gradFib χ q, c⟫ = fderiv ℝ χ q (0, 0, c) := by
  simp [gradFib]

/-- The differential of a profile through its three partial differentials. -/
theorem fderiv_eq_timeDeriv_add (χ : P × E × E → ℝ) (q : P × E × E) (a : P) (b c : E) :
    fderiv ℝ χ q (a, b, c) =
      timeDeriv χ q a + ⟪gradBase χ q, b⟫ + ⟪gradFib χ q, c⟫ := by
  rw [inner_gradBase, inner_gradFib]
  simp only [timeDeriv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  rw [← map_add, ← map_add]
  simp

/-- A profile is small when it is smooth and it and its two gradients are small and slowly
varying in the point, at every parameter. -/
structure IsSmallProfile (χ : P × E × E → ℝ) : Prop where
  /-- The profile is smooth. -/
  smooth : ContDiff ℝ ∞ χ
  /-- The profile is small. -/
  abs_le : ∀ q, |χ q| ≤ 1 / 100
  /-- The profile varies slowly in the point. -/
  lipschitz : ∀ p, LipschitzWith (1 / 100) fun v : E × E => χ (p, v)
  /-- Its gradient in the base point varies slowly. -/
  lipschitz_gradBase : ∀ p, LipschitzWith (1 / 100) fun v : E × E => gradBase χ (p, v)
  /-- Its gradient in the displacement varies slowly. -/
  lipschitz_gradFib : ∀ p, LipschitzWith (1 / 100) fun v : E × E => gradFib χ (p, v)

/-- The relation of the conormal of the hypersurface `‖z - x‖ ^ 2 = 1 + χ (p, x, z - x)`: with
`ρ` the difference of the two sides, `ξ = -a ∇ₓρ` and `ζ = a ∇_zρ` for a positive `a`. -/
def Transforms (χ : P × E × E → ℝ) (p : P) (v v' : E × E) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ‖v'.1 - v.1‖ ^ 2 = 1 + χ (p, v.1, v'.1 - v.1) ∧
    v.2 = a • ((2 : ℝ) • (v'.1 - v.1) + gradBase χ (p, v.1, v'.1 - v.1) -
      gradFib χ (p, v.1, v'.1 - v.1)) ∧
    v'.2 = a • ((2 : ℝ) • (v'.1 - v.1) - gradFib χ (p, v.1, v'.1 - v.1))

/-- The differential of the equation of the hypersurface, in the terms of `Transforms`. -/
theorem hasFDerivAt_equation {χ : P × E × E → ℝ} {q : P × E × E}
    (hχ : DifferentiableAt ℝ χ (q.1, q.2.1, q.2.2 - q.2.1)) :
    ∃ D : P × E × E →L[ℝ] ℝ,
      HasFDerivAt (fun q : P × E × E => ‖q.2.2 - q.2.1‖ ^ 2 - 1 - χ (q.1, q.2.1, q.2.2 - q.2.1))
        D q ∧
      ∀ (dp : P) (dx dz : E), D (dp, dx, dz) =
        -timeDeriv χ (q.1, q.2.1, q.2.2 - q.2.1) dp -
          ⟪(2 : ℝ) • (q.2.2 - q.2.1) + gradBase χ (q.1, q.2.1, q.2.2 - q.2.1) -
            gradFib χ (q.1, q.2.1, q.2.2 - q.2.1), dx⟫ +
          ⟪(2 : ℝ) • (q.2.2 - q.2.1) - gradFib χ (q.1, q.2.1, q.2.2 - q.2.1), dz⟫ := by
  set d : P × E × E →L[ℝ] E :=
    (ContinuousLinearMap.snd ℝ E E).comp (.snd ℝ P (E × E)) -
      (ContinuousLinearMap.fst ℝ E E).comp (.snd ℝ P (E × E))
  set g : P × E × E →L[ℝ] P × E × E :=
    (ContinuousLinearMap.fst ℝ P (E × E)).prod
      (((ContinuousLinearMap.fst ℝ E E).comp (.snd ℝ P (E × E))).prod d)
  have hd : HasFDerivAt (fun q : P × E × E => q.2.2 - q.2.1) d q := d.hasFDerivAt
  have hg : HasFDerivAt (fun q : P × E × E => (q.1, q.2.1, q.2.2 - q.2.1)) g q := g.hasFDerivAt
  refine ⟨_, (hd.norm_sq.sub_const 1).sub (hχ.hasFDerivAt.comp q hg), fun dp dx dz => ?_⟩
  have e1 : d (dp, dx, dz) = dz - dx := by simp [d]
  have e2 : g (dp, dx, dz) = (dp, dx, dz - dx) := by simp [g, d]
  simp only [FunLike.coe_sub, Pi.sub_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply, e1, e2,
    innerSL_apply_apply, fderiv_eq_timeDeriv_add, inner_sub_left, inner_add_left,
    inner_sub_right, real_inner_smul_left]
  ring

namespace IsSmallProfile

variable {χ : P × E × E → ℝ} (h : IsSmallProfile χ)
include h

/-- A small profile is differentiable. -/
theorem differentiable : Differentiable ℝ χ := h.smooth.differentiable (by simp)

/-- The differential in the point is small. -/
theorem abs_fderiv_snd_le (q : P × E × E) (v : E × E) :
    |fderiv ℝ χ q (0, v)| ≤ 1 / 100 * ‖v‖ := by
  have h1 : HasFDerivAt (fun v : E × E => χ (q.1, v))
      ((fderiv ℝ χ q).comp (ContinuousLinearMap.inr ℝ P (E × E))) q.2 :=
    (h.differentiable q).hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)
  have h2 := norm_fderiv_le_of_lipschitz ℝ (h.lipschitz q.1) (x₀ := q.2)
  rw [h1.fderiv] at h2
  have h3 := ((fderiv ℝ χ q).comp (ContinuousLinearMap.inr ℝ P (E × E))).le_of_opNorm_le h2 v
  simpa using h3

/-- The gradient in the base point is small. -/
theorem norm_gradBase_le (q : P × E × E) : ‖gradBase χ q‖ ≤ 1 / 100 := by
  have h1 := h.abs_fderiv_snd_le q (gradBase χ q, 0)
  rw [← inner_gradBase, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), Prod.norm_def,
    norm_zero, max_eq_left (norm_nonneg _)] at h1
  by_contra h2
  nlinarith [norm_nonneg (gradBase χ q)]

/-- The gradient in the displacement is small. -/
theorem norm_gradFib_le (q : P × E × E) : ‖gradFib χ q‖ ≤ 1 / 100 := by
  have h1 := h.abs_fderiv_snd_le q (0, gradFib χ q)
  rw [← inner_gradFib, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), Prod.norm_def,
    norm_zero, max_eq_right (norm_nonneg _)] at h1
  by_contra h2
  nlinarith [norm_nonneg (gradFib χ q)]

/-- The gradient in the base point is smooth. -/
theorem contDiff_gradBase : ContDiff ℝ ∞ (gradBase χ) :=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.comp
    ((h.smooth.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const)

/-- The gradient in the displacement is smooth. -/
theorem contDiff_gradFib : ContDiff ℝ ∞ (gradFib χ) :=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.comp
    ((h.smooth.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const)

/-- A displacement on the hypersurface has norm close to one. -/
theorem nine_tenths_le_norm {q : P × E × E} (hq : ‖q.2.2‖ ^ 2 = 1 + χ q) :
    9 / 10 ≤ ‖q.2.2‖ := by
  have := (_root_.abs_le.1 (h.abs_le q)).1
  nlinarith [norm_nonneg q.2.2]

/-- Both covectors of a transformed pair are non-zero. -/
theorem ne_zero_of_transforms {p : P} {v v' : E × E} (ht : Transforms χ p v v') :
    v.2 ≠ 0 ∧ v'.2 ≠ 0 := by
  obtain ⟨a, ha, hw, h1, h2⟩ := ht
  set w := v'.1 - v.1
  have hw' : 9 / 10 ≤ ‖w‖ := h.nine_tenths_le_norm (q := (p, v.1, w)) hw
  have hB := h.norm_gradBase_le (p, v.1, w)
  have hF := h.norm_gradFib_le (p, v.1, w)
  have hn : ‖(2 : ℝ) • w‖ = 2 * ‖w‖ := by rw [norm_smul]; norm_num
  constructor
  · rw [h1]
    refine smul_ne_zero ha.ne' (norm_pos_iff.1 ?_)
    have h3 := norm_sub_norm_le ((2 : ℝ) • w + gradBase χ (p, v.1, w)) (gradFib χ (p, v.1, w))
    have h4 := norm_sub_le_norm_add ((2 : ℝ) • w) (gradBase χ (p, v.1, w))
    linarith
  · rw [h2]
    refine smul_ne_zero ha.ne' (norm_pos_iff.1 ?_)
    have h3 := norm_sub_norm_le ((2 : ℝ) • w) (gradFib χ (p, v.1, w))
    linarith

end IsSmallProfile

end MicrolocalSheaf

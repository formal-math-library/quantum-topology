/-
Covectors of the two integral transforms of a small profile before the projection.
-/
import Canon.Lemmas.MicrolocalSheaf.Geometry.ConormalRelation

/-!
# Covectors on the space of displacements

The two transforms of a profile cut a pulled back covector along the hypersurface of the profile
and project along the displacement.  A covector so obtained, killing the displacements, pairs a
covector with its transform, and its parameter part differs by the covariable.

## Main statements

* `MicrolocalSheaf.IsSmallProfile.transforms_of_forward_covector`.
* `MicrolocalSheaf.IsSmallProfile.transforms_of_backward_covector`.
-/

open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace MicrolocalSheaf

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- The equation of the hypersurface in the coordinates `((x, p), w)`. -/
def profileEquation (χ : P × E × E → ℝ) (v : (E × P) × E) : ℝ :=
  ‖v.2‖ ^ 2 - 1 - χ (v.1.2, v.1.1, v.2)

variable [CompleteSpace E] {χ : P × E × E → ℝ}

namespace IsSmallProfile

variable (h : IsSmallProfile χ)
include h

/-- The equation is smooth. -/
theorem contDiff_profileEquation : ContDiff ℝ ∞ (profileEquation χ) :=
  ((contDiff_snd.norm_sq ℝ).sub contDiff_const).sub (h.smooth.comp
    ((contDiff_snd.comp contDiff_fst).prodMk ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)))

/-- The differential of the equation. -/
theorem fderiv_profileEquation (x : E) (p : P) (w : E) (dx : E) (dp : P) (dw : E) :
    fderiv ℝ (profileEquation χ) ((x, p), w) ((dx, dp), dw) =
      -timeDeriv χ (p, x, w) dp - ⟪gradBase χ (p, x, w), dx⟫ +
        ⟪(2 : ℝ) • w - gradFib χ (p, x, w), dw⟫ := by
  set L : (E × P) × E →L[ℝ] P × E × E :=
    ((ContinuousLinearMap.snd ℝ E P).comp (.fst ℝ (E × P) E)).prod
      (((ContinuousLinearMap.fst ℝ E P).comp (.fst ℝ (E × P) E)).prod (.snd ℝ (E × P) E))
  have h1 : HasFDerivAt (profileEquation χ)
      ((2 • (innerSL ℝ w)).comp (ContinuousLinearMap.snd ℝ (E × P) E) -
        (fderiv ℝ χ (p, x, w)).comp L) ((x, p), w) := by
    have h2 : HasFDerivAt (fun v : (E × P) × E => ‖v.2‖ ^ 2 - 1)
        ((2 • (innerSL ℝ w)).comp (ContinuousLinearMap.snd ℝ (E × P) E)) ((x, p), w) :=
      (show HasFDerivAt (fun v : (E × P) × E => ‖v.2‖ ^ 2) _ ((x, p), w) from
        hasFDerivAt_snd.norm_sq).sub_const (1 : ℝ)
    exact h2.sub (((h.differentiable (p, x, w)).hasFDerivAt).comp ((x, p), w) L.hasFDerivAt)
  rw [h1.fderiv]
  have e : L ((dx, dp), dw) = (dp, dx, dw) := by simp [L]
  simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply,
    e, fderiv_eq_timeDeriv_add, inner_sub_left, real_inner_smul_left]
  simp
  ring

/-- Along the displacement the differential of the equation does not vanish on the
hypersurface. -/
theorem exists_fderiv_profileEquation_ne_zero {v : (E × P) × E} (hv : profileEquation χ v = 0) :
    ∃ dw : E, fderiv ℝ (profileEquation χ) v (0, dw) ≠ 0 := by
  obtain ⟨⟨x, p⟩, w⟩ := v
  have hw : ‖w‖ ^ 2 = 1 + χ (p, x, w) := by
    simp only [profileEquation] at hv
    linarith
  have h9 := h.nine_tenths_le_norm (q := (p, x, w)) hw
  have hF := h.norm_gradFib_le (p, x, w)
  refine ⟨(2 : ℝ) • w - gradFib χ (p, x, w), ?_⟩
  rw [show ((0 : E × P), (2 : ℝ) • w - gradFib χ (p, x, w)) =
      (((0 : E), (0 : P)), (2 : ℝ) • w - gradFib χ (p, x, w)) from rfl,
    h.fderiv_profileEquation]
  simp only [map_zero, neg_zero, inner_zero_right, sub_zero, zero_add, real_inner_self_eq_norm_sq]
  have h1 := norm_sub_norm_le ((2 : ℝ) • w) (gradFib χ (p, x, w))
  rw [norm_smul, Real.norm_ofNat] at h1
  exact pow_ne_zero 2 (by linarith)

/-- The covector obtained by the forward cut: if a covector `(ξ, π)` at `(x, p)`, pulled back by
`(w, z, p) ↦ (z - w, p)`, plus a non-negative multiple of the differential of the equation, which
is zero off the hypersurface, kills the displacement, then the result is the transform. -/
theorem transforms_of_forward_covector {p : P} {x w ξ ζ : E} {π π' : P →L[ℝ] ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hρ : a = 0 ∨ profileEquation χ ((x, p), w) = 0) (hξ : ξ ≠ 0)
    (heq : ∀ (dw dz : E) (dp : P), ⟪ξ, dz - dw⟫ + π dp +
      a * fderiv ℝ (profileEquation χ) ((x, p), w) ((dz - dw, dp), dw) = ⟪ζ, dz⟫ + π' dp) :
    Transforms χ p (x, ξ) (x + w, ζ) ∧ π' = π + covariable χ (p, x, ξ) := by
  simp only [h.fderiv_profileEquation] at heq
  set B := gradBase χ (p, x, w)
  set F := gradFib χ (p, x, w)
  have hξ' : ξ = a • ((2 : ℝ) • w + B - F) := ext_inner_right ℝ fun b => by
    have := heq b 0 0
    simp only [zero_sub, inner_neg_right, map_zero, inner_zero_right, inner_sub_left,
      real_inner_smul_left] at this
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
    linarith
  have hapos : 0 < a := ha.lt_of_ne' fun h0 => hξ (by rw [hξ', h0, zero_smul])
  have hw : ‖w‖ ^ 2 = 1 + χ (p, x, w) := by
    have := hρ.resolve_left hapos.ne'
    simp only [profileEquation] at this
    linarith
  have hζ : ζ = a • ((2 : ℝ) • w - F) := ext_inner_right ℝ fun b => by
    have := heq 0 b 0
    simp only [sub_zero, map_zero, inner_zero_right, neg_zero] at this
    rw [hξ'] at this
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at this ⊢
    linarith
  obtain ⟨ht, hc⟩ := h.transforms_of_conormal hapos hw hξ' hζ
  refine ⟨ht, ContinuousLinearMap.ext fun dp => ?_⟩
  have := heq 0 0 dp
  simp only [sub_zero, inner_zero_right, zero_add, add_zero] at this
  rw [hc]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_neg, Pi.neg_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  linarith

/-- The covector obtained by the backward cut: if a covector `(ζ, π)` at `(x + w, p)`, pulled back
by `(w, x, p) ↦ (x + w, p)`, plus a non-positive multiple of the differential of the equation,
which is zero off the hypersurface, kills the displacement, then the result is transformed to
`(ζ, π)`. -/
theorem transforms_of_backward_covector {p : P} {x w ξ ζ : E} {π π' : P →L[ℝ] ℝ} {a : ℝ}
    (ha : a ≤ 0) (hρ : a = 0 ∨ profileEquation χ ((x, p), w) = 0) (hζ : ζ ≠ 0)
    (heq : ∀ (dw dx : E) (dp : P), ⟪ζ, dx + dw⟫ + π dp +
      a * fderiv ℝ (profileEquation χ) ((x, p), w) ((dx, dp), dw) = ⟪ξ, dx⟫ + π' dp) :
    Transforms χ p (x, ξ) (x + w, ζ) ∧ π' = π - covariable χ (p, x, ξ) := by
  simp only [h.fderiv_profileEquation] at heq
  set B := gradBase χ (p, x, w)
  set F := gradFib χ (p, x, w)
  have hζ' : ζ = (-a) • ((2 : ℝ) • w - F) := ext_inner_right ℝ fun b => by
    have := heq b 0 0
    simp only [zero_add, map_zero, inner_zero_right, inner_sub_left, real_inner_smul_left] at this
    simp only [inner_sub_left, real_inner_smul_left]
    linarith
  have hapos : 0 < -a := (neg_nonneg.2 ha).lt_of_ne' fun h0 => hζ (by rw [hζ', h0, zero_smul])
  have hw : ‖w‖ ^ 2 = 1 + χ (p, x, w) := by
    have := hρ.resolve_left (by linarith)
    simp only [profileEquation] at this
    linarith
  have hξ : ξ = (-a) • ((2 : ℝ) • w + B - F) := ext_inner_right ℝ fun b => by
    have := heq 0 b 0
    simp only [add_zero, map_zero, inner_zero_right, neg_zero] at this
    rw [hζ'] at this
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at this ⊢
    linarith
  obtain ⟨ht, hc⟩ := h.transforms_of_conormal hapos hw hξ hζ'
  refine ⟨ht, ContinuousLinearMap.ext fun dp => ?_⟩
  have := heq 0 0 dp
  simp only [add_zero, inner_zero_right, zero_add, sub_zero] at this
  rw [hc]
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_neg, Pi.neg_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  linarith

end IsSmallProfile

end MicrolocalSheaf

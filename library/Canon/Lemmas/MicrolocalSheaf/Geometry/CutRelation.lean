/-
The relation of covectors left by the two cuts of a profile.
-/
import Canon.Lemmas.MicrolocalSheaf.Geometry.CutCovectors

/-!
# The relation left by the cuts

A covector on base points and parameters that comes through the cut of a small profile from a
covector whose part along the base vanishes only with the covector itself is either zero or the
transform of a covector with non-zero part along the base.

## Main statements

* `MicrolocalSheaf.IsSmallProfile.forward_relation`, `MicrolocalSheaf.IsSmallProfile.backward_relation`.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace MicrolocalSheaf

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] {χ : P × E × E → ℝ}

namespace IsSmallProfile

variable (h : IsSmallProfile χ)
include h

/-- On the hypersurface the conormal has non-zero parts along both copies of the base. -/
theorem conormal_ne_zero {p : P} {x w : E} (hv : profileEquation χ ((x, p), w) = 0) :
    (2 : ℝ) • w + gradBase χ (p, x, w) - gradFib χ (p, x, w) ≠ 0 ∧
      (2 : ℝ) • w - gradFib χ (p, x, w) ≠ 0 := by
  have hw : ‖w‖ ^ 2 = 1 + χ (p, x, w) := by
    simp only [profileEquation] at hv
    linarith
  have := h.ne_zero_of_transforms (p := p)
    (v := (x, (1 : ℝ) • ((2 : ℝ) • w + gradBase χ (p, x, w) - gradFib χ (p, x, w))))
    (v' := (x + w, (1 : ℝ) • ((2 : ℝ) • w - gradFib χ (p, x, w))))
    (h.transforms_of_conormal one_pos hw rfl rfl).1
  simpa using this

/-- The relation left by the forward cut. -/
theorem forward_relation {p : P} {x w ξ ζ : E} {π π' : P →L[ℝ] ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hρ : a = 0 ∨ profileEquation χ ((x, p), w) = 0) (hadm : ξ = 0 → π = 0)
    (heq : ∀ (dw dz : E) (dp : P), ⟪ξ, dz - dw⟫ + π dp +
      a * fderiv ℝ (profileEquation χ) ((x, p), w) ((dz - dw, dp), dw) = ⟪ζ, dz⟫ + π' dp) :
    ζ = 0 ∧ π' = 0 ∨
      ξ ≠ 0 ∧ (x + w, ζ) = forward χ (p, x, ξ) ∧ π' = π + covariable χ (p, x, ξ) := by
  by_cases hξ : ξ = 0
  · subst hξ
    obtain rfl := hadm rfl
    have ha0 : a = 0 := by
      by_contra hne
      have hv := hρ.resolve_left hne
      obtain ⟨hN, -⟩ := h.conormal_ne_zero hv
      have h1 := heq ((2 : ℝ) • w + gradBase χ (p, x, w) - gradFib χ (p, x, w)) 0 0
      simp only [inner_zero_left, inner_zero_right, zero_sub, h.fderiv_profileEquation, map_zero,
        zero_add, inner_neg_right, neg_zero] at h1
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact hne h2
      · refine hN (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
        simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at h2 ⊢
        linarith
    refine Or.inl ⟨ext_inner_right ℝ fun b => ?_, ContinuousLinearMap.ext fun dp => ?_⟩
    · have h1 := heq 0 b 0
      simpa [ha0] using h1.symm
    · have h1 := heq 0 0 dp
      simpa [ha0] using h1.symm
  · obtain ⟨ht, hc⟩ := h.transforms_of_forward_covector ha hρ hξ heq
    exact Or.inr ⟨hξ, (h.transforms_iff_forward hξ).1 ht, hc⟩

/-- The relation left by the backward cut. -/
theorem backward_relation {p : P} {x w ξ ζ : E} {π π' : P →L[ℝ] ℝ} {a : ℝ}
    (ha : a ≤ 0) (hρ : a = 0 ∨ profileEquation χ ((x, p), w) = 0) (hadm : ζ = 0 → π = 0)
    (heq : ∀ (dw dx : E) (dp : P), ⟪ζ, dx + dw⟫ + π dp +
      a * fderiv ℝ (profileEquation χ) ((x, p), w) ((dx, dp), dw) = ⟪ξ, dx⟫ + π' dp) :
    ξ = 0 ∧ π' = 0 ∨
      ξ ≠ 0 ∧ (x + w, ζ) = forward χ (p, x, ξ) ∧ π' = π - covariable χ (p, x, ξ) := by
  by_cases hζ : ζ = 0
  · subst hζ
    obtain rfl := hadm rfl
    have ha0 : a = 0 := by
      by_contra hne
      have hv := hρ.resolve_left hne
      obtain ⟨-, hN⟩ := h.conormal_ne_zero hv
      have h1 := heq ((2 : ℝ) • w - gradFib χ (p, x, w)) 0 0
      simp only [inner_zero_left, inner_zero_right, h.fderiv_profileEquation, map_zero, zero_add, neg_zero, sub_zero] at h1
      exact hN (inner_self_eq_zero (𝕜 := ℝ).1 ((mul_eq_zero.1 h1).resolve_left hne))
    refine Or.inl ⟨ext_inner_right ℝ fun b => ?_, ContinuousLinearMap.ext fun dp => ?_⟩
    · have h1 := heq 0 b 0
      simpa [ha0] using h1.symm
    · have h1 := heq 0 0 dp
      simpa [ha0] using h1.symm
  · obtain ⟨ht, hc⟩ := h.transforms_of_backward_covector ha hρ hζ heq
    have hξ : ξ ≠ 0 := (h.ne_zero_of_transforms ht).1
    exact Or.inr ⟨hξ, (h.transforms_iff_forward hξ).1 ht, hc⟩

end IsSmallProfile

end MicrolocalSheaf

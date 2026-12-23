/-
Translations of the time of solutions with a large perturbation.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Subsequences
import Canon.Lemmas.SeibergWitten.LargeField.WindingForm

/-!
# Translations of the time

The equations do not depend on the time.

## Main results

* `SeibergWitten.LargeField.IsPath.comp_add_const`: translated solutions.
* `SeibergWitten.LargeField.IsWindingForm.comp_raise`: the two-forms of their zeros.
-/

open scoped ContDiff Manifold Quaternion
open Set Manifold FurtherProofs.MonopoleKnot EmbeddedContact

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ} {r : ℝ}
  {z : ℝ → MonopoleFloer.Field Y}

/-- **Translated solutions** are solutions. -/
theorem IsPath.comp_add_const (h : IsPath he u v b r z) (a : ℝ) :
    IsPath he u v b r fun t => z (t + a) where
  smooth := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        fun p : ℝ × Y => (p.1 + a, p.2) :=
      (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd
    exact ⟨h.smooth.1.comp h1, h.smooth.2.comp h1⟩
  deriv_form t y k :=
    (deriv_comp_add_const (fun s => (z s).1 y k) a t).trans (h.deriv_form (t + a) y k)
  deriv_spinor t y :=
    (deriv_comp_add_const (fun s => (z s).2 y) a t).trans (h.deriv_spinor (t + a) y)

/-- The gradient of a translated path. -/
theorem gradientNorm_comp_add_const (a : ℝ → Y → Fin 3 → ℝ) (f : ℝ → Y → ℍ[ℝ]) (c t : ℝ) (y : Y) :
    gradientNorm he u (fun t => a (t + c)) (fun t => f (t + c)) t y =
      gradientNorm he u a f (t + c) y := by
  have h (i : Option (Fin 3)) :
      pathDeriv e i (fun t => f (t + c)) t y = pathDeriv e i f (t + c) y := by
    cases i with
    | none => exact deriv_comp_add_const (fun s => f s y) c t
    | some i => rfl
  simp only [gradientNorm, covariantPath, h]

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The differential of translated coordinates. -/
theorem boxDeriv_raise (Φ : ℂ × ℂ → ℝ × Y) (a : ℝ) (p : ℂ × ℂ) :
    boxDeriv (fun p => raise a (Φ p)) p = boxDeriv Φ p :=
  congrArg (fun L : ℂ × ℂ →L[ℝ] ℝ => L.prod
    (show ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 3) (fun q => (Φ q).2) p))
    (fderiv_add_const a)

set_option backward.isDefEq.respectTransparency false in
/-- **The form of the zeros** of a translated path. -/
theorem IsWindingForm.comp_raise {τ : ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
    (h : IsWindingForm he u v z τ) (a : ℝ) :
    IsWindingForm he u v (fun t => z (t + a)) fun p => τ (raise a p) := by
  intro Φ q W hW hΦ hq hq1 p hp
  have h0 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × Y => (p.1 + a, p.2) :=
    (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd
  have h1 := h (fun p => raise a (Φ p)) q W hW (h0.comp_contMDiffOn hΦ) hq hq1 p hp
  have h2 : lineConnection he u (fun t => (z t).1) (fun p => raise a (Φ p)) q =
      lineConnection he u (fun t => (z (t + a)).1) Φ q := by
    funext p
    simp only [lineConnection, boxDeriv_raise]
    rfl
  rw [h2, boxForm, boxDeriv_raise] at h1
  exact h1

end SeibergWitten.LargeField

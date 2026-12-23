/-
Maps of the tube about the long orbit of an ellipsoid.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Maps between the tubes of ellipsoids

The lines of an ellipsoid near its long orbit, of length `T`, fill the product of a disc and the real
line. The points `(q, t)` and `(e ^ (-2 π i T) q, t + T)` are the same. The contact form is `dt + im
(q̄ dq) / 8 π`, for every `T`.

## Main definitions

* `SeibergWitten.HeegaardPlug.flatForm`: the contact form.
* `SeibergWitten.HeegaardPlug.stillBox`: the box in which nothing moves.
* `SeibergWitten.HeegaardPlug.IsTorusMap`: diffeomorphisms of the tubes of two ellipsoids.
-/

open Complex Manifold Metric Set
open scoped ComplexConjugate ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The one-form `dt + im (q̄ dq) / 8 π` on the product of the plane and the line. -/
def flatForm (p : ℂ × ℝ) : TangentSpace 𝓘(ℝ, ℂ × ℝ) p [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℂ × ℝ) ℝ 0 (ContinuousLinearMap.snd ℝ ℂ ℝ +
    (8 * π)⁻¹ • (imCLM ∘L (ContinuousLinearMap.mul ℝ ℂ (conj p.1)) ∘L .fst ℝ ℂ ℝ))

theorem flatForm_apply (p v : ℂ × ℝ) : flatForm p ![v] = v.2 + (conj p.1 * v.1).im / (8 * π) := by
  change v.2 + (8 * π)⁻¹ * (conj p.1 * v.1).im = _
  ring

theorem isSmoothForm_flatForm : IsSmoothForm 𝓘(ℝ, ℂ × ℝ) flatForm := by
  refine (isSmoothForm_self_iff (E := ℂ × ℝ) _).2 ?_
  have h : ContDiff ℝ ∞ fun p : ℂ × ℝ => ContinuousLinearMap.snd ℝ ℂ ℝ +
      (8 * π)⁻¹ • (imCLM ∘L (ContinuousLinearMap.mul ℝ ℂ (conj p.1)) ∘L .fst ℝ ℂ ℝ) := by
    have h1 : ContDiff ℝ ∞ fun p : ℂ × ℝ => ContinuousLinearMap.mul ℝ ℂ (conj p.1) :=
      (ContinuousLinearMap.mul ℝ ℂ).contDiff.comp (conjCLE.contDiff.comp contDiff_fst)
    fun_prop
  exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ × ℝ) (F := ℝ)
    (0 : Fin 1)).contDiff.comp h

theorem pullback_flatForm_apply (g : ℂ × ℝ → ℂ × ℝ) (p v : ℂ × ℝ) :
    pullback 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) g flatForm p ![v] = flatForm (g p) ![fderiv ℝ g p v] := by
  rw [pullback_apply, mfderiv_eq_fderiv]
  congr 1
  funext i
  fin_cases i
  rfl

/-- The box about the line of `1 / 2` in which nothing moves. -/
def stillBox : Set (ℂ × ℝ) := ball (1 / 2) (3 / 10) ×ˢ Ioo (-(3 / 2)) (9 / 2)

/-- The map `g` is a map from the tube of the ellipsoid of `T` to that of `T'`. Near the border it is
the identity of the three-sphere. -/
structure IsTorusMap (T T' : ℝ) (g : ℂ × ℝ → ℂ × ℝ) : Prop where
  map_translate (p : ℂ × ℝ) : g (exp (-(2 * π * T * I)) * p.1, p.2 + T) =
    (exp (-(2 * π * T' * I)) * (g p).1, (g p).2 + T')
  apply_of_le (p : ℂ × ℝ) (hp : 9 / 10 ≤ ‖p.1‖) :
    g p = (exp (-(2 * π * (T' / T - 1) * p.2 * I)) * p.1, T' / T * p.2)

namespace IsTorusMap

variable {T T' T'' : ℝ}

private theorem norm_exp_mul (t : ℝ) (q : ℂ) : ‖exp (-(t * I)) * q‖ = ‖q‖ := by
  have h := norm_exp_ofReal_mul_I (-t)
  push_cast at h
  rw [← neg_mul, norm_mul, h, one_mul]

theorem comp {g g' : ℂ × ℝ → ℂ × ℝ} (hT : T ≠ 0) (hT' : T' ≠ 0) (hg : IsTorusMap T T' g)
    (hg' : IsTorusMap T' T'' g') : IsTorusMap T T'' (g' ∘ g) where
  map_translate p := by
    rw [Function.comp_apply, hg.map_translate, hg'.map_translate]
    rfl
  apply_of_le p hp := by
    have h1 := norm_exp_mul (2 * π * (T' / T - 1) * p.2) p.1
    push_cast at h1
    rw [Function.comp_apply, hg.apply_of_le p hp, hg'.apply_of_le _ (hp.trans_eq h1.symm)]
    have h2 : (T' : ℂ) ≠ 0 := ofReal_ne_zero.2 hT'
    have h3 : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT
    ext
    · simp only
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      field_simp
      ring
    · simp only
      field_simp

variable {g : (ℂ × ℝ) ≃ₘ⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℂ × ℝ)⟯ (ℂ × ℝ)}

theorem symm (hT : T ≠ 0) (hT' : T' ≠ 0) (hg : IsTorusMap T T' g) : IsTorusMap T' T g.symm where
  map_translate p := by
    have h := hg.map_translate (g.symm p)
    rw [g.apply_symm_apply] at h
    rw [← h, g.symm_apply_apply]
  apply_of_le p hp := by
    have h1 := norm_exp_mul (2 * π * (T / T' - 1) * p.2) p.1
    push_cast at h1
    have h2 : (T' : ℂ) ≠ 0 := ofReal_ne_zero.2 hT'
    have h3 : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT
    rw [← g.symm_apply_apply (exp (-(2 * π * (T / T' - 1) * p.2 * I)) * p.1, T / T' * p.2),
      hg.apply_of_le _ (hp.trans_eq h1.symm)]
    congr 1
    ext
    · simp only
      rw [← mul_assoc, ← Complex.exp_add]
      nth_rewrite 1 [← one_mul p.1]
      congr 1
      refine Complex.exp_zero.symm.trans (congrArg exp ?_)
      push_cast
      field_simp
      ring
    · simp only
      field_simp

/-- The map preserves the tube of radius one. -/
theorem norm_lt_one (hT : T ≠ 0) (hT' : T' ≠ 0) (hg : IsTorusMap T T' g) {p : ℂ × ℝ}
    (hp : ‖p.1‖ < 1) : ‖(g p).1‖ < 1 := by
  by_contra! h
  have h1 := (hg.symm hT hT').apply_of_le (g p) (by linarith)
  rw [g.symm_apply_apply] at h1
  have h2 := norm_exp_mul (2 * π * (T / T' - 1) * (g p).2) (g p).1
  push_cast at h2
  rw [h1, h2] at hp
  linarith

end IsTorusMap

end SeibergWitten.HeegaardPlug

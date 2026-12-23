/-
Solutions of the Seiberg-Witten equations that are near a flat ray at a fixed scale.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.AlongRay
import Canon.Lemmas.SeibergWitten.FlatRay.FromFirstScale

/-!
# From a fixed scale to all points of a flat ray

If the zeros of a solution are near a flat ray at a fixed scale, at all times, then at a quarter of
the scale the solution is near the ray at each of its points.

## Main result

* `SeibergWitten.FlatRay.exists_isAlongRay`
-/

open Complex Metric

noncomputable section

namespace SeibergWitten.FlatRay

/-- **Solutions near a ray at a fixed scale** are near it at all its points. -/
theorem exists_isAlongRay : ∃ D₀ δ : ℝ, 0 < D₀ ∧ 0 < δ ∧ ∀ L D k₁ : ℝ, 12 ≤ L → 0 < k₁ →
    ∃ η K : ℝ, 0 < η ∧ ∀ {κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}, K ≤ κ →
      IsFlatProfile δ L k → (∀ t, 1 ≤ |t| → |t| < L → k₁ ≤ |k t|) →
      (∀ s : ℝ, IsNearRay D η L κ k (zoomForm s 1 A) (zoomSection s 1 α) (zoomSection s 1 β)) →
        IsAlongRay D₀ (L - 1) (κ / 64) {b | |b.im| ≤ 1} (zoomProfile 0 (1 / 4) k)
          (zoomForm 0 (1 / 4) A) (zoomSection 0 (1 / 4) α) (zoomSection 0 (1 / 4) β) := by
  obtain ⟨D₀, δ, hD₀, hδ, h1⟩ := exists_isRaySolution_of_isNearRay
  refine ⟨D₀, δ, hD₀, hδ, fun L D k₁ hL hk₁ => ?_⟩
  obtain ⟨η, K, hη, -, h1⟩ := h1 L D k₁ hL hk₁
  refine ⟨η, K, hη, fun {κ k α β A} hκ hk hk1 h b hb => ?_⟩
  -- the solution at the time `b.re / 4`
  have hA (s : ℝ) : zoomForm s 1 (zoomForm (b.re / 4 : ℝ) 1 A) =
      zoomForm (b.re / 4 + s : ℝ) 1 A := funext fun p => by
    simp [zoomForm, ← add_assoc]
  have hs (s : ℝ) (f : ℂ × ℂ → ℂ) : zoomSection s 1 (zoomSection (b.re / 4 : ℝ) 1 f) =
      zoomSection (b.re / 4 + s : ℝ) 1 f := funext fun p => by
    simp [zoomSection, ← add_assoc]
  have h2 := (h1 (α := zoomSection (b.re / 4 : ℝ) 1 α) (β := zoomSection (b.re / 4 : ℝ) 1 β)
    (A := zoomForm (b.re / 4 : ℝ) 1 A) hκ hk hk1 fun s => by
      rw [hA, hs, hs]
      exact h _).zoom_one (L' := L - 1) (b := b.im * I) (by
        have h3 : |b.im| ≤ 1 := hb
        simp only [norm_mul, norm_real, Real.norm_eq_abs, norm_I, mul_one]
        linarith)
  have hp (p : ℂ × ℂ) : (((b.re / 4 : ℝ) : ℂ), (0 : ℂ)) + (1 / 4 : ℝ) • ((b.im * I, 0) + p) =
      (1 / 4 : ℝ) • ((b, 0) + p) := by
    refine Prod.ext ?_ (by simp)
    nth_rw 3 [← re_add_im b]
    simp only [Prod.fst_add, Prod.smul_fst, real_smul]
    push_cast
    ring
  have hA' : zoomForm (b.im * I) 1 (zoomForm 0 (1 / 4) (zoomForm (b.re / 4 : ℝ) 1 A)) =
      zoomForm b 1 (zoomForm 0 (1 / 4) A) := funext fun p => by
    simp only [zoomForm, one_smul, Prod.mk_zero_zero, zero_add, hp]
  have hs' (f : ℂ × ℂ → ℂ) : zoomSection (b.im * I) 1 (zoomSection 0 (1 / 4)
      (zoomSection (b.re / 4 : ℝ) 1 f)) = zoomSection b 1 (zoomSection 0 (1 / 4) f) :=
    funext fun p => by
      simp only [zoomSection, one_smul, Prod.mk_zero_zero, zero_add, hp, Real.sqrt_one, inv_one,
        ofReal_one, one_mul]
  have him : (b.im * I : ℂ).im = b.im := by simp
  rwa [hA', hs', hs', him] at h2

end SeibergWitten.FlatRay

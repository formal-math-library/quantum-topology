import Canon.Lemmas.TorusBundle.SolCoordinates
import Canon.Manifold3.SolGeometry

/-!
# Hyperbolic torus bundles carry Sol geometry

The deck maps of the covering of `TorusBundle.exists_solCovering` keep the metric
`e^{-2t} dx² + e^{2t} dy² + dt²`.

## Main results

* `Manifold3.hasSolGeometry_torusBundle`: a hyperbolic torus bundle carries Sol geometry.
-/

open Real
open scoped ContDiff MatrixGroups

noncomputable section

namespace Manifold3

/-- A left translation of Sol followed by a sign change of both plane coordinates keeps the
metric. -/
theorem isSolIsometry_signedTranslation (a b c : ℝ) {σ : ℝ} (hσ : σ * σ = 1) :
    IsSolIsometry fun z : ℝ × ℝ × ℝ =>
      (a + σ * exp c * z.1, b + σ * exp (-c) * z.2.1, c + z.2.2) := by
  have hσ0 : σ ≠ 0 := left_ne_zero_of_mul_eq_one hσ
  let L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
    ((σ * exp c) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((σ * exp (-c)) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
  have hL : (fun z : ℝ × ℝ × ℝ => (a + σ * exp c * z.1, b + σ * exp (-c) * z.2.1, c + z.2.2)) =
      fun z => (a, b, c) + L z := by
    funext z
    simp [L]
  refine ⟨?_, ⟨fun u w h => ?_, fun w => ?_⟩, fun p v => ?_⟩
  · rw [hL]
    exact contDiff_const.add L.contDiff
  · simp only [Prod.mk.injEq, add_right_inj] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact Prod.ext (mul_left_cancel₀ (mul_ne_zero hσ0 (exp_pos _).ne') h1)
      (Prod.ext (mul_left_cancel₀ (mul_ne_zero hσ0 (exp_pos _).ne') h2) h3)
  · refine ⟨(σ * exp (-c) * (w.1 - a), σ * exp c * (w.2.1 - b), w.2.2 - c), ?_⟩
    have he : exp c * exp (-c) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    refine Prod.ext ?_ (Prod.ext ?_ (by simp)) <;> dsimp only
    · linear_combination (σ * σ * (w.1 - a)) * he + (w.1 - a) * hσ
    · linear_combination (σ * σ * (w.2.1 - b)) * he + (w.2.1 - b) * hσ
  · have hd : HasFDerivAt (fun z : ℝ × ℝ × ℝ =>
        (a + σ * exp c * z.1, b + σ * exp (-c) * z.2.1, c + z.2.2)) L p := by
      rw [hL]
      exact L.hasFDerivAt.const_add _
    have hvert : ∀ k : ℝ, exp (k * (c + p.2.2)) = exp (k * c) * exp (k * p.2.2) := fun k => by
      rw [← exp_add, mul_add]
    rw [hd.fderiv]
    simp only [solNormSq, L, ContinuousLinearMap.prod_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', hvert]
    have h1 : exp (-2 * c) * (σ * exp c) ^ 2 = 1 := by
      rw [mul_pow, sq σ, hσ, one_mul, ← exp_nat_mul, ← exp_add]
      simp [neg_mul]
    have h2 : exp (2 * c) * (σ * exp (-c)) ^ 2 = 1 := by
      rw [mul_pow, sq σ, hσ, one_mul, ← exp_nat_mul, ← exp_add]
      simp
    linear_combination exp (-2 * p.2.2) * v.1 ^ 2 * h1 + exp (2 * p.2.2) * v.2.1 ^ 2 * h2

/-- **A hyperbolic torus bundle carries Sol geometry.** -/
theorem hasSolGeometry_torusBundle {A : SL(2, ℤ)}
    (hA : 2 < |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ)|) :
    HasSolGeometry (TorusBundle A) := by
  obtain ⟨p, hp, hs, hfib⟩ := _root_.TorusBundle.exists_solCovering hA
  refine ⟨p, hp, hs, fun u w h => ?_⟩
  obtain ⟨a, b, c, σ, hσ, hw, hz⟩ := hfib u w h
  exact ⟨_, isSolIsometry_signedTranslation a b c hσ, funext hz, hw.symm⟩

end Manifold3

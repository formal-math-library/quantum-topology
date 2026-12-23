/-
The oscillation of a function with bounded differential.
-/
import Canon.Lemmas.Riemannian.LipschitzComplete
import Canon.Lemmas.Riemannian.Surgery.Existence.SpatialControl

/-!
# Oscillation of a function with bounded differential

* `Riemannian.Global.abs_sub_le_mul_of_gradInner_le`: `|df| ≤ L` gives `|f x - f y| ≤ L D` for
  points at distance at most `D`.
-/

open scoped Manifold ContDiff
open Bundle Set

set_option maxSynthPendingDepth 3

namespace Riemannian.Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- A bound of the differential bounds the oscillation over a distance. -/
theorem abs_sub_le_mul_of_gradInner_le {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) 1 f) {L D : ℝ}
    (hL : 0 < L) (hD : 0 ≤ D) (hgrad : ∀ z, gradInner g f f z ≤ L ^ 2) {x y : M}
    (hxy : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 n) x y ≤ ENNReal.ofReal D) :
    |f x - f y| ≤ L * D := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have hb : ∀ (z : M) (v : TangentSpace (𝓡 n) z),
      ENNReal.ofReal (@abs ℝ _ _ (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (L⁻¹ • f) z v)) ≤ ‖v‖ₑ := fun z v => by
    rw [enorm_tangentSpace_eq g, const_smul_mfderiv ((hf z).mdifferentiableAt one_ne_zero)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 : ∀ a : ℝ, |a| ≤ L * √(g.inner z v v) → |L⁻¹ * a| ≤ √(g.inner z v v) := fun a ha => by
      rw [abs_mul, abs_of_pos (inv_pos.2 hL), inv_mul_le_iff₀ hL]
      exact ha
    refine h0 _ ((abs_mfderiv_le g ((hf z).mdifferentiableAt one_ne_zero) v).trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    exact (Real.sqrt_le_sqrt (hgrad z)).trans_eq (Real.sqrt_sq hL.le)
  have h := (ENNReal.ofReal_le_ofReal_iff hD).1
    ((ofReal_abs_sub_le_riemannianEDist_of_mfderiv ((contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := L⁻¹)).smul hf :
        ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) 1 (L⁻¹ • f)) hb x y).trans hxy)
  change |L⁻¹ * f x - L⁻¹ * f y| ≤ D at h
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hL), inv_mul_le_iff₀ hL] at h
  exact h

end Riemannian.Global

/-
Precompactness of pointed three-dimensional kappa solutions.
-/
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Compactness.RadiusBound
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Precompactness

/-!
# Precompactness

The scalar curvature at bounded distance, measured at the scale of its value at the centre, is
bounded by a function of the distance alone, so pointed solutions with scalar curvature one at
the base points have limit flows. When such limit flows have bounded curvature they are kappa
solutions, so the solutions are precompact.

* `Riemannian.KappaSolutions.hasPrecompactness_of_scal_le`.
-/

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace Riemannian

namespace KappaSolutions

/-- **Precompactness of kappa solutions** from boundedness of the curvature of ancient
limits. -/
theorem hasPrecompactness_of_scal_le {κ : ℝ}
    (hbound : ∀ (H : Type) [TopologicalSpace H] [T2Space H] [ConnectedSpace H]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) H] [IsManifold (𝓡 3) ∞ H] [MeasurableSpace H]
      [BorelSpace H] (h : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : H => TangentSpace (𝓡 3) x)), IsRicciFlowOn h (Iic 0) →
      (∀ t ≤ 0, IsComplete (h t)) → (∀ t ≤ 0, HasNonnegSectionalCurvature (h t)) →
      (∀ t ≤ 0, ∀ y, Global.scal (h t) y ≤ Global.scal (h 0) y) →
      (∀ t ≤ 0, ∀ (x : H) (r : ℝ), 0 < r →
        (∀ y ∈ ball (h t) x r, curvatureNorm (h t) y ≤ (r ^ 2)⁻¹) →
        ENNReal.ofReal (κ * r ^ 3) ≤ Riemannian.volumeMeasure (h t) (ball (h t) x r)) →
      ∃ B, ∀ y, Global.scal (h 0) y ≤ B) :
    HasPrecompactness.{u} κ := by
  intro M _ _ _ _ _ _ _ g x hsol _ h1
  obtain ⟨Φ, hΦ⟩ := exists_scal_le_mul_of_mem_ball.{u} (κ := κ)
  obtain ⟨φ, H, iH, iCo, iP, iC, iM, iMe, iB, h, p, F, hφ, hd, hflow, hprop, hlim⟩ :=
    IsKappaSolution.exists_limitFlow (hsol 0).kappa_pos M g x hsol fun m =>
      ⟨Φ (m + 1), Eventually.of_forall fun i y hy => by
        have h := hΦ (M i) (g i) (hsol i) 0 le_rfl (x i) y (m + 1)
        rw [h1, Real.sqrt_one, div_one, mul_one] at h
        exact h (lt_of_lt_of_le hy
          (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)))⟩
  obtain ⟨B, hB⟩ := hbound H h hflow (fun t ht => (hprop t ht).1) (fun t ht => (hprop t ht).2.1)
    (fun t ht => (hprop t ht).2.2.1) (fun t ht => (hprop t ht).2.2.2)
  have hp : Global.scal (h 0) p = 1 := tendsto_nhds_unique ((hlim 0 le_rfl).tendsto_scal p)
    (tendsto_const_nhds.congr' ((hlim 0 le_rfl).base.mono fun i hi => by
      show 1 = Global.scal (g (φ i) 0) (F i p)
      rw [hi, h1]))
  exact ⟨φ, H, iH, iCo, iP, iC, iM, iMe, iB, h, p, F, hφ,
    IsKappaSolution.of_flow (hsol 0).kappa_pos hflow (fun t ht => (hprop t ht).1)
      (fun t ht => (hprop t ht).2.1) (fun t ht y => ((hprop t ht).2.2.1 y).trans (hB y))
      (x₀ := p) (hp ▸ one_pos) (fun t ht => (hprop t ht).2.2.2), hd, hlim 0 le_rfl⟩

end KappaSolutions

end Riemannian

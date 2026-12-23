import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Twist
import Canon.Lemmas.FurtherTheorems.AnnularNets.Cylinder

/-!
# Maps of the cylinder that lift to the plane

## Main results

* `Published5.StringNet.isSignedAffineSelectionAt_of_lift`: a map of the cylinder preserves the
  orientation if it lifts to a map of the plane that does.
* `Published5.StringNet.exists_shear`: affine maps of the plane that keep the abscissas.
-/

open Set Filter Topology
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets

namespace Published5.StringNet

/-- A map of the cylinder is piecewise linear and preserves the orientation if it lifts to a map of
the plane that is near every point one of finitely many affine maps of positive determinant. -/
theorem isSignedAffineSelectionAt_of_lift {φ : Cylinder → Cylinder} {F : ℂ → ℂ} (hF : Continuous F)
    (h : ∀ z, φ (proj z) = proj (F z))
    (hs : ∀ z, ∃ u ∈ 𝓝 z, ∃ A : Finset (ℂ →ᵃ[ℝ] ℂ), (∀ a ∈ A, 0 < LinearMap.det a.linear) ∧
      ∀ w ∈ u, ∃ a ∈ A, F w = a w) :
    ∀ e ∈ orientation.charts, ∀ e' ∈ orientation.charts, ∀ x ∈ e.source, φ x ∈ e'.source →
      PL.IsSignedAffineSelectionAt 1 e (e' ∘ φ) x := by
  classical
  intro e he e' he' x hx hx'
  have hp : ∀ p ∈ e.source, φ p = proj (F (e p)) := fun p hp => by
    rw [← h, (he p hp : proj (e p) = p)]
  obtain ⟨u, hu, A, hA, hs⟩ := hs (e x)
  obtain ⟨c, key⟩ : ∃ c, ∀ᶠ w in 𝓝 (F (e x)), e' (proj w) = translation c w :=
    ⟨_, chart_proj_eventually he' (hp x hx ▸ hx')⟩
  refine ⟨_, inter_mem (inter_mem (e.open_source.mem_nhds hx) (e.continuousAt hx hu))
    ((hF.continuousAt.comp (e.continuousAt hx)).eventually key),
    A.image fun a => (translation c).comp a, fun b hb => ?_, fun y ⟨⟨hy, hyu⟩, hy'⟩ => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    simpa [translation] using hA a ha
  · obtain ⟨a, ha, e⟩ := hs _ hyu
    refine ⟨_, Finset.mem_image_of_mem _ ha, ?_⟩
    rw [Function.comp_apply, hp y hy]
    exact Eq.trans hy' (congrArg (translation c) e)

/-- An affine map of the plane that keeps the abscissas. -/
theorem exists_shear (p q c : ℝ) : ∃ a : ℂ →ᵃ[ℝ] ℂ, LinearMap.det a.linear = p ∧
    ∀ z, a z = ⟨z.re, q * z.re + p * z.im + c⟩ := by
  refine ⟨(Complex.reLm.smulRight (⟨1, q⟩ : ℂ) + Complex.imLm.smulRight (⟨0, p⟩ : ℂ)).toAffineMap +
    AffineMap.const ℝ ℂ ⟨0, c⟩, ?_, fun z => ?_⟩
  · rw [det_eq_cross]
    simp [cross]
  · apply Complex.ext
    · simp
    · simp
      ring

end Published5.StringNet

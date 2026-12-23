/-
Gauge transformations with a harmonic one-form.
-/
import Canon.Lemmas.SeibergWitten.Invariance.ResidualGauge
import Canon.Published3.SeibergWitten.HarmonicGauge

/-!
# Harmonic gauge transformations

The residual gauge group of the proofs consists of functions to the circle, the official group of
smooth maps.  The one-form of a function of modulus one is the same.
-/

open scoped Manifold ContDiff
open Set Manifold

namespace Published3.Links.HarmonicGauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **The one-forms agree** for a function of modulus one. -/
theorem gaugeForm_eq {γ : M → ℂ} (hγ : ∀ x, ‖γ x‖ = 1) :
    _root_.SeibergWitten.gaugeForm e γ = SeibergWitten.gaugeForm e γ := by
  funext x i
  rw [_root_.SeibergWitten.gaugeForm, SeibergWitten.gaugeForm, Complex.inv_eq_conj (hγ x)]

/-- **The groups agree**: the functions in the residual gauge group are the harmonic gauge
transformations. -/
theorem residualGauge_eq [IsManifold I ∞ M] (he : IsLocalFrameOn I E ∞ e univ) :
    _root_.SeibergWitten.residualGauge he =
      (SeibergWitten.harmonicGauge he).map ContMDiffMap.coeFnMonoidHom := by
  have h : ∀ g : M → Circle, _root_.SeibergWitten.gaugeForm e (fun x => (g x : ℂ)) =
      SeibergWitten.gaugeForm e fun x => (g x : ℂ) := fun g => gaugeForm_eq fun x => (g x).norm_coe
  ext g
  constructor
  · rintro ⟨h1, h2⟩
    have hg : ContMDiff I (𝓡 1) ∞ g := by
      have := finrank_real_complex_fact'
      exact h1.codRestrict_sphere fun x => (g x).2
    rw [h g] at h2
    exact ⟨⟨g, hg⟩, h2, rfl⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨SeibergWitten.contMDiff_coe_circle γ, (h γ).symm ▸ hγ⟩

end Published3.Links.HarmonicGauge

/-
Gauge transformations with a logarithm on a Heegaard surface.
-/
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.DualLift
import Canon.Lemmas.MonopoleFloer.Levels.Datum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Exponentials
import Canon.Lemmas.SeibergWitten.HalfClassFibre.SmoothLift

/-!
# Gauge transformations with a logarithm

Gauge transformations with a logarithm keep the degree of a pair.  A logarithm on a Heegaard surface
suffices, as it extends over the handlebodies.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.HasDegree.gaugeField_exp`: exponentials.
* `FurtherProofs.MonopoleKnot.SliceDatum.HasDegree.gaugeField_of_heegaard`: the surface.
-/

open scoped ComplexConjugate ContDiff
open Manifold MonopoleFloer Set

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {x : MonopoleFloer.Field D.Slice} {k : ℤ}

/-- **Exponentials** of smooth functions keep the degree. -/
theorem HasDegree.gaugeField_exp (h : D.HasDegree x k) (hx : IsSmoothField x) {f : D.Slice → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) : D.HasDegree (MonopoleFloer.gaugeField D.isLocalFrameOn D.field
      (fun y => Complex.exp (f y * Complex.I)) x) k := by
  have hg : (fun y => Complex.exp (f y * Complex.I)) ∈ gaugeGroup D.Slice := by
    simpa only [one_mul] using exp_mem_gaugeGroup hf 1
  obtain ⟨l, hl, h1⟩ := h.gaugeField hx hg
  have h2 := functional_gaugeField_exp hx hf
  simp only [value] at h1
  have h3 : 2 * Real.pi ^ 2 * l = 2 * Real.pi ^ 2 * k := by linarith
  obtain rfl : l = k := by exact_mod_cast mul_left_cancel₀ (by positivity) h3
  exact hl

/-- **Gauge transformations with a logarithm** on the Heegaard surface keep the degree. -/
theorem HasDegree.gaugeField_of_heegaard (h : D.HasDegree x k) (hx : IsSmoothField x) {n : ℕ}
    {H₁ H₂ : Set D.Slice} (hH : Manifold3.IsHeegaardSplitting n H₁ H₂) {g : D.Slice → ℂ}
    (hg : g ∈ gaugeGroup D.Slice) {f : D.Slice → ℝ} (hf : ContinuousOn f (H₁ ∩ H₂))
    (hfg : ∀ p ∈ H₁ ∩ H₂, g p = Complex.exp (f p * Complex.I)) :
    D.HasDegree (MonopoleFloer.gaugeField D.isLocalFrameOn D.field g x) k := by
  obtain ⟨F, hF, hFg⟩ := FloerAnalysis.SpinAdmissible.exists_lift_of_isHeegaardSplitting hH
    hg.1.continuous hg.2 (hf.div_const (2 * Real.pi)) fun p hp => by
      rw [hfg p hp, Circle.coe_exp, mul_div_cancel₀ _ (by positivity)]
  obtain ⟨W, θ, -, hW, -, hθ⟩ := SeibergWitten.exists_smooth_log (I := 𝓡 3) isOpen_univ
    isClosed_univ (subset_univ _) (Q := g)
    (fun p _ => ⟨hg.1 p, by rw [Complex.normSq_eq_norm_sq, hg.2, one_pow]⟩)
    ⟨fun p => 2 * Real.pi * F p, by fun_prop⟩ fun p => by simp [hFg]
  rw [show g = _ from funext fun p => (hθ p (hW trivial)).2]
  exact h.gaugeField_exp hx fun p => (hθ p (hW trivial)).1

end FurtherProofs.MonopoleKnot.SliceDatum

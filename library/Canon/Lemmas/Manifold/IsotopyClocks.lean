/-
Composites of isotopies that run with different clocks.
-/
import Canon.Manifold.CompactIsotopy

/-!
# Isotopies with other clocks

Two compactly supported isotopies can be applied one after another, each with a clock of its own. An
isotopy may also begin at a later time.

## Main results

* `Manifold.IsCompactlySupportedIsotopy.trans`: two isotopies with their clocks.
* `Manifold.IsCompactlySupportedIsotopy.symm_trans`: an isotopy that begins at a later time.
-/

open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ψ φ : ℝ → M ≃ₘ⟮I, I⟯ M} {σ τ : ℝ → ℝ}

/-- A smooth family of diffeomorphisms with another clock. -/
private theorem contMDiff_clock (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => ψ p.1 p.2)
    (hσ : ContDiff ℝ ∞ σ) {f : ℝ × M → M} (hf : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ f) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => ψ (σ p.1) (f p) :=
  hψ.comp ((hσ.contMDiff.comp contMDiff_fst).prodMk hf)

/-- **Two isotopies, one after another**, each with its clock. -/
theorem IsCompactlySupportedIsotopy.trans (hψ : IsCompactlySupportedIsotopy I ψ)
    (hφ : IsCompactlySupportedIsotopy I φ) (hσ : ContDiff ℝ ∞ σ) (hτ : ContDiff ℝ ∞ τ)
    (hσ0 : σ 0 = 0) (hτ0 : τ 0 = 0) :
    IsCompactlySupportedIsotopy I fun s => (ψ (σ s)).trans (φ (τ s)) := by
  obtain ⟨h1, h2, K, hK, h3⟩ := hψ
  obtain ⟨h1', h2', K', hK', h3'⟩ := hφ
  refine ⟨contMDiff_clock h1' hτ (contMDiff_clock h1 hσ contMDiff_snd), ?_, K ∪ K', hK.union hK',
    fun t x hx => ?_⟩
  · change (ψ (σ 0)).trans (φ (τ 0)) = _
    rw [hσ0, hτ0, h2, h2']
    rfl
  · change φ (τ t) (ψ (σ t) x) = x
    rw [h3 _ x fun h => hx (.inl h), h3' _ x fun h => hx (.inr h)]

/-- **An isotopy that begins at a later time.** -/
theorem IsCompactlySupportedIsotopy.symm_trans (hψ : IsCompactlySupportedIsotopy I ψ)
    (hσ : ContDiff ℝ ∞ σ) :
    IsCompactlySupportedIsotopy I fun s => (ψ (σ 0)).symm.trans (ψ (σ s)) := by
  obtain ⟨h1, -, K, hK, h3⟩ := hψ
  refine ⟨contMDiff_clock h1 hσ ((ψ (σ 0)).symm.contMDiff.comp contMDiff_snd),
    Diffeomorph.ext (ψ (σ 0)).apply_symm_apply, K, hK, fun t x hx => ?_⟩
  have h4 : (ψ (σ 0)).symm x = x := (ψ (σ 0)).toEquiv.symm_apply_eq.2 (h3 _ x hx).symm
  change ψ (σ t) ((ψ (σ 0)).symm x) = x
  rw [h4, h3 _ x hx]

end Manifold

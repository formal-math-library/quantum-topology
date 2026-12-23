/-
The sign of a Chebyshev-threaded band at an event.
-/
import Canon.Lemmas.Skein.Transparency.ChebyshevFlat
import Canon.Lemmas.Skein.Transparency.NormalForm

/-!
# The sign of an event

An event in a three-manifold has a flat normal form, and at a flat event a band threaded by the
Chebyshev polynomial `T_N` passes through the moving band up to the factor `ξ ^ (2N)`.  This is
the rule which the assembly of transparency consumes.

## Main results

* `Skein.IsEvent.exists_pos_germThread_chebyshev`: the sign of an event.
-/

open scoped Manifold ContDiff
open Polynomial Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {n : ℕ}
  {B : ℝ → Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n} {s₁ s₂ δ : ℝ}

/-- **The sign of an event.**  In a three-manifold, with `T_N` threaded along the fixed band of an
event and the variable along the moving one, the threadings shortly after and shortly before the
event differ by the factor `ξ ^ (2N)`. -/
theorem IsEvent.exists_pos_germThread_chebyshev (hE : Module.finrank ℝ E = 3)
    (h : IsEvent I B i₁ i₂ s₁ s₂ δ) (o : Manifold.Orientation I M) (ξ : ℂˣ) {N : ℕ} (hN : 0 < N)
    (hξ : ((ξ : ℂ) ^ 4) ^ N = 1) (P : Fin n → ℂ[X])
    (hP₁ : P i₁ = Chebyshev.C ℂ N) (hP₂ : P i₂ = X) :
    ∃ d : ℝ, 0 < d ∧ ∀ v ∈ Ioc 0 d,
      germThread o ξ P (B v) = (ξ : ℂ) ^ (2 * N) • germThread o ξ P (B (-v)) := by
  obtain ⟨B', χ, r, d', -, hflat, heq⟩ := IsEvent.exists_flat o ξ hE P h
  obtain ⟨d, hd, hdd', hrule⟩ := hflat.exists_pos_germThread_chebyshev o ξ hN hξ P hP₁ hP₂
  refine ⟨d, hd, fun v hv => ?_⟩
  have habs : |v| ≤ d' := by rw [abs_of_pos hv.1]; exact hv.2.trans hdd'
  rw [heq v hv.1.ne' habs, heq (-v) (neg_ne_zero.2 hv.1.ne') (by rwa [abs_neg])]
  exact hrule v hv

end Skein

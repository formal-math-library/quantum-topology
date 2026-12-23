/-
The two bands of the crossing of a skein triple with named data, as strips of bands of the link.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.SkeinTripleAt
import Canon.Lemmas.Skein.Augmentation

/-!
# The bands of the crossing of a skein triple with named data

For a skein triple `(L₊, L₀, L∞)` whose crossing is between the bands `i₁` and `i₂` of `L₊`
(`Skein.KCF.IsSkeinTripleAt`), the two bands of the standard crossing in the ball are pieces of
the bands `i₁` and `i₂` of the link.

## Main results

* `Skein.KCF.IsSkeinTripleAt.exists_isStripPiece`: the two bands of the crossing are strips of
  the bands `i₁` and `i₂`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {Lp L0 Li : FramedLink I M}
  {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ} {b : Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n}
  {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ}

/-- The two bands of the crossing of a skein triple with named data are strips, shorter than a
full turn, of the bands `i₁` and `i₂`. -/
theorem IsSkeinTripleAt.exists_isStripPiece
    (h : IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li) :
    ∃ a₁ a₁' ε₁ a₂ a₂' ε₂ : ℝ, IsStripPiece b φ overStrip i₁ a₁ a₁' ε₁ ∧
      IsStripPiece b φ underStrip i₂ a₂ a₂' ε₂ := by
  have hφ : InjOn φ standardBall := h.ball.2.2
  have h0 : (0 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
  have h0' : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hov : IsCrossStrip b φ overStrip := ⟨i₁, t₁, c₁, e₁, h.speed_over, h.side_over, h.over⟩
  have hun : IsCrossStrip b φ underStrip := ⟨i₂, t₂, c₂, e₂, h.speed_under, h.side_under, h.under⟩
  obtain ⟨j₁, a₁, a₁', ε₁, ho⟩ := hov.exists_isStripPiece h.bands hφ overStrip_injective
    fun p hp => overStrip_mem_standardBall hp
  obtain ⟨j₂, a₂, a₂', ε₂, hu⟩ := hun.exists_isStripPiece h.bands hφ underStrip_injective
    fun p hp => underStrip_mem_standardBall hp
  have hj₁ : j₁ = i₁ := by
    have hmem : φ (overStrip (0, 0)) ∈ strip b j₁ a₁ a₁' := by
      rw [← ho.2.2.2.1]
      exact ⟨_, ⟨(0, 0), ⟨h0, h0'⟩, rfl⟩, rfl⟩
    obtain ⟨⟨x, y⟩, ⟨-, hy⟩, hxy⟩ := hmem
    exact (h.bands.2.2.2.1 j₁ i₁ x y _ _ (abs_le.2 hy) (by simp)
      (hxy.trans (h.over 0 h0 0 h0').symm)).1
  have hj₂ : j₂ = i₂ := by
    have hmem : φ (underStrip (0, 0)) ∈ strip b j₂ a₂ a₂' := by
      rw [← hu.2.2.2.1]
      exact ⟨_, ⟨(0, 0), ⟨h0, h0'⟩, rfl⟩, rfl⟩
    obtain ⟨⟨x, y⟩, ⟨-, hy⟩, hxy⟩ := hmem
    exact (h.bands.2.2.2.1 j₂ i₂ x y _ _ (abs_le.2 hy) (by simp)
      (hxy.trans (h.under 0 h0 0 h0').symm)).1
  subst hj₁ hj₂
  exact ⟨a₁, a₁', ε₁, a₂, a₂', ε₂, ho, hu⟩

end Skein.KCF

/-
Tapers which keep the full width on the two end collars.
-/
import Canon.Lemmas.Skein.Relative.IsoNarrow
import Canon.Lemmas.Skein.Fibred.Shear

/-!
# Tapers with collars

A taper (`Skein.IsTaper`) narrows the rectangles of a relative framed link and keeps the full
width at their two ends.  Here a taper is built which keeps the full width on the two end
collars `s ≤ a₁` and `1 - a₁ ≤ s`, and has a given constant width on the middle part
`a₂ ≤ s ≤ 1 - a₂` (`Skein.exists_isTaper_collar`).  Rectangles which near their ends are given
collar bands stay so when they are narrowed by such a taper.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Skein

/-- **A taper with collars.**  For `0 < a₁ < a₂` and a width `ε` in `(0, 1]` there is a width
function for rectangles which is `1` on the two collars `s ≤ a₁` and `1 - a₁ ≤ s` and `ε` on the
middle part `a₂ ≤ s ≤ 1 - a₂`; with any width `c` in `(0, 1]` for the closed bands it is a
taper. -/
theorem exists_isTaper_collar {c ε a₁ a₂ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (ha₁ : 0 < a₁) (ha : a₁ < a₂) :
    ∃ w : ℝ → ℝ, IsTaper c w ∧ (∀ s, s ≤ a₁ ∨ 1 - a₁ ≤ s → w s = 1) ∧
      ∀ s, a₂ ≤ s → s ≤ 1 - a₂ → w s = ε := by
  obtain ⟨f, hf, hf0, hf1, hfone, hfl, hfr⟩ :=
    Fibred.exists_contDiff_cutoff (a₁ := a₁) (a₂ := a₂) (b₂ := 1 - a₂) (b₁ := 1 - a₁) ha
      (by linarith)
  have hcol : ∀ s, s ≤ a₁ ∨ 1 - a₁ ≤ s → 1 - (1 - ε) * f s = 1 := by
    rintro s (hs | hs)
    · rw [hfl s hs]
      ring
    · rw [hfr s hs]
      ring
  refine ⟨fun s => 1 - (1 - ε) * f s, ⟨hc, hc1, contDiff_const.sub (contDiff_const.mul hf),
    fun s _ => ?_, fun s _ => ?_, hcol 0 (Or.inl ha₁.le), hcol 1 (Or.inr (by linarith))⟩, hcol,
    fun s h1 h2 => ?_⟩
  · have := mul_le_mul_of_nonneg_left (hf1 s) (sub_nonneg.2 hε1)
    linarith
  · have := mul_nonneg (sub_nonneg.2 hε1) (hf0 s)
    linarith
  · show 1 - (1 - ε) * f s = ε
    rw [hfone s h1 h2]
    ring

end Skein

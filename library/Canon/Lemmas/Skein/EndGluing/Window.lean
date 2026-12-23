/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Skein.Relative

/-!
# Windows of bands and rectangles

A rectangle `ρ : [0, 1] × [-1, 1] → W` is a *window* of a family of bands `b` and rectangles `a`
if it is a piece of one of them, run through lengthwise at constant speed, forwards or backwards.
Pieces cut lengthwise from a window (`Skein.IsCrossStrip`, `Skein.IsArcCrossStrip`) are pieces cut
lengthwise from the bands and the rectangles.

## Main definitions and results

* `Skein.EndGluing.IsWindow b a d ρ`: the part `d ≤ x ≤ 1 - d` of the rectangle `ρ` is a window.
* `Skein.EndGluing.IsWindow.mono`: a shorter part is a window, too.
* `Skein.EndGluing.IsWindow.crossStrip`: pieces of windows.
-/

open Set

namespace Skein

namespace EndGluing

variable {W : Type*} {n m : ℕ}

/-- The part `d ≤ x ≤ 1 - d` of the rectangle `ρ` is a piece of one of the bands `b i` or of one
of the rectangles `a j`, run through lengthwise at constant speed: `ρ (x, t)` is the point
`(α + w * x, e * t)` of the band or of the rectangle, with `w ≠ 0` and `e = ± 1`. -/
def IsWindow (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) (d : ℝ) (ρ : ℝ × ℝ → W) : Prop :=
  (∃ (i : Fin n) (α w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
    ∀ x ∈ Icc d (1 - d), ∀ t ∈ Icc (-1 : ℝ) 1, b i (α + w * x, e * t) = ρ (x, t)) ∨
  ∃ (j : Fin m) (α w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
    ∀ x ∈ Icc d (1 - d), ∀ t ∈ Icc (-1 : ℝ) 1,
      0 ≤ α + w * x ∧ α + w * x ≤ 1 ∧ a j (α + w * x, e * t) = ρ (x, t)

/-- A shorter part of a window is a window. -/
theorem IsWindow.mono {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {d d' : ℝ}
    {ρ : ℝ × ℝ → W} (h : IsWindow b a d ρ) (hd : d ≤ d') : IsWindow b a d' ρ := by
  rcases h with ⟨i, α, w, e, hw, he, h⟩ | ⟨j, α, w, e, hw, he, h⟩
  · exact Or.inl ⟨i, α, w, e, hw, he, fun x hx t ht =>
      h x ⟨hd.trans hx.1, hx.2.trans (by linarith)⟩ t ht⟩
  · exact Or.inr ⟨j, α, w, e, hw, he, fun x hx t ht =>
      h x ⟨hd.trans hx.1, hx.2.trans (by linarith)⟩ t ht⟩

/-- A piece cut lengthwise from the part of a rectangle which is a window of the bands `b` and
the rectangles `a` is a piece cut lengthwise from one of the bands or from one of the
rectangles. -/
theorem IsWindow.crossStrip {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {d : ℝ}
    {ρ : ℝ × ℝ → W} (h : IsWindow b a d ρ) {φ : EuclideanSpace ℝ (Fin 3) → W}
    {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ c e : ℝ} (hc : c ≠ 0) (he : |e| = 1)
    (hσ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      d ≤ t₀ + c * t ∧ t₀ + c * t ≤ 1 - d ∧ ρ (t₀ + c * t, e * s) = φ (σ (t, s))) :
    IsCrossStrip b φ σ ∨ IsArcCrossStrip a φ σ := by
  have hes : ∀ s ∈ Icc (-1 : ℝ) 1, e * s ∈ Icc (-1 : ℝ) 1 := fun s hs =>
    abs_le.1 (by rw [abs_mul, he, one_mul]; exact abs_le.2 hs)
  rcases h with ⟨i, α, w, e', hw, he', h⟩ | ⟨j, α, w, e', hw, he', h⟩ <;>
    have hq : ∀ t s : ℝ, ((α + w * t₀ + w * c * t, e' * e * s) : ℝ × ℝ) =
        (α + w * (t₀ + c * t), e' * (e * s)) := fun t s => by
      rw [Prod.mk.injEq]
      constructor <;> ring
  · refine Or.inl ⟨i, α + w * t₀, w * c, e' * e, mul_ne_zero hw hc, by rw [abs_mul, he', he,
      one_mul], fun t ht s hs => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hσ t ht s hs
    rw [← h3, ← h (t₀ + c * t) ⟨h1, h2⟩ (e * s) (hes s hs), hq t s]
  · refine Or.inr ⟨j, α + w * t₀, w * c, e' * e, mul_ne_zero hw hc, by rw [abs_mul, he', he,
      one_mul], fun t ht s hs => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hσ t ht s hs
    obtain ⟨h4, h5, h6⟩ := h (t₀ + c * t) ⟨h1, h2⟩ (e * s) (hes s hs)
    have e1 : α + w * t₀ + w * c * t = α + w * (t₀ + c * t) := by ring
    refine ⟨by rw [e1]; exact h4, by rw [e1]; exact h5, ?_⟩
    rw [← h3, ← h6, hq t s]

end EndGluing

end Skein

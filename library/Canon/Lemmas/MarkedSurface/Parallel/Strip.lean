/-
Strips along a curve on a surface: the vocabulary of the collar construction.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Strips along a curve

A collar of a flat curve on a surface is built as a chain of strips: small rectangles in charts
that carry the curve to the real axis, joined by bridges that are constructed in the plane.  This
file fixes the two notions in which the pieces of that construction are stated.

* `MarkedSurface.IsPlaneStrip ψ`: the map `ψ` of the rectangle `[0, 1] × [-1, 1]` into the plane
  is continuous and injective, runs to the right along the real axis on `y = 0`, and maps the
  upper and the lower half of the rectangle into the upper and the lower half plane.
* `MarkedSurface.IsAdmissible K γ a b 𝒜`: the charts of the family `𝒜` carry the set `K` to the
  real axis, the path `γ` runs to the right in each of them on `[a, b]`, and any two of them
  have the same side up at each point of the path.
-/

open Set Topology

namespace MarkedSurface

/-- The map `ψ` is a *strip in the plane*: it is continuous and injective on the rectangle
`[0, 1] × [-1, 1]`, maps the axis `y = 0` into the real axis, increasingly, and maps the upper and
the lower half of the rectangle into the upper and the lower half plane. -/
structure IsPlaneStrip (ψ : ℝ × ℝ → ℂ) : Prop where
  /-- The map is continuous on the rectangle. -/
  continuousOn : ContinuousOn ψ (Icc 0 1 ×ˢ Icc (-1) 1)
  /-- The map is injective on the rectangle. -/
  injOn : InjOn ψ (Icc 0 1 ×ˢ Icc (-1) 1)
  /-- The points above the axis of the rectangle are those with image in the upper half plane. -/
  im_pos_iff : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, 0 < (ψ (t, y)).im ↔ 0 < y
  /-- The points below the axis of the rectangle are those with image in the lower half plane. -/
  im_neg_iff : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, (ψ (t, y)).im < 0 ↔ y < 0
  /-- Along the axis of the rectangle the image moves to the right. -/
  strictMonoOn : StrictMonoOn (fun t : ℝ => (ψ (t, 0)).re) (Icc 0 1)

/-- A strip in the plane maps the axis of the rectangle into the real axis. -/
theorem IsPlaneStrip.im_eq_zero {ψ : ℝ × ℝ → ℂ} (h : IsPlaneStrip ψ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (ψ (t, 0)).im = 0 := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 := (h.im_pos_iff t ht 0 h0).not.2 (lt_irrefl 0)
  have h2 := (h.im_neg_iff t ht 0 h0).not.2 (lt_irrefl 0)
  exact le_antisymm (not_lt.1 h1) (not_lt.1 h2)

variable {S : Type*} [TopologicalSpace S]

/-- The family `𝒜` of charts is *admissible* for the path `γ` on `[a, b]` along the set `K`:
its charts carry `K` to the real axis, the path runs to the right in each of them, and any two
of them have the same side up at each point of the path. -/
structure IsAdmissible (K : Set S) (γ : ℝ → S) (a b : ℝ)
    (𝒜 : Set (OpenPartialHomeomorph S ℂ)) : Prop where
  /-- Each chart carries `K` to the real axis. -/
  flat : ∀ e ∈ 𝒜, e '' (K ∩ e.source) = {w : ℂ | w.im = 0} ∩ e.target
  /-- In each chart the path runs to the right. -/
  direction : ∀ e ∈ 𝒜, ∀ s t : ℝ, a ≤ s → s < t → t ≤ b → γ '' Icc s t ⊆ e.source →
    (e (γ s)).re < (e (γ t)).re
  /-- Two charts have the same side up at each point of the path. -/
  side : ∀ e ∈ 𝒜, ∀ e' ∈ 𝒜, ∀ t ∈ Icc a b, γ t ∈ e.source → γ t ∈ e'.source →
    ∃ U ∈ 𝓝 (γ t), ∀ q ∈ U, q ∈ e.source → q ∈ e'.source → 0 < (e q).im → 0 < (e' q).im

end MarkedSurface

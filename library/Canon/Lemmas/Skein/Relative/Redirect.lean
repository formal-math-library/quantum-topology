/-
Relative framed links and the directions of their framed points.
-/
import Canon.Skein.Relative

/-!
# The directions of the framed points

A band of a relative framed link may run through the two intervals in which it ends in either
direction.  So the relative framed links are those that respect the directions of the framed points
after some of them have been reversed.

## Main results

* `Skein.isRelLink_iff_exists_reversed`.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [T2Space W]
  [IsManifold I ∞ W] {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W} {L : Set W}

/-- Relative framed links stay so when some of the framed points are reversed. -/
theorem IsRelLink.reverse {δ : Fin k → ℝ} (hδ : ∀ i, |δ i| = 1)
    (h : IsRelLink I N (fun i t => ξ i (δ i * t)) L) : IsRelLink I N ξ L := by
  obtain ⟨n, m, b, a, ⟨⟨δ', hδ', hp⟩, ht⟩, hL⟩ := h
  exact ⟨n, m, b, a, ⟨⟨fun i => δ i * δ' i, fun i => by rw [abs_mul, hδ, hδ', one_mul],
    by simpa only [mul_assoc] using hp⟩, ht⟩, hL⟩

/-- **Relative framed links and directions.**  The relative framed links are those that respect the
directions of the framed points after some of these have been reversed. -/
theorem isRelLink_iff_exists_reversed :
    IsRelLink I N ξ L ↔ ∃ δ : Fin k → ℝ, (∀ i, |δ i| = 1) ∧
      IsDirectedRelLink I N (fun i t => ξ i (δ i * t)) L := by
  refine ⟨fun ⟨n, m, b, a, ⟨⟨δ, hδ, hp⟩, ht⟩, hL⟩ => ⟨δ, hδ, ⟨n, m, b, a,
    ⟨⟨1, fun _ => abs_one, by simpa using hp⟩, ht⟩, hL⟩, n, m, b, a, hp, hL⟩, ?_⟩
  rintro ⟨δ, hδ, h, -⟩
  exact h.reverse hδ

end Skein

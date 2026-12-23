/-
Disjoint framed links, as subsets of a manifold and by their bands.
-/
import Canon.Skein.ThreadUnion

/-!
# Disjoint framed links

A framed link is a union of annuli (`Skein.FramedLink`).  For threading, two disjoint framed links
are given by parametrisations of these annuli (`Skein.AreDisjointFramedLinks`).

## Main results

* `SharedLemmasB.DisjointFramedLinks.disjoint_iff`: two framed links are disjoint exactly when they
  have such parametrisations.
-/

open scoped Manifold ContDiff
open Skein

namespace SharedLemmasB.DisjointFramedLinks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Disjoint framed links and disjoint bands.**  Two framed links are disjoint as subsets of the
manifold exactly when they are swept out by two families of bands that parametrise disjoint framed
links. -/
theorem disjoint_iff [IsManifold I ∞ M] [T2Space M] (L L' : Skein.FramedLink I M) :
    Disjoint (L : Set M) L' ↔ ∃ (m n : ℕ) (b : Fin m → ℝ × ℝ → M) (c : Fin n → ℝ × ℝ → M),
      AreDisjointFramedLinks I b c ∧ (L : Set M) = bandSet b ∧ (L' : Set M) = bandSet c := by
  constructor
  · intro h
    obtain ⟨m, b, hb, hL⟩ := L.exists_bands
    obtain ⟨n, c, hc, hL'⟩ := L'.exists_bands
    exact ⟨m, n, b, c, ⟨hb, hc, hL ▸ hL' ▸ h⟩, hL, hL'⟩
  · rintro ⟨m, n, b, c, h, hL, hL'⟩
    exact hL ▸ hL' ▸ h.2.2

end SharedLemmasB.DisjointFramedLinks

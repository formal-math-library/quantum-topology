/-
The framed link of a tube of a link is a framing of the link.
-/
import Canon.Lemmas.Skein.TubeBand
import Canon.Skein.Framing

/-!
# The bands of a tube frame the link

The bands of a tube around the components of a link have these components as their centre lines,
so the framed link `Knot.Tube.band` is a framing of the link made of these components
(`Knot.Tube.isFramingOf_band`).  Two tubes of one link thus give two framings of it, whatever
the number of times the edges of their bands wind around the components.
-/

open scoped Manifold ContDiff

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The framed link made of the bands of the components `ι j` of a tube is a framing of the link
made of these components. -/
theorem isFramingOf_band (T : Tube L) {m : ℕ} (ι : Fin m ↪ Fin n) :
    (T.band ι).IsFramingOf (⋃ j, Set.range (L (ι j))) := by
  refine ⟨L.isManifold, L.t2Space, m, _, T.isBandFamily ι.injective,
    (T.bandSet_rescale ι).symm, ?_⟩
  ext x
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, t, rfl⟩
    refine ⟨j, t / (2 * Real.pi), ?_⟩
    rw [mul_div_cancel₀ _ (by positivity), Complex.ofReal_zero]
    exact T.core' (ι j) t
  · rintro ⟨j, s, rfl⟩
    refine ⟨j, 2 * Real.pi * s, ?_⟩
    rw [Complex.ofReal_zero]
    exact (T.core' (ι j) _).symm

end Knot.Tube

/-
One oriented code, one link.
-/
import Canon.Lemmas.Diagram.PresentsIso
import Canon.Lemmas.Diagram.TriangleWrithe
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# One oriented code, one link

An oriented code determines its link, and relabelling keeps the links of a code.

## Main results

* `KernelCalculus.Diagram.PD.IsDiagramOf.of_isoCarrying`: a relabelling keeps the links.
-/

open scoped Manifold

namespace KernelCalculus.Diagram.PD

open _root_.Diagram _root_.Diagram.PD

variable {k : ℕ} {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}
  {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}

/-- A relabelling that keeps the directions is a diagram of the same links. -/
theorem IsDiagramOf.of_isoCarrying (h : P.IsDiagramOf o L)
    (hi : IsoCarrying P P' o.out o'.out) : P'.IsDiagramOf o' L := by
  obtain ⟨e, r, hvia, hout⟩ := hi.exists_isIsoVia
  obtain ⟨D, hp, hD⟩ := h
  obtain ⟨comp, par, hm⟩ := hvia.presents hp
  refine ⟨D, ⟨comp, par, ?_⟩, hD⟩
  unfold IsMarking at hm ⊢
  rw [hout]
  exact hm

end KernelCalculus.Diagram.PD

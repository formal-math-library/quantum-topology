/-
Families of vertical arcs with all states `+` over the same arcs: the heights up to isotopy.
-/
import Canon.Lemmas.QuantumTrace.Lead.ArcHeights
import Canon.Lemmas.QuantumTrace.Lead.NormalParam
import Canon.Lemmas.QuantumTrace.Unique.ArcSystem

/-!
# The heights of a family of vertical arcs, up to isotopy

In a family of vertical arcs with all states `+` (`Skein.IsPlusArcFamily`) two different ends
over one connected component of the boundary have different heights, further apart than the
width of the bands.  Two such families over the same arcs whose heights put the ends over every
component of the boundary in the same order are isotopic.

## Main results

* `Skein.IsPlusArcFamily.two_mul_lt_abs_arcEndHeight_sub`,
  `Skein.IsPlusArcFamily.arcEndHeight_ne`: the heights of two different ends over one component
  of the boundary.
* `Skein.IsPlusArcFamily.isotopicB`: the stated tangle depends, up to isotopy, only on the orders
  of the heights of the ends.
-/

open scoped Manifold ContDiff
open Set

universe u

namespace Skein.IsPlusArcFamily

variable {D : Type u} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {m : ℕ} {T T' : StatedSurfaceTangle (𝓡∂ 2) D} {α : Fin m → ℝ → D}
  {η η' : Fin m → ℝ → ℝ} {r r' : ℝ}

/-- Two different ends of a family of vertical arcs over one connected component of the boundary
have heights further apart than the width of the bands. -/
theorem two_mul_lt_abs_arcEndHeight_sub (hT : IsPlusArcFamily T α η r) {p q : Fin m × Bool}
    (hpq : p ≠ q)
    (hc : connectedComponentIn ((𝓡∂ 2).boundary D) (α p.1 (endParam p.2)) =
      connectedComponentIn ((𝓡∂ 2).boundary D) (α q.1 (endParam q.2))) :
    2 * r < |arcEndHeight η p - arcEndHeight η q| := by
  obtain ⟨hr, -, -, -, -, h, -⟩ := hT
  exact h.two_mul_lt_abs_sub_of_verticalBand hr hpq hc

/-- Two different ends of a family of vertical arcs over one connected component of the boundary
have different heights. -/
theorem arcEndHeight_ne (hT : IsPlusArcFamily T α η r) {p q : Fin m × Bool} (hpq : p ≠ q)
    (hc : connectedComponentIn ((𝓡∂ 2).boundary D) (α p.1 (endParam p.2)) =
      connectedComponentIn ((𝓡∂ 2).boundary D) (α q.1 (endParam q.2))) :
    arcEndHeight η p ≠ arcEndHeight η q := by
  intro e
  have h := hT.two_mul_lt_abs_arcEndHeight_sub hpq hc
  rw [e, sub_self, abs_zero] at h
  linarith [hT.1]

/-- **The class of a family of vertical arcs depends only on the orders of the heights of the
ends.**  Two families of vertical arcs over the same arcs, with all states `+`, whose heights
order the ends over every connected component of the boundary in the same way, are isotopic. -/
theorem isotopicB (hT : IsPlusArcFamily T α η r) (hT' : IsPlusArcFamily T' α η' r')
    (hord : ∀ p q : Fin m × Bool,
      connectedComponentIn ((𝓡∂ 2).boundary D) (α p.1 (endParam p.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary D) (α q.1 (endParam q.2)) →
      (arcEndHeight η p < arcEndHeight η q ↔ arcEndHeight η' p < arcEndHeight η' q)) :
    T.IsotopicB T' := by
  obtain ⟨hr, hα, hα', hη, hinj, h, rfl⟩ := hT
  obtain ⟨hr', -, -, hη', -, h', rfl⟩ := hT'
  exact isotopicB_ofParam_verticalBand_of_order hr hr' hα hα' hη hη' hinj h h' hord _

end Skein.IsPlusArcFamily

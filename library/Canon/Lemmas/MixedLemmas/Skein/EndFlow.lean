/-
The flow of a marked surface along its boundary.
-/
import Canon.Lemmas.MixedLemmas.Skein.ChartFlow
import Canon.Skein.DiagramSkein.Statements.DrawnLink

/-!
# The flow of a marked surface along its boundary

A surface with end charts has a forward flow which near the marked points, up to a given time, is a
translation of the half-plane with speed one.

## Main results

* `MixedLemmas.Skein.IsEndCharts.exists_isForwardFlow`: the flow of the surface.
-/

open scoped Manifold ContDiff
open Set Skein Skein.RelFibred

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {r : ℕ} {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F}
  {κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}

/-- **The flow of a surface along its boundary.**  There is a flow of the surface which moves the
marked points forward along the boundary, near them and up to the time `R` with speed one in the
end charts. -/
theorem IsEndCharts.exists_isForwardFlow [T2Space F] (hκ : IsEndCharts o B κ) {R : ℝ}
    (hR : 0 < R) :
    ∃ φ : ℝ → F → F, IsForwardFlow o B φ ∧ ∀ i t x y, t ∈ Icc 0 R → x ∈ Icc (0 : ℝ) 2 → |y| ≤ 2 →
      φ t ((κ i).symm (halfPoint x y)) = (κ i).symm (halfPoint x (y + t)) := by
  obtain ⟨φ, ψ, h1, h2, h3, h4, h5, h6, h7, h⟩ := hκ.exists_flow hR
  exact ⟨φ, ⟨h1, h2, h3, ψ, h4, h5, h6, h7⟩, h⟩

end MixedLemmas.Skein

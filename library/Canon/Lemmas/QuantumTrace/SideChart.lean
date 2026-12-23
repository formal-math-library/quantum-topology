/-
Two lemmas for the boundary charts of a smooth ideal triangle along its sides.
-/
import Canon.Skein.Stated
import Canon.Surface.IdealTriangulation.Smooth
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Skein.StripGluing
import Canon.Lemmas.Surface.HalfPlanesGluing
import Canon.Lemmas.Surface.IdealRealization.RotatedSmooth
import Canon.Lemmas.Surface.IdealTriangulation.SmoothInverse

/-!
# Two lemmas for the boundary charts of a smooth triangle along its sides

The boundary charts of a smooth triangle along its sides are built from the map
`(a, b) ↦ (1/2 - arctan b / 8, arctan a / 8)` of the closed half-plane to the plane triangle,
which reaches the side `0`; the other sides are reached by rotating the triangulation.  This
file has the bound on the arc tangent and the passage to the rotated triangulation.

## Main statements

* `Surface.IdealTriangulation.IsSidePoint.of_rotated`: a point of the side `k` of the rotated
  triangulation is the point of the side `k + 1` with the same parameter.
* `Skein.SideChart.abs_arctan_div_eight_lt`: `|arctan a / 8| < 1 / 4`.
-/

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace Surface.IdealTriangulation

variable {F E : Type*} {S : Type*} [TopologicalSpace S]

/-- A point of the side `k` of a face of the rotated triangulation is the point of the side
`k + 1` of that face of the triangulation with the same parameter. -/
theorem IsSidePoint.of_rotated {T : IdealTriangulation S F E} {f : F} {k : Fin 3} {t : ℝ} {s : S}
    (h : T.rotated.IsSidePoint f k t s) : T.IsSidePoint f (k + 1) t s := by
  obtain ⟨x, h0, ht, rfl⟩ := h
  have e0 : k + 1 + 2 + 2 = k + 2 := by fin_cases k <;> rfl
  have e1 : k + 1 + 1 + 2 = k + 1 := by fin_cases k <;> rfl
  exact ⟨rotate x, by rw [rotate_apply, e0]; exact h0, by rw [rotate_apply, e1]; exact ht, rfl⟩

end Surface.IdealTriangulation

namespace Skein

namespace SideChart

/-- An eighth of an arc tangent is less than a quarter in absolute value. -/
theorem abs_arctan_div_eight_lt (a : ℝ) : |Real.arctan a / 8| < 1 / 4 := by
  have h1 := Real.arctan_lt_pi_div_two a
  have h2 := Real.neg_pi_div_two_lt_arctan a
  have h3 := Real.pi_lt_four
  rw [abs_lt]
  constructor <;> linarith

end SideChart

end Skein

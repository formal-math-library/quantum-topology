import Canon.Lemmas.Port.Manifold.EuclideanPlane
import Canon.Lemmas.Port.Manifold.IdealTriangulation.EdgeStar
import Canon.Lemmas.Port.Manifold.LocalDegree
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.Connected.Basic

/-!
# Orientation preserving maps of the standard triangle

A map of the closed standard triangle that takes the boundary to the boundary, exactly the corners
to corners, and preserves orientation inside, rotates the sides.
-/

noncomputable section

open Set Module

namespace Port

/-- The linear map of the plane with given values on the two coordinate vectors. -/
def planeFrameMap (a b : EuclideanPlane) : EuclideanPlane →L[ℝ] EuclideanPlane :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight a + (EuclideanSpace.proj (1 : Fin 2)).smulRight b

/-- The value of the linear map with given columns. -/
lemma planeFrameMap_apply (a b z : EuclideanPlane) : planeFrameMap a b z = z 0 • a + z 1 • b := rfl

/-- The standard triangle is convex. -/
lemma convex_stdTriangle : Convex ℝ stdTriangle := by
  rintro z ⟨a₀, a₁, a₂⟩ w ⟨b₀, b₁, b₂⟩ s t hs ht hst
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> nlinarith

/-- The coordinates along the sides of the standard triangle. -/
lemma stdTriangleSide_coord {k : Fin 3} {z : EuclideanPlane} (hz : z ∈ stdTriangleSide k) :
    k = 0 ∧ 0 < z 0 ∧ z 0 < 1 ∧ z 1 = 0 ∨ k = 1 ∧ 0 < z 0 ∧ 0 < z 1 ∧ z 0 + z 1 = 1 ∨
      k = 2 ∧ z 0 = 0 ∧ 0 < z 1 ∧ z 1 < 1 := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  fin_cases k <;> simp [stdTriangleVertex, hs, ht] <;> linarith

/-- The corners are in the triangle. -/
lemma stdTriangleVertex_mem (k : Fin 3) : stdTriangleVertex k ∈ stdTriangle := by
  fin_cases k <;> simp [stdTriangleVertex, stdTriangle]

/-- The interior of the standard triangle is the open triangle. -/
lemma interior_stdTriangle : interior stdTriangle = stdTriangleInterior := by
  have h : ∀ l : EuclideanPlane →L[ℝ] ℝ, ∀ w, l w ≠ 0 →
      interior {z | 0 ≤ l z} = {z | 0 < l z} := fun l w hw => by
    have ho : IsOpenMap l := l.isOpenMap fun r => ⟨(r / l w) • w, by simp [hw]⟩
    rw [show {z | 0 ≤ l z} = l ⁻¹' Ici 0 from rfl,
      ← ho.preimage_interior_eq_interior_preimage l.continuous, interior_Ici]
    rfl
  have h₂ : interior {z : EuclideanPlane | z 0 + z 1 ≤ 1} = {z | z 0 + z 1 < 1} := by
    let l : EuclideanPlane →L[ℝ] ℝ :=
      EuclideanSpace.proj (0 : Fin 2) + EuclideanSpace.proj (1 : Fin 2)
    have ho : IsOpenMap l := l.isOpenMap fun r => ⟨EuclideanSpace.single 0 r, by simp [l]⟩
    rw [show {z : EuclideanPlane | z 0 + z 1 ≤ 1} = l ⁻¹' Iic 1 from rfl,
      ← ho.preimage_interior_eq_interior_preimage l.continuous, interior_Iic]
    rfl
  rw [show stdTriangle = {z : EuclideanPlane | 0 ≤ z 0} ∩ ({z | 0 ≤ z 1} ∩ {z | z 0 + z 1 ≤ 1}) from
      rfl,
    interior_inter, interior_inter, h₂,
    show interior {z : EuclideanPlane | 0 ≤ z 0} = {z | 0 < z 0} from
      h (EuclideanSpace.proj 0) (EuclideanSpace.single 0 1) (by simp),
    show interior {z : EuclideanPlane | 0 ≤ z 1} = {z | 0 < z 1} from
      h (EuclideanSpace.proj 1) (EuclideanSpace.single 1 1) (by simp)]
  rfl

end Port

end

import Canon.Lemmas.Port.Manifold.IdealTriangulation.TriangleSymmetry

/-!
# The square made of two standard triangles

The unit square is cut by the anti-diagonal into the standard triangle and a triangle that an
affine map carries onto the standard one. Turns of the standard triangle and changes of parameter
along its third side, coned from the opposite corner, serve to glue two faces into such a square.
-/

noncomputable section

open Set Filter Topology

namespace Port

/-- The turn of the standard triangle that moves each corner `d` places anticlockwise. -/
def triangleTurn (d : Fin 3) (z : EuclideanPlane) : EuclideanPlane :=
  stdTriangleVertex d + planeFrameMap (stdTriangleVertex (1 + d) - stdTriangleVertex d)
    (stdTriangleVertex (2 + d) - stdTriangleVertex d) z

/-- A point of the plane is given by its two coordinates. -/
lemma euclideanPlane_ext {z w : EuclideanPlane} (h₀ : z 0 = w 0) (h₁ : z 1 = w 1) : z = w := by
  ext i; fin_cases i <;> assumption

/-- The first coordinate of a turn. -/
lemma triangleTurn_zero (z : EuclideanPlane) : triangleTurn 0 z = z :=
  euclideanPlane_ext (by simp [triangleTurn, planeFrameMap_apply, stdTriangleVertex])
    (by simp [triangleTurn, planeFrameMap_apply, stdTriangleVertex])

/-- Two turns compose to the turn by their sum. -/
lemma triangleTurn_add (d e : Fin 3) (z : EuclideanPlane) :
    triangleTurn d (triangleTurn e z) = triangleTurn (d + e) z := by
  fin_cases d <;> fin_cases e <;>
    refine euclideanPlane_ext ?_ ?_ <;>
    simp [triangleTurn, planeFrameMap_apply, stdTriangleVertex, Fin.add_def] <;> ring

/-- A turn is continuous. -/
lemma continuous_triangleTurn (d : Fin 3) : Continuous (triangleTurn d) :=
  continuous_const.add (planeFrameMap _ _).continuous

/-- A turn permutes the closed triangle. -/
lemma triangleTurn_mem (d : Fin 3) {z : EuclideanPlane} (hz : z ∈ stdTriangle) :
    triangleTurn d z ∈ stdTriangle := by
  obtain ⟨a₀, a₁, a₂⟩ := hz
  fin_cases d <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp [triangleTurn, planeFrameMap_apply, stdTriangleVertex, Fin.add_def] <;> linarith

/-- A turn permutes the open triangle. -/
lemma triangleTurn_mem_interior (d : Fin 3) {z : EuclideanPlane} (hz : z ∈ stdTriangleInterior) :
    triangleTurn d z ∈ stdTriangleInterior := by
  obtain ⟨a₀, a₁, a₂⟩ := hz
  fin_cases d <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp [triangleTurn, planeFrameMap_apply, stdTriangleVertex, Fin.add_def] <;> linarith

/-- A turn moves each side path to that of the turned side. -/
lemma triangleTurn_sidePath (d k : Fin 3) (s : ℝ) :
    triangleTurn d (sidePath k s) = sidePath (k + d) s := by
  fin_cases d <;> fin_cases k <;>
    refine euclideanPlane_ext ?_ ?_ <;>
    simp [triangleTurn, planeFrameMap_apply, sidePath, stdTriangleVertex, Fin.add_def] <;> ring

section SeamCone

variable {θ : ℝ → ℝ} (hθc : ContinuousOn θ (Icc 0 1)) (hθm : StrictMonoOn θ (Icc 0 1))
  (hθ₀ : θ 0 = 0) (hθ₁ : θ 1 = 1)

/-- The parameter of a point of the triangle along the third side lies in the unit interval. -/
lemma seam_parameter_mem {z : EuclideanPlane} (hz : z ∈ stdTriangle) :
    z 1 / (z 0 + z 1) ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg hz.2.1 (by linarith [hz.1, hz.2.1]),
    div_le_one_of_le₀ (by linarith [hz.1]) (by linarith [hz.1, hz.2.1])⟩

end SeamCone

end Port

end

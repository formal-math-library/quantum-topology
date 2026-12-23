import Canon.Other.Proofs.Lemmas.Analysis.SeamNormalForm
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.EdgeStar

/-!
# Smooth quadrilaterals of two adjacent faces

Two faces with an edge in common make an open quadrilateral. A smooth chart of it is a map of the
closed unit disc that is a positive diffeomorphism of the open disc onto it and carries the four
quarter arcs of the circle onto the four outer edges.

## Main definitions

* `Canon.quarterArc`, `Canon.seamEquator`
* `Canon.IdealTriangulation.IsSmoothQuad`
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

/-- The open quarter of the unit circle on which the coordinates have the signs of `a` and `b`. -/
def quarterArc (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < a * p.1 ∧ 0 < b * p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = 1}

/-- The open horizontal diameter of the disc. -/
def seamEquator : Set (ℝ × ℝ) := {p | p.2 = 0 ∧ p.1 ∈ Ioo (-1 : ℝ) 1}

/-- The closed unit disc in coordinates. -/
def seamClosedDisc : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

namespace IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- A smooth chart of the open quadrilateral of two faces along their sides `k₁` and `k₂`: the
closed disc is carried onto it with the two corners opposite the common edge at top and bottom,
the other sides of the first face on the upper half circle and those of the second on the lower
one, anticlockwise, and the common edge on the horizontal diameter. -/
structure IsSmoothQuad (f₁ : Fin T.numFaces) (k₁ : Fin 3) (f₂ : Fin T.numFaces) (k₂ : Fin 3)
    (Φ : ℝ × ℝ → S.carrier) : Prop where
  continuousOn : ContinuousOn Φ seamClosedDisc
  injOn : InjOn Φ seamDisc
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Φ seamDisc
  isPositiveFrame : ∀ p ∈ seamDisc, MarkedSurface.IsPositiveFrame (Φ p)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ p (1, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ p (0, 1))
  image_disc : Φ '' seamDisc =
    T.openFace f₁ ∪ T.openFace f₂ ∪ (T.edge (T.side f₁ k₁)).inner
  equator : BijOn Φ seamEquator (T.edge (T.side f₁ k₁)).inner
  northEast : BijOn Φ (quarterArc 1 1) (T.edge (T.side f₁ (k₁ + 1))).inner
  northWest : BijOn Φ (quarterArc (-1) 1) (T.edge (T.side f₁ (k₁ + 2))).inner
  southWest : BijOn Φ (quarterArc (-1) (-1)) (T.edge (T.side f₂ (k₂ + 1))).inner
  southEast : BijOn Φ (quarterArc 1 (-1)) (T.edge (T.side f₂ (k₂ + 2))).inner
  north : Φ (0, 1) = T.face f₁ (stdTriangleVertex (k₁ + 2))
  south : Φ (0, -1) = T.face f₂ (stdTriangleVertex (k₂ + 2))
  north_lift : ∃ u : ℝ → EuclideanSpace ℝ (Fin 2),
    (∀ y ∈ Ioo (0 : ℝ) 1, u y ∈ stdTriangleInterior ∧ T.face f₁ (u y) = Φ (0, y)) ∧
      Tendsto u (𝓝[<] 1) (𝓝 (stdTriangleVertex (k₁ + 2)))
  south_lift : ∃ u : ℝ → EuclideanSpace ℝ (Fin 2),
    (∀ y ∈ Ioo (-1 : ℝ) 0, u y ∈ stdTriangleInterior ∧ T.face f₂ (u y) = Φ (0, y)) ∧
      Tendsto u (𝓝[>] (-1)) (𝓝 (stdTriangleVertex (k₂ + 2)))

end IdealTriangulation

end Canon

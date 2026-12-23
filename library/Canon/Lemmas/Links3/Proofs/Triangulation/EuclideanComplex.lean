/-
The standard realisation of an abstract simplicial complex on `n` vertices in `ℝⁿ`.
-/
import Canon.Lemmas.SimplicialComplex.LinearBijOn
import Canon.Lemmas.SimplicialComplex.OnFinsupp
import Canon.Lemmas.Triangulation.SimplicialComplexLink
import Canon.Topology.PiecewiseLinear.Triangulated

/-!
# The standard geometric realisation in Euclidean space

The official realisation of an abstract simplicial complex lies in the finitely supported functions
on its vertices.  For the vertices `0, …, n - 1` the proofs put it in the Euclidean space `ℝⁿ`.  The
linear isomorphism of the two spaces that keeps the basis vectors carries one complex to the other.

## Main results

* `Published3.Links.EuclideanRealisation.faces_euclideanComplex`,
  `Published3.Links.EuclideanRealisation.space_euclideanComplex`: the simplices and the polyhedra
  correspond.
* `Published3.Links.EuclideanRealisation.plEquiv`: the isomorphism as a piecewise linear
  homeomorphism.
-/

noncomputable section

namespace Published3.Links.EuclideanRealisation

/-- The linear isomorphism from the functions on `n` points to the Euclidean space `ℝⁿ`. -/
def toEuclidean (n : ℕ) : (Fin n →₀ ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin n)).trans (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm

/-- The isomorphism keeps the basis vectors. -/
@[simp] theorem toEuclidean_single {n : ℕ} (i : Fin n) (c : ℝ) :
    toEuclidean n (Finsupp.single i c) = EuclideanSpace.single i c := by
  simp [toEuclidean]

variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n))

open Classical in
/-- **The realisations agree**: the simplices of the complex in `ℝⁿ` are the images of those of the
official realisation. -/
theorem faces_euclideanComplex :
    (TriangulationB.euclideanComplex K).faces =
      Finset.image (toEuclidean n) '' K.toPreAbstractSimplicialComplex.realization.faces := by
  rw [TriangulationB.faces_euclideanComplex]
  refine Eq.trans ?_ (Set.image_image (Finset.image (toEuclidean n))
    (fun s => s.image fun i => Finsupp.single i (1 : ℝ)) K.faces).symm
  refine Set.image_congr fun s _ => ?_
  rw [Finset.image_image]
  exact Finset.image_congr fun i _ => (toEuclidean_single i 1).symm

/-- The polyhedron of the complex in `ℝⁿ` is the image of that of the official realisation. -/
theorem space_euclideanComplex :
    (TriangulationB.euclideanComplex K).space =
      toEuclidean n '' K.toPreAbstractSimplicialComplex.realization.space := by
  classical
  rw [Geometry.SimplicialComplex.space, Geometry.SimplicialComplex.space, faces_euclideanComplex,
    Set.biUnion_image, Set.image_iUnion₂]
  refine Set.iUnion₂_congr fun s _ => ?_
  rw [Finset.coe_image]
  exact ((toEuclidean n).toLinearMap.image_convexHull _).symm

/-- The isomorphism as a piecewise linear homeomorphism of the two realisations. -/
def plEquiv :
    Geometry.SimplicialComplex.PLEquiv K.toPreAbstractSimplicialComplex.realization
      (TriangulationB.euclideanComplex K) :=
  Geometry.SimplicialComplex.PLEquiv.ofLinearBijOn
    (Geometry.SimplicialComplex.finite_faces_onFinsupp _)
    (TriangulationB.finite_faces_euclideanComplex K) (toEuclidean n).toLinearMap
    (space_euclideanComplex K ▸ (toEuclidean n).injective.injOn.bijOn_image)

end Published3.Links.EuclideanRealisation

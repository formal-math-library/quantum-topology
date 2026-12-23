/-
A disc has boundary points and a sphere has none, for any atlas that makes them surfaces.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The boundary of a disc is not empty, that of a sphere is

Let `S` be a space with an atlas modelled on a model with corners `𝓜` whose vector space has
dimension two. An interior point of `S` has a neighbourhood homeomorphic to an open subset of
the plane, and by invariance of domain the points with such a neighbourhood are interior points.
A point of the unit circle has no such neighbourhood in the closed unit disc, and every point of
the unit sphere of `ℝ³` has one. Hence, when `S` is homeomorphic to the closed unit disc, `S` has
boundary points, and when `S` is homeomorphic to the sphere, it has none.

* `MarkedModel.interiorChart`: the chart of `S` at `x`, followed by the model, on the points
  sent to the interior of the range of the model.
* `MarkedModel.nonempty_boundary_of_homeomorph_closedBall`: a disc has boundary points.
* `MarkedModel.boundary_eq_empty_of_homeomorph_sphere`: a sphere has no boundary point.
-/

noncomputable section

open Set Metric

open scoped Manifold

namespace MarkedModel

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (𝓜 : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The model `𝓜`, from the points of `H` that it sends to the interior of its range onto this
interior. -/
def modelInterior : OpenPartialHomeomorph H E where
  toFun := 𝓜
  invFun := 𝓜.symm
  source := 𝓜 ⁻¹' interior (range 𝓜)
  target := interior (range 𝓜)
  map_source' _ hx := hx
  map_target' y hy := by
    change 𝓜 (𝓜.symm y) ∈ interior (range 𝓜)
    rw [𝓜.right_inv (interior_subset hy)]
    exact hy
  left_inv' x _ := 𝓜.left_inv x
  right_inv' y hy := 𝓜.right_inv (interior_subset hy)
  open_source := isOpen_interior.preimage 𝓜.continuous
  open_target := isOpen_interior
  continuousOn_toFun := 𝓜.continuous.continuousOn
  continuousOn_invFun := 𝓜.continuous_symm.continuousOn

/-- The chart of `S` at `x`, followed by the model `𝓜`, on the points sent to the interior of
the range of `𝓜`. -/
def interiorChart (x : S) : OpenPartialHomeomorph S E :=
  (chartAt H x).trans (modelInterior 𝓜)

/-- An interior point lies in the domain of its `interiorChart`. -/
theorem mem_interiorChart_source {x : S} (hx : 𝓜.IsInteriorPoint x) :
    x ∈ (interiorChart 𝓜 x).source :=
  ⟨mem_chart_source H x, hx⟩

/-- A space homeomorphic to the closed unit disc, with an atlas modelled on a model with corners
of dimension two, has boundary points. -/
theorem nonempty_boundary_of_homeomorph_closedBall (hE : Module.finrank ℝ E = 2)
    (e : S ≃ₜ closedBall (0 : ℂ) 1) : (𝓜.boundary S).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  have hfin : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [hE, finrank_euclideanSpace_fin]
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearEquiv.ofFinrankEq hfin
  let z : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
  have hz : z ∈ TopManifold.boundary 2 (closedBall (0 : ℂ) 1) := by
    rw [TopManifold.boundary_complexClosedBall]
    change ‖(1 : ℂ)‖ = 1
    simp
  rw [← TopManifold.image_boundary e] at hz
  obtain ⟨x, hx, -⟩ := hz
  have hint : 𝓜.IsInteriorPoint x := by
    have hx' : x ∈ 𝓜.interior S := by
      rw [← 𝓜.compl_boundary, hne, compl_empty]
      exact mem_univ x
    exact hx'
  refine TopManifold.notMem_boundary_of_mem_source
    ((interiorChart 𝓜 x).trans L.toHomeomorph.toOpenPartialHomeomorph) ?_ hx
  exact ⟨mem_interiorChart_source 𝓜 hint, mem_univ _⟩

/-- A space homeomorphic to the unit sphere of `ℝ³`, with an atlas modelled on a model with
corners of dimension two, has no boundary point. -/
theorem boundary_eq_empty_of_homeomorph_sphere (hE : Module.finrank ℝ E = 2)
    (e : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : 𝓜.boundary S = ∅ := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = Module.finrank ℝ E := by
    rw [hE, finrank_euclideanSpace_fin]
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hfin
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  rw [← compl_univ_iff, 𝓜.compl_boundary, eq_univ_iff_forall]
  intro x
  refine (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph 𝓜 x).2
    ⟨(e.toOpenPartialHomeomorph.trans (chartAt (EuclideanSpace ℝ (Fin 2)) (e x))).trans
      L.toHomeomorph.toOpenPartialHomeomorph, ?_⟩
  exact ⟨⟨mem_univ _, mem_chart_source (EuclideanSpace ℝ (Fin 2)) (e x)⟩, mem_univ _⟩

end MarkedModel

end

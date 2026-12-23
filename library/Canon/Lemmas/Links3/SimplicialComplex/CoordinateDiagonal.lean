/-
The boundary of the coordinate triangle in coordinates, and the diagonal of the unit cube.
-/
import Canon.Lemmas.PiecewiseLinear.RealSegment
import Canon.Lemmas.SimplicialComplex.CoordinateTriangle
import Canon.Lemmas.SimplicialComplex.LinearImage

/-!
# The coordinate triangle and the diagonal of the cube

The points of the faces of the triangle spanned by the unit vectors of `ℝ³`, and of its boundary,
are given by their coordinates.  The diagonal of the unit cube, as a complex, crosses the triangle
in its centre.

* `Published3.Polyhedral.boundarySet`, `space_boundary_complex`
* `Published3.Polyhedral.mem_convexHull_image_vertex`
* `Published3.Polyhedral.diagonal`
-/

noncomputable section

namespace Published3.Polyhedral

open Geometry Geometry.SimplicialComplex Geometry.SimplicialComplex.CoordinateTriangle

/-- The boundary of the triangle spanned by the three unit vectors. -/
def boundarySet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∃ i, x i = 0}

/-- The diagonal of the unit cube, from the origin to the point `(1, 1, 1)`. -/
def diagonal : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (realSegment 0 1 zero_lt_one).imageOfInjOn
    (LinearMap.toSpanSingleton ℝ (EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 1))
    fun a _ b _ h => by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h

/-- The unit vectors lie on the boundary. -/
theorem vertex_mem_boundarySet (i : Fin 3) : vertex i ∈ boundarySet := by
  refine ⟨fun j => ?_, ?_, i + 1, ?_⟩ <;>
    simp only [vertex, toEuclid_apply, Finsupp.single_apply]
  · split_ifs <;> norm_num
  · simp
  · simp

/-- The boundary of the triangle, as a complex, has these points. -/
theorem space_boundary_complex : (complex.boundary 2).space = boundarySet := by
  rw [boundary_space]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_space_stdSimplexBoundary_iff 2 y).1 hy
  · intro hx
    exact ⟨toEuclid.symm x, (mem_space_stdSimplexBoundary_iff 2 _).2 hx,
      toEuclid.apply_symm_apply x⟩

/-- The points of a face of the triangle. -/
theorem mem_convexHull_image_vertex {u : Finset (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ convexHull ℝ (u.image vertex : Set (EuclideanSpace ℝ (Fin 3))) ↔
      (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∀ i ∉ u, x i = 0 := by
  rw [Finset.coe_image, show vertex =
    toEuclid.toLinearMap ∘ fun k => Finsupp.single k (1 : ℝ) from rfl,
    Set.image_comp, ← LinearMap.image_convexHull, ← Finset.coe_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h₀, h₁, h₂⟩ := (mem_convexHull_image_single _ _).1 hy
    exact ⟨h₀, (Finset.sum_subset (Finset.subset_univ u) fun i _ hi => h₂ i hi).symm.trans h₁, h₂⟩
  · rintro ⟨h₀, h₁, h₂⟩
    refine ⟨toEuclid.symm x, (mem_convexHull_image_single _ _).2 ⟨h₀, ?_, h₂⟩,
      toEuclid.apply_symm_apply x⟩
    exact (Finset.sum_subset (Finset.subset_univ u) fun i _ hi => h₂ i hi).trans h₁

/-- The triangle is the convex hull of the unit vectors. -/
theorem space_complex :
    complex.space = convexHull ℝ (Finset.univ.image vertex : Set (EuclideanSpace ℝ (Fin 3))) := by
  refine subset_antisymm (fun x hx => ?_) (complex.convexHull_subset_space
    ((mem_faces _).2 ⟨_, Finset.univ_nonempty, rfl⟩))
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
  obtain ⟨u, -, rfl⟩ := (mem_faces s).1 hs
  exact convexHull_mono (Finset.coe_subset.2
    (Finset.image_subset_image (Finset.subset_univ u))) hxs

/-- The triangle is connected. -/
theorem isConnected_space_complex : IsConnected complex.space := by
  rw [space_complex]
  exact (convex_convexHull ℝ _).isConnected
    (convexHull_nonempty_iff.2 (Finset.coe_nonempty.2 (Finset.univ_nonempty.image _)))

end Published3.Polyhedral

end

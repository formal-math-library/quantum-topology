/-
The two-torus triangulated by nine squares cut along their diagonals.
-/
import Canon.Lemmas.Triangulation.TriangulatedCircle

/-!
# The two-torus triangulated by a grid

The torus `ℝ² / ℤ²` is cut by the lines `x = i / 3` and `y = j / 3` into nine squares, and every
square is cut along its diagonal of direction `(1, 1)` into two triangles.  The result is a
triangulation of the torus with nine vertices, twenty-seven edges and eighteen triangles, the
product of two circles triangulated by the boundary of a triangle.

The vertex in the column `i` and the row `j` is the point `(i / 3, j / 3)`.  A point of the
realisation of the complex has a weight in each column and in each row; the weights of the columns
form a point of the boundary of a triangle, and so do the weights of the rows, and the two angles
of these points are the coordinates of the point of the torus.

## Main definitions

* `AbstractSimplicialComplex.torusGrid`: the complex, on the vertices `0, …, 8`.
* `AbstractSimplicialComplex.torusGridHomeomorph`: the homeomorphism from its realisation onto
  the flat torus of dimension two.
* `AbstractSimplicialComplex.gridAffine i j`: the affine map which gives the homeomorphism on the
  simplices of the square with lower left vertex in the column `i` and the row `j`.

## Main results

* `AbstractSimplicialComplex.exists_torusGridHomeomorph_eq`: the homeomorphism on a closed simplex.
* `AbstractSimplicialComplex.torusGrid_hasMFDerivWithinAt_apply`: its derivatives within a closed
  simplex, on the vectors tangent to the simplex.
* `AbstractSimplicialComplex.torusGridHomeomorph_smooth`: the homeomorphism is smooth on every
  closed simplex, with injective differential.
-/

open Set Topology
open scoped Manifold

namespace AbstractSimplicialComplex

open Manifold.FlatTorus

/-! ### The vertices of the grid -/

/-- The vertex of the grid in the column `i` and the row `j`. -/
def gridVertex (i j : Fin 3) : Fin 9 := ⟨3 * (i : ℕ) + (j : ℕ), by omega⟩

/-- The column of a vertex of the grid. -/
def gridCol (k : Fin 9) : Fin 3 := ⟨(k : ℕ) / 3, by omega⟩

/-- The row of a vertex of the grid. -/
def gridRow (k : Fin 9) : Fin 3 := ⟨(k : ℕ) % 3, by omega⟩

/-- The column of the vertex of the grid in the column `i` and the row `j` is `i`. -/
theorem gridCol_gridVertex (i j : Fin 3) : gridCol (gridVertex i j) = i := by
  revert i j; decide

/-- The row of the vertex of the grid in the column `i` and the row `j` is `j`. -/
theorem gridRow_gridVertex (i j : Fin 3) : gridRow (gridVertex i j) = j := by
  revert i j; decide

/-- A vertex of the grid is the vertex in its column and its row. -/
theorem gridVertex_gridCol_gridRow (k : Fin 9) : gridVertex (gridCol k) (gridRow k) = k := by
  revert k; decide

/-- Two vertices of the grid are equal exactly when they have the same column and row. -/
theorem gridVertex_inj {i j i' j' : Fin 3} :
    gridVertex i j = gridVertex i' j' ↔ i = i' ∧ j = j' :=
  ⟨fun h => ⟨by rw [← gridCol_gridVertex i j, h, gridCol_gridVertex],
    by rw [← gridRow_gridVertex i j, h, gridRow_gridVertex]⟩, fun h => by rw [h.1, h.2]⟩

/-- A sum over the vertices of the grid is a sum over the columns and the rows. -/
theorem sum_gridVertex {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    ∑ i, ∑ j, f (gridVertex i j) = ∑ k, f k := by
  let e : Fin 3 × Fin 3 ≃ Fin 9 :=
    ⟨fun p => gridVertex p.1 p.2, fun k => (gridCol k, gridRow k),
      fun p => Prod.ext (gridCol_gridVertex _ _) (gridRow_gridVertex _ _),
      gridVertex_gridCol_gridRow⟩
  exact (Fintype.sum_prod_type fun p : Fin 3 × Fin 3 => f (gridVertex p.1 p.2)).symm.trans
    (Equiv.sum_comp e f)

/-- A sum over three indices, started at any of them. -/
theorem sum_fin_three_cyclic {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) (j : Fin 3) :
    ∑ q, f q = f j + f (j + 1) + f (j + 2) := by
  rw [Fin.sum_univ_three]
  fin_cases j
  · rfl
  · show f 0 + f 1 + f 2 = f 1 + f 2 + f 0
    abel
  · show f 0 + f 1 + f 2 = f 2 + f 0 + f 1
    abel

/-- In `Fin 3`, adding two and then one gives back the index. -/
theorem fin_three_add_two_add_one (i : Fin 3) : i + 2 + 1 = i := by revert i; decide

/-- In `Fin 3`, adding two twice is adding one. -/
theorem fin_three_add_two_add_two (i : Fin 3) : i + 2 + 2 = i + 1 := by revert i; decide

/-- In `Fin 3`, adding one and then two gives back the index. -/
theorem fin_three_add_one_add_two (i : Fin 3) : i + 1 + 2 = i := by revert i; decide

/-- One of three indices is any given one, the next or the one after. -/
theorem fin_three_cases (i c : Fin 3) : c = i ∨ c = i + 1 ∨ c = i + 2 := by
  revert i c; decide

/-! ### The weights of the columns and of the rows -/

/-- The weight of the column `i`: the sum of the coordinates at its three vertices. -/
def gridColWeight (w : Fin 9 → ℝ) (i : Fin 3) : ℝ := ∑ j, w (gridVertex i j)

/-- The weight of the row `j`: the sum of the coordinates at its three vertices. -/
def gridRowWeight (w : Fin 9 → ℝ) (j : Fin 3) : ℝ := ∑ i, w (gridVertex i j)

/-- The weights of the three columns add up to the sum of all nine coordinates. -/
theorem sum_gridColWeight (w : Fin 9 → ℝ) : ∑ i, gridColWeight w i = ∑ k, w k :=
  sum_gridVertex w

/-- The weights of the three rows add up to the sum of all nine coordinates. -/
theorem sum_gridRowWeight (w : Fin 9 → ℝ) : ∑ j, gridRowWeight w j = ∑ k, w k := by
  unfold gridRowWeight
  rw [Finset.sum_comm]
  exact sum_gridVertex w

/-- The weights of the columns depend continuously on the coordinates. -/
theorem continuous_gridColWeight : Continuous gridColWeight :=
  continuous_pi fun _ => continuous_finsetSum _ fun _ _ => continuous_apply _

/-- The weights of the rows depend continuously on the coordinates. -/
theorem continuous_gridRowWeight : Continuous gridRowWeight :=
  continuous_pi fun _ => continuous_finsetSum _ fun _ _ => continuous_apply _

/-- The weights of a family of coordinates which vanish outside the square with lower left
vertex in the column `i` and the row `j`. -/
theorem gridWeight_of_square {w : Fin 9 → ℝ} {i j : Fin 3}
    (hw : ∀ c r, (c = i + 2 ∨ r = j + 2) → w (gridVertex c r) = 0) :
    gridColWeight w i = w (gridVertex i j) + w (gridVertex i (j + 1)) ∧
    gridColWeight w (i + 1) = w (gridVertex (i + 1) j) + w (gridVertex (i + 1) (j + 1)) ∧
    gridColWeight w (i + 2) = 0 ∧
    gridRowWeight w j = w (gridVertex i j) + w (gridVertex (i + 1) j) ∧
    gridRowWeight w (j + 1) = w (gridVertex i (j + 1)) + w (gridVertex (i + 1) (j + 1)) ∧
    gridRowWeight w (j + 2) = 0 := by
  unfold gridColWeight gridRowWeight
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sum_fin_three_cyclic _ j, hw i (j + 2) (Or.inr rfl), add_zero]
  · rw [sum_fin_three_cyclic _ j, hw (i + 1) (j + 2) (Or.inr rfl), add_zero]
  · exact Finset.sum_eq_zero fun r _ => hw (i + 2) r (Or.inl rfl)
  · rw [sum_fin_three_cyclic _ i, hw (i + 2) j (Or.inl rfl), add_zero]
  · rw [sum_fin_three_cyclic _ i, hw (i + 2) (j + 1) (Or.inl rfl), add_zero]
  · exact Finset.sum_eq_zero fun c _ => hw c (j + 2) (Or.inr rfl)

/-! ### The complex -/

/-- The lower triangle of the square with lower left vertex in the column `i` and the row `j`. -/
def gridLower (i j : Fin 3) : Finset (Fin 9) :=
  {gridVertex i j, gridVertex (i + 1) j, gridVertex (i + 1) (j + 1)}

/-- The upper triangle of the square with lower left vertex in the column `i` and the row `j`. -/
def gridUpper (i j : Fin 3) : Finset (Fin 9) :=
  {gridVertex i j, gridVertex i (j + 1), gridVertex (i + 1) (j + 1)}

/-- The torus triangulated by nine squares cut along their diagonals: the complex on nine
vertices whose simplices are the nonempty sets of vertices of the eighteen triangles. -/
def torusGrid : AbstractSimplicialComplex (Fin 9) where
  faces := {s | s.Nonempty ∧ ∃ i j, s ⊆ gridLower i j ∨ s ⊆ gridUpper i j}
  isRelLowerSet_faces := by
    rintro s ⟨hs, i, j, h⟩
    exact ⟨hs, fun t hts ht => ⟨ht, i, j, h.imp hts.trans hts.trans⟩⟩
  singleton_mem k := ⟨Finset.singleton_nonempty k, gridCol k, gridRow k, Or.inl (by
    rw [Finset.singleton_subset_iff, gridLower, gridVertex_gridCol_gridRow]
    exact Finset.mem_insert_self _ _)⟩

/-- A vertex in the column `i + 2` or in the row `j + 2` is not a vertex of the lower triangle of
the square with lower left vertex in the column `i` and the row `j`. -/
theorem gridVertex_notMem_gridLower {i j c r : Fin 3} (h : c = i + 2 ∨ r = j + 2) :
    gridVertex c r ∉ gridLower i j := by
  revert i j c r; decide

/-- A vertex in the column `i + 2` or in the row `j + 2` is not a vertex of the upper triangle of
the square with lower left vertex in the column `i` and the row `j`. -/
theorem gridVertex_notMem_gridUpper {i j c r : Fin 3} (h : c = i + 2 ∨ r = j + 2) :
    gridVertex c r ∉ gridUpper i j := by
  revert i j c r; decide

/-- The vertex in the column `i + 1` and the row `j` is not a vertex of the upper triangle of the
square with lower left vertex in the column `i` and the row `j`. -/
theorem gridVertex_succ_notMem_gridUpper (i j : Fin 3) :
    gridVertex (i + 1) j ∉ gridUpper i j := by
  revert i j; decide

/-- The vertex in the column `i` and the row `j + 1` is not a vertex of the lower triangle of the
square with lower left vertex in the column `i` and the row `j`. -/
theorem gridVertex_succ_notMem_gridLower (i j : Fin 3) :
    gridVertex i (j + 1) ∉ gridLower i j := by
  revert i j; decide

/-- No triangle of the grid contains the two end points of the other diagonal of a square. -/
theorem not_mem_and_mem_gridLower (i j i' j' : Fin 3) :
    ¬ (gridVertex (i + 1) j ∈ gridLower i' j' ∧ gridVertex i (j + 1) ∈ gridLower i' j') := by
  revert i j i' j'; decide

/-- No upper triangle of the grid contains both the vertex in the column `i + 1` and the row `j` and
the vertex in the column `i` and the row `j + 1`. -/
theorem not_mem_and_mem_gridUpper (i j i' j' : Fin 3) :
    ¬ (gridVertex (i + 1) j ∈ gridUpper i' j' ∧ gridVertex i (j + 1) ∈ gridUpper i' j') := by
  revert i j i' j'; decide

/-- A family of coordinates which vanishes outside a simplex of the grid vanishes outside a
square, and at one end of its other diagonal. -/
theorem exists_square_of_mem_torusGrid {s : Finset (Fin 9)} (hs : s ∈ torusGrid.faces) :
    ∃ i j, ∀ w : Fin 9 → ℝ, (∀ k, k ∉ s → w k = 0) →
      (∀ c r, (c = i + 2 ∨ r = j + 2) → w (gridVertex c r) = 0) ∧
      (w (gridVertex (i + 1) j) = 0 ∨ w (gridVertex i (j + 1)) = 0) := by
  obtain ⟨-, i, j, h | h⟩ := hs
  · exact ⟨i, j, fun w hw => ⟨fun c r hcr => hw _ fun hk =>
      gridVertex_notMem_gridLower hcr (h hk),
      Or.inr (hw _ fun hk => gridVertex_succ_notMem_gridLower i j (h hk))⟩⟩
  · exact ⟨i, j, fun w hw => ⟨fun c r hcr => hw _ fun hk =>
      gridVertex_notMem_gridUpper hcr (h hk),
      Or.inl (hw _ fun hk => gridVertex_succ_notMem_gridUpper i j (h hk))⟩⟩

/-! ### The map to the torus -/

/-- A point of the realisation vanishes outside a square, and at one end of its other
diagonal. -/
theorem exists_square_of_mem_realization {y : Fin 9 → ℝ} (hy : y ∈ torusGrid.stdRealization) :
    ∃ i j, (∀ c r, (c = i + 2 ∨ r = j + 2) → y (gridVertex c r) = 0) ∧
      (y (gridVertex (i + 1) j) = 0 ∨ y (gridVertex i (j + 1)) = 0) := by
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.mp hy
  obtain ⟨i, j, h⟩ := exists_square_of_mem_torusGrid hs
  exact ⟨i, j, h y hys.2⟩

/-- The weights of the columns of a point of the standard simplex on the nine vertices form a point
of the standard simplex on three vertices. -/
theorem gridColWeight_mem_stdSimplex {y : Fin 9 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 9)) :
    gridColWeight y ∈ stdSimplex ℝ (Fin 3) :=
  ⟨fun _ => Finset.sum_nonneg fun _ _ => hy.1 _, (sum_gridColWeight y).trans hy.2⟩

/-- The weights of the rows of a point of the standard simplex on the nine vertices form a point of
the standard simplex on three vertices. -/
theorem gridRowWeight_mem_stdSimplex {y : Fin 9 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 9)) :
    gridRowWeight y ∈ stdSimplex ℝ (Fin 3) :=
  ⟨fun _ => Finset.sum_nonneg fun _ _ => hy.1 _, (sum_gridRowWeight y).trans hy.2⟩

/-- The weights of the columns of a point of the realisation form a point of the boundary of a
triangle. -/
theorem gridColWeight_mem_hollowTriangle {y : Fin 9 → ℝ} (hy : y ∈ torusGrid.stdRealization) :
    gridColWeight y ∈ hollowTriangle.stdRealization := by
  obtain ⟨i, j, hw, -⟩ := exists_square_of_mem_realization hy
  have hs := gridColWeight_mem_stdSimplex (torusGrid.realization_subset_stdSimplex hy)
  refine mem_hollowTriangle_of_eq_zero hs.1 ?_ (i + 2) (gridWeight_of_square hw).2.2.1
  have h := hs.2
  rwa [Fin.sum_univ_three] at h

/-- The weights of the rows of a point of the realisation form a point of the boundary of a
triangle. -/
theorem gridRowWeight_mem_hollowTriangle {y : Fin 9 → ℝ} (hy : y ∈ torusGrid.stdRealization) :
    gridRowWeight y ∈ hollowTriangle.stdRealization := by
  obtain ⟨i, j, hw, -⟩ := exists_square_of_mem_realization hy
  have hs := gridRowWeight_mem_stdSimplex (torusGrid.realization_subset_stdSimplex hy)
  refine mem_hollowTriangle_of_eq_zero hs.1 ?_ (j + 2) (gridWeight_of_square hw).2.2.2.2.2
  have h := hs.2
  rwa [Fin.sum_univ_three] at h

/-- The map from the realisation of the grid to the torus: its two coordinates are the angles of
the weights of the columns and of the rows. -/
noncomputable def torusGridToTorus (y : torusGrid.stdRealization) : Manifold.FlatTorus 2 :=
  proj (WithLp.toLp 2
    ![hollowTriangleAngle (gridColWeight y.1), hollowTriangleAngle (gridRowWeight y.1)])

/-- The map from the realisation of the grid to the torus is continuous. -/
theorem continuous_torusGridToTorus : Continuous torusGridToTorus := by
  refine continuous_pi fun m => ?_
  fin_cases m
  · exact hollowTriangleToCircle.continuous.comp
      (Continuous.subtype_mk (continuous_gridColWeight.comp continuous_subtype_val)
        fun y : torusGrid.stdRealization => gridColWeight_mem_hollowTriangle y.2)
  · exact hollowTriangleToCircle.continuous.comp
      (Continuous.subtype_mk (continuous_gridRowWeight.comp continuous_subtype_val)
        fun y : torusGrid.stdRealization => gridRowWeight_mem_hollowTriangle y.2)

/-- The affine map which gives the homeomorphism onto the torus on the simplices of the square
with lower left vertex in the column `i` and the row `j`: the vertices of the square go to the
points `(i / 3, j / 3)`, `((i + 1) / 3, j / 3)`, `(i / 3, (j + 1) / 3)` and
`((i + 1) / 3, (j + 1) / 3)` of the plane. -/
noncomputable def gridAffine (i j : Fin 3) (w : Fin 9 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![((i : ℕ) + gridColWeight w (i + 1)) / 3, ((j : ℕ) + gridRowWeight w (j + 1)) / 3]

/-- On the closed edge opposite to the vertex `i + 2`, the angle of a point with barycentric
coordinates `x` is `(i + x (i + 1)) / 3`. -/
theorem hollowTriangleEdgeAngle_add_two (i : Fin 3) (x : Fin 3 → ℝ) :
    hollowTriangleEdgeAngle (i + 2) x = ((i : ℕ) + x (i + 1)) / 3 := by
  unfold hollowTriangleEdgeAngle
  rw [fin_three_add_two_add_one, fin_three_add_two_add_two]

/-- On the points whose weights vanish in the column `i + 2` and in the row `j + 2`, the map to
the torus is the affine map `gridAffine i j` followed by the projection of the plane. -/
theorem torusGridToTorus_eq (y : torusGrid.stdRealization) {i j : Fin 3}
    (hc : gridColWeight y.1 (i + 2) = 0) (hr : gridRowWeight y.1 (j + 2) = 0) :
    torusGridToTorus y = proj (gridAffine i j y.1) := by
  have hy := torusGrid.realization_subset_stdSimplex y.2
  have h1 := angle_eq_angle_iff.1
    (angle_hollowTriangleAngle (gridColWeight_mem_stdSimplex hy) hc)
  have h2 := angle_eq_angle_iff.1
    (angle_hollowTriangleAngle (gridRowWeight_mem_stdSimplex hy) hr)
  rw [hollowTriangleEdgeAngle_add_two] at h1 h2
  unfold torusGridToTorus gridAffine
  rw [proj_eq_proj_iff]
  intro m
  fin_cases m
  · exact h1
  · exact h2

/-! ### The map to the torus is a bijection -/

/-- A point of the boundary of a triangle has a positive coordinate such that the coordinate two
steps further vanishes. -/
theorem exists_pos_of_mem_hollowTriangle {x : Fin 3 → ℝ} (hx : x ∈ hollowTriangle.stdRealization) :
    ∃ i, 0 < x i ∧ x (i + 2) = 0 := by
  obtain ⟨j, hj⟩ := exists_eq_zero_of_mem_hollowTriangle hx
  have h0 := nonneg_of_mem_hollowTriangle hx
  have hsum := (hollowTriangle.realization_subset_stdSimplex hx).2
  rw [sum_fin_three_cyclic x j] at hsum
  by_cases h : x (j + 1) = 0
  · refine ⟨j + 2, by linarith, ?_⟩
    rw [fin_three_add_two_add_two]
    exact h
  · refine ⟨j + 1, lt_of_le_of_ne (h0 _) (Ne.symm h), ?_⟩
    rw [fin_three_add_one_add_two]
    exact hj

/-- The index of a positive coordinate followed two steps later by a vanishing one is unique. -/
theorem eq_of_pos_of_eq_zero {x : Fin 3 → ℝ} {i i' : Fin 3} (hi : 0 < x i)
    (hi2 : x (i + 2) = 0) (hi' : 0 < x i') (hi2' : x (i' + 2) = 0) : i = i' := by
  rcases fin_three_cases i i' with h | h | h
  · exact h.symm
  · exfalso
    rw [h, fin_three_add_one_add_two] at hi2'
    linarith
  · exfalso
    rw [h] at hi'
    linarith

/-- A point of the realisation whose weights vanish in the column `i + 2` and in the row `j + 2`
vanishes outside the square with lower left vertex in the column `i` and the row `j`, and at
one end of the other diagonal of this square. -/
theorem square_of_gridWeight_eq_zero {y : Fin 9 → ℝ} (hy : y ∈ torusGrid.stdRealization)
    {i j : Fin 3} (hc : gridColWeight y (i + 2) = 0) (hr : gridRowWeight y (j + 2) = 0) :
    (∀ c r, (c = i + 2 ∨ r = j + 2) → y (gridVertex c r) = 0) ∧
      (y (gridVertex (i + 1) j) = 0 ∨ y (gridVertex i (j + 1)) = 0) := by
  have h0 := (torusGrid.realization_subset_stdSimplex hy).1
  refine ⟨?_, ?_⟩
  · rintro c r (rfl | rfl)
    · exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => h0 _).1 hc r (Finset.mem_univ r)
    · exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => h0 _).1 hr c (Finset.mem_univ c)
  · obtain ⟨s, hs, hys⟩ := mem_iUnion₂.mp hy
    by_contra hne
    push Not at hne
    have h1 : gridVertex (i + 1) j ∈ s := by
      by_contra hk
      exact hne.1 (hys.2 _ hk)
    have h2 : gridVertex i (j + 1) ∈ s := by
      by_contra hk
      exact hne.2 (hys.2 _ hk)
    obtain ⟨-, i', j', h | h⟩ := hs
    · exact not_mem_and_mem_gridLower i j i' j' ⟨h h1, h h2⟩
    · exact not_mem_and_mem_gridUpper i j i' j' ⟨h h1, h h2⟩

/-- A point of the realisation is determined by the weights of its columns and rows. -/
theorem eq_of_gridWeight_eq {y y' : Fin 9 → ℝ} (hy : y ∈ torusGrid.stdRealization)
    (hy' : y' ∈ torusGrid.stdRealization) (hc : gridColWeight y = gridColWeight y')
    (hr : gridRowWeight y = gridRowWeight y') : y = y' := by
  have h0 := (torusGrid.realization_subset_stdSimplex hy).1
  have h0' := (torusGrid.realization_subset_stdSimplex hy').1
  obtain ⟨i, -, hi2⟩ := exists_pos_of_mem_hollowTriangle (gridColWeight_mem_hollowTriangle hy)
  obtain ⟨j, -, hj2⟩ := exists_pos_of_mem_hollowTriangle (gridRowWeight_mem_hollowTriangle hy)
  obtain ⟨hw, hd⟩ := square_of_gridWeight_eq_zero hy hi2 hj2
  obtain ⟨hw', hd'⟩ := square_of_gridWeight_eq_zero hy' (hc ▸ hi2) (hr ▸ hj2)
  obtain ⟨a1, a2, -, b1, b2, -⟩ := gridWeight_of_square hw
  obtain ⟨a1', a2', -, b1', b2', -⟩ := gridWeight_of_square hw'
  rw [hc] at a1 a2
  rw [hr] at b1 b2
  have key : y (gridVertex i j) = y' (gridVertex i j) ∧
      y (gridVertex (i + 1) j) = y' (gridVertex (i + 1) j) ∧
      y (gridVertex i (j + 1)) = y' (gridVertex i (j + 1)) ∧
      y (gridVertex (i + 1) (j + 1)) = y' (gridVertex (i + 1) (j + 1)) := by
    have n1 := h0 (gridVertex (i + 1) j)
    have n2 := h0 (gridVertex i (j + 1))
    have n1' := h0' (gridVertex (i + 1) j)
    have n2' := h0' (gridVertex i (j + 1))
    rcases hd with h | h <;> rcases hd' with h' | h' <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  funext k
  rw [← gridVertex_gridCol_gridRow k]
  rcases fin_three_cases i (gridCol k) with h | h | h <;>
    rcases fin_three_cases j (gridRow k) with h' | h' | h' <;> rw [h, h']
  · exact key.1
  · exact key.2.2.1
  · rw [hw _ _ (Or.inr rfl), hw' _ _ (Or.inr rfl)]
  · exact key.2.1
  · exact key.2.2.2
  · rw [hw _ _ (Or.inr rfl), hw' _ _ (Or.inr rfl)]
  · rw [hw _ _ (Or.inl rfl), hw' _ _ (Or.inl rfl)]
  · rw [hw _ _ (Or.inl rfl), hw' _ _ (Or.inl rfl)]
  · rw [hw _ _ (Or.inl rfl), hw' _ _ (Or.inl rfl)]

/-- The map from the realisation of the grid to the torus is injective. -/
theorem torusGridToTorus_injective : Function.Injective torusGridToTorus := by
  intro y y' h
  have h1 : hollowTriangleToTorus ⟨gridColWeight y.1, gridColWeight_mem_hollowTriangle y.2⟩ =
      hollowTriangleToTorus ⟨gridColWeight y'.1, gridColWeight_mem_hollowTriangle y'.2⟩ :=
    funext fun _ => congrFun h 0
  have h2 : hollowTriangleToTorus ⟨gridRowWeight y.1, gridRowWeight_mem_hollowTriangle y.2⟩ =
      hollowTriangleToTorus ⟨gridRowWeight y'.1, gridRowWeight_mem_hollowTriangle y'.2⟩ :=
    funext fun _ => congrFun h 1
  exact Subtype.ext (eq_of_gridWeight_eq y.2 y'.2
    (congrArg Subtype.val (hollowTriangleToTorus_injective h1))
    (congrArg Subtype.val (hollowTriangleToTorus_injective h2)))

/-- For the vector with the single coordinate `a` at the vertex in the column `c` and the row `r`,
the weight of the column `c'` is `a` if `c' = c` and `0` otherwise. -/
theorem gridColWeight_single (c r : Fin 3) (a : ℝ) (c' : Fin 3) :
    gridColWeight (Pi.single (gridVertex c r) a) c' = if c' = c then a else 0 := by
  unfold gridColWeight
  simp only [Pi.single_apply, gridVertex_inj]
  split_ifs with h
  · rw [Finset.sum_eq_single r (fun b _ hb => if_neg fun hh => hb hh.2)
      (fun hh => absurd (Finset.mem_univ r) hh), if_pos ⟨h, rfl⟩]
  · exact Finset.sum_eq_zero fun b _ => if_neg fun hh => h hh.1

/-- For the vector with the single coordinate `a` at the vertex in the column `c` and the row `r`,
the weight of the row `r'` is `a` if `r' = r` and `0` otherwise. -/
theorem gridRowWeight_single (c r : Fin 3) (a : ℝ) (r' : Fin 3) :
    gridRowWeight (Pi.single (gridVertex c r) a) r' = if r' = r then a else 0 := by
  unfold gridRowWeight
  simp only [Pi.single_apply, gridVertex_inj]
  split_ifs with h
  · rw [Finset.sum_eq_single c (fun b _ hb => if_neg fun hh => hb hh.1)
      (fun hh => absurd (Finset.mem_univ c) hh), if_pos ⟨rfl, h⟩]
  · exact Finset.sum_eq_zero fun b _ => if_neg fun hh => h hh.2

/-- The weights of the columns are additive in the coordinates. -/
theorem gridColWeight_add (w w' : Fin 9 → ℝ) :
    gridColWeight (w + w') = gridColWeight w + gridColWeight w' :=
  funext fun _ => Finset.sum_add_distrib

/-- The weights of the rows are additive in the coordinates. -/
theorem gridRowWeight_add (w w' : Fin 9 → ℝ) :
    gridRowWeight (w + w') = gridRowWeight w + gridRowWeight w' :=
  funext fun _ => Finset.sum_add_distrib

/-- The weights of the columns commute with multiplication of the coordinates by a real number. -/
theorem gridColWeight_smul (a : ℝ) (w : Fin 9 → ℝ) :
    gridColWeight (a • w) = a • gridColWeight w :=
  funext fun _ => (Finset.mul_sum _ _ _).symm

/-- The weights of the rows commute with multiplication of the coordinates by a real number. -/
theorem gridRowWeight_smul (a : ℝ) (w : Fin 9 → ℝ) :
    gridRowWeight (a • w) = a • gridRowWeight w :=
  funext fun _ => (Finset.mul_sum _ _ _).symm

/-- A combination of three vertices of a simplex, with non-negative coefficients of sum one, is a
point of the closed simplex. -/
theorem single_add_mem_closedFace {s : Finset (Fin 9)} {k₁ k₂ k₃ : Fin 9} (h₁ : k₁ ∈ s)
    (h₂ : k₂ ∈ s) (h₃ : k₃ ∈ s) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (habc : a + b + c = 1) :
    (Pi.single k₁ a + Pi.single k₂ b + Pi.single k₃ c : Fin 9 → ℝ) ∈ closedFace s := by
  refine ⟨⟨fun k => ?_, ?_⟩, fun k hk => ?_⟩
  · have key : ∀ (k' : Fin 9) (a' : ℝ), 0 ≤ a' →
        (0 : ℝ) ≤ (Pi.single k' a' : Fin 9 → ℝ) k := fun k' a' ha' => by
      rw [Pi.single_apply]
      split_ifs
      · exact ha'
      · exact le_rfl
    exact add_nonneg (add_nonneg (key _ _ ha) (key _ _ hb)) (key _ _ hc)
  · simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      if_true]
    exact habc
  · have e₁ : k ≠ k₁ := fun h => hk (h ▸ h₁)
    have e₂ : k ≠ k₂ := fun h => hk (h ▸ h₂)
    have e₃ : k ≠ k₃ := fun h => hk (h ▸ h₃)
    simp [e₁, e₂, e₃]

/-- Every real number is, up to an integer, a third of the sum of one of the numbers `0`, `1`,
`2` and a number between `0` and `1`. -/
theorem exists_fin_three_add (θ : ℝ) :
    ∃ (i : Fin 3) (s : ℝ) (n : ℤ), 0 ≤ s ∧ s ≤ 1 ∧ (((i : ℕ) : ℝ) + s) / 3 - θ = n := by
  have hm0 : 0 ≤ ⌊3 * θ⌋ % 3 := Int.emod_nonneg _ (by norm_num)
  have hm3 : ⌊3 * θ⌋ % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
  refine ⟨⟨(⌊3 * θ⌋ % 3).toNat, by omega⟩, 3 * θ - ⌊3 * θ⌋, -(⌊3 * θ⌋ / 3),
    by linarith [Int.floor_le (3 * θ)], by linarith [Int.lt_floor_add_one (3 * θ)], ?_⟩
  have h1 : (((⌊3 * θ⌋ % 3).toNat : ℕ) : ℝ) = ((⌊3 * θ⌋ % 3 : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hm0]
  have h2 : ((⌊3 * θ⌋ : ℤ) : ℝ) = 3 * ((⌊3 * θ⌋ / 3 : ℤ) : ℝ) + ((⌊3 * θ⌋ % 3 : ℤ) : ℝ) := by
    rw [← Int.cast_ofNat (R := ℝ), ← Int.cast_mul, ← Int.cast_add, Int.mul_ediv_add_emod]
  show ((((⌊3 * θ⌋ % 3).toNat : ℕ) : ℝ) + (3 * θ - ⌊3 * θ⌋)) / 3 - θ = ((-(⌊3 * θ⌋ / 3) : ℤ) : ℝ)
  rw [h1, h2]
  push_cast
  ring

/-- The map to the torus at a combination of three vertices of a simplex of the square with lower
left vertex in the column `i` and the row `j`. -/
theorem torusGridToTorus_single_add {i j : Fin 3} {s : Finset (Fin 9)}
    (hs : s ∈ torusGrid.faces) {y : Fin 9 → ℝ} (hy : y ∈ closedFace s)
    (hc : gridColWeight y (i + 2) = 0) (hr : gridRowWeight y (j + 2) = 0)
    (x : EuclideanSpace ℝ (Fin 2))
    (h0 : ∃ n : ℤ, (((i : ℕ) : ℝ) + gridColWeight y (i + 1)) / 3 - x 0 = n)
    (h1 : ∃ n : ℤ, (((j : ℕ) : ℝ) + gridRowWeight y (j + 1)) / 3 - x 1 = n) :
    torusGridToTorus ⟨y, torusGrid.closedFace_subset_realization hs hy⟩ = proj x := by
  rw [torusGridToTorus_eq _ hc hr, eq_comm, proj_eq_proj_iff]
  intro m
  fin_cases m
  · exact h0
  · exact h1

/-- In `Fin 3`, an index plus one is not the index. -/
theorem fin_three_add_one_ne (i : Fin 3) : i + 1 ≠ i := by revert i; decide

/-- In `Fin 3`, an index plus two is not the index. -/
theorem fin_three_add_two_ne (i : Fin 3) : i + 2 ≠ i := by revert i; decide

/-- In `Fin 3`, an index plus two is not the index plus one. -/
theorem fin_three_add_two_ne_add_one (i : Fin 3) : i + 2 ≠ i + 1 := by revert i; decide

/-- The map from the realisation of the grid to the torus is surjective. -/
theorem torusGridToTorus_surjective : Function.Surjective torusGridToTorus := by
  intro q
  obtain ⟨x, rfl⟩ := proj_surjective q
  obtain ⟨i, s, n, hs0, hs1, hn⟩ := exists_fin_three_add (x 0)
  obtain ⟨j, t, m, ht0, ht1, hm⟩ := exists_fin_three_add (x 1)
  have e1 := fin_three_add_one_ne i
  have e2 := fin_three_add_two_ne i
  have e3 := fin_three_add_two_ne_add_one i
  have f1 := fin_three_add_one_ne j
  have f2 := fin_three_add_two_ne j
  have f3 := fin_three_add_two_ne_add_one j
  by_cases hst : t ≤ s
  · have hface : gridLower i j ∈ torusGrid.faces :=
      ⟨⟨_, Finset.mem_insert_self _ _⟩, i, j, Or.inl subset_rfl⟩
    have hy := single_add_mem_closedFace (s := gridLower i j) (k₁ := gridVertex i j)
      (k₂ := gridVertex (i + 1) j) (k₃ := gridVertex (i + 1) (j + 1))
      (by simp [gridLower]) (by simp [gridLower]) (by simp [gridLower])
      (a := 1 - s) (b := s - t) (c := t) (by linarith) (by linarith) ht0 (by ring)
    refine ⟨⟨_, torusGrid.closedFace_subset_realization hface hy⟩,
      torusGridToTorus_single_add (i := i) (j := j) hface hy ?_ ?_ x ⟨n, ?_⟩ ⟨m, ?_⟩⟩
    · simp [gridColWeight_add, gridColWeight_single, e2, e3]
    · simp [gridRowWeight_add, gridRowWeight_single, f2, f3]
    · rw [← hn]
      simp [gridColWeight_add, gridColWeight_single, e1]
    · rw [← hm]
      simp [gridRowWeight_add, gridRowWeight_single, f1]
  · have hface : gridUpper i j ∈ torusGrid.faces :=
      ⟨⟨_, Finset.mem_insert_self _ _⟩, i, j, Or.inr subset_rfl⟩
    have hy := single_add_mem_closedFace (s := gridUpper i j) (k₁ := gridVertex i j)
      (k₂ := gridVertex i (j + 1)) (k₃ := gridVertex (i + 1) (j + 1))
      (by simp [gridUpper]) (by simp [gridUpper]) (by simp [gridUpper])
      (a := 1 - t) (b := t - s) (c := s) (by linarith) (by linarith) hs0 (by ring)
    refine ⟨⟨_, torusGrid.closedFace_subset_realization hface hy⟩,
      torusGridToTorus_single_add (i := i) (j := j) hface hy ?_ ?_ x ⟨n, ?_⟩ ⟨m, ?_⟩⟩
    · simp [gridColWeight_add, gridColWeight_single, e2, e3]
    · simp [gridRowWeight_add, gridRowWeight_single, f2, f3]
    · rw [← hn]
      simp [gridColWeight_add, gridColWeight_single, e1]
    · rw [← hm]
      simp [gridRowWeight_add, gridRowWeight_single, f1]

/-- The homeomorphism from the realisation of the grid onto the torus `ℝ² / ℤ²`. -/
noncomputable def torusGridHomeomorph : torusGrid.stdRealization ≃ₜ Manifold.FlatTorus 2 :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨torusGridToTorus_injective, torusGridToTorus_surjective⟩)
    continuous_torusGridToTorus

/-- The homeomorphism from the realisation of the grid onto the torus is the map `torusGridToTorus`.
-/
theorem torusGridHomeomorph_apply (y : torusGrid.stdRealization) :
    torusGridHomeomorph y = torusGridToTorus y := rfl

/-! ### The homeomorphism on a closed simplex, and its derivatives -/

/-- The linear part of the affine maps `gridAffine i j`: a vector is sent to a third of its
weights in the column `i + 1` and in the row `j + 1`. -/
noncomputable def gridLinear (i j : Fin 3) : (Fin 9 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 ![gridColWeight v (i + 1) / 3, gridRowWeight v (j + 1) / 3]
      map_add' := fun v w => by
        ext m
        fin_cases m
        · simp [gridColWeight_add, add_div]
        · simp [gridRowWeight_add, add_div]
      map_smul' := fun a v => by
        ext m
        fin_cases m
        · simp [gridColWeight_smul, mul_div_assoc]
        · simp [gridRowWeight_smul, mul_div_assoc] }

/-- The linear map `gridLinear i j` takes a vector `v` to the point of the plane whose coordinates
are a third of the weight of `v` in the column `i + 1` and a third of its weight in the row `j + 1`.
-/
theorem gridLinear_apply (i j : Fin 3) (v : Fin 9 → ℝ) :
    gridLinear i j v =
      WithLp.toLp 2 ![gridColWeight v (i + 1) / 3, gridRowWeight v (j + 1) / 3] := rfl

/-- The affine map `gridAffine i j` is the linear map `gridLinear i j` followed by the translation
by the point `(i / 3, j / 3)` of the plane. -/
theorem gridAffine_eq (i j : Fin 3) (w : Fin 9 → ℝ) :
    gridAffine i j w =
      gridLinear i j w + WithLp.toLp 2 ![(((i : ℕ) : ℝ)) / 3, (((j : ℕ) : ℝ)) / 3] := by
  rw [gridLinear_apply]
  ext m
  fin_cases m
  · simp [gridAffine, add_div, add_comm]
  · simp [gridAffine, add_div, add_comm]

/-- The affine map `gridAffine i j` has the derivative `gridLinear i j` at every point. -/
theorem hasFDerivAt_gridAffine (i j : Fin 3) (y : Fin 9 → ℝ) :
    HasFDerivAt (gridAffine i j) (gridLinear i j) y := by
  have h := ((gridLinear i j).hasFDerivAt (x := y)).add_const
    (WithLp.toLp 2 ![(((i : ℕ) : ℝ)) / 3, (((j : ℕ) : ℝ)) / 3])
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => gridAffine_eq i j w)

/-- The affine map `gridAffine i j` followed by the projection of the plane is a smooth map to
the torus. -/
theorem contMDiff_proj_gridAffine (i j : Fin 3) (n : WithTop ℕ∞) :
    ContMDiff 𝓘(ℝ, Fin 9 → ℝ) (𝓡 2) n (fun w : Fin 9 → ℝ => proj (gridAffine i j w)) := by
  have h : ContDiff ℝ n (gridAffine i j) := by
    have h1 : gridAffine i j = fun w => gridLinear i j w +
        WithLp.toLp 2 ![(((i : ℕ) : ℝ)) / 3, (((j : ℕ) : ℝ)) / 3] :=
      funext fun w => gridAffine_eq i j w
    rw [h1]
    exact (gridLinear i j).contDiff.add contDiff_const
  exact (contMDiff_proj (d := 2) n).comp h.contMDiff

/-- A vector which vanishes outside a square and at one end of its other diagonal, whose
coordinates have sum zero and which is killed by the linear part of the affine map of the square,
is zero. -/
theorem eq_zero_of_gridLinear_eq_zero {i j : Fin 3} {v : Fin 9 → ℝ}
    (hw : ∀ c r, (c = i + 2 ∨ r = j + 2) → v (gridVertex c r) = 0)
    (hd : v (gridVertex (i + 1) j) = 0 ∨ v (gridVertex i (j + 1)) = 0) (hsum : ∑ k, v k = 0)
    (h : gridLinear i j v = 0) : v = 0 := by
  obtain ⟨a1, a2, a3, -, b2, -⟩ := gridWeight_of_square hw
  have hc : gridColWeight v (i + 1) = 0 := by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h
    simpa [gridLinear_apply] using this
  have hr : gridRowWeight v (j + 1) = 0 := by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h
    simpa [gridLinear_apply] using this
  rw [← sum_gridColWeight, sum_fin_three_cyclic _ i, a3, add_zero, hc, add_zero] at hsum
  rw [hc] at a2
  rw [hr] at b2
  rw [hsum] at a1
  have key : v (gridVertex i j) = 0 ∧ v (gridVertex (i + 1) j) = 0 ∧
      v (gridVertex i (j + 1)) = 0 ∧ v (gridVertex (i + 1) (j + 1)) = 0 := by
    rcases hd with h' | h' <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  funext k
  rw [← gridVertex_gridCol_gridRow k]
  rcases fin_three_cases i (gridCol k) with h1 | h1 | h1 <;>
    rcases fin_three_cases j (gridRow k) with h2 | h2 | h2 <;> rw [h1, h2]
  · exact key.1
  · exact key.2.2.1
  · exact hw _ _ (Or.inr rfl)
  · exact key.2.1
  · exact key.2.2.2
  · exact hw _ _ (Or.inr rfl)
  · exact hw _ _ (Or.inl rfl)
  · exact hw _ _ (Or.inl rfl)
  · exact hw _ _ (Or.inl rfl)

/-- **The homeomorphism on a closed simplex.**  For every simplex `s` of the grid there is a
square, with lower left vertex in the column `i` and the row `j`, such that the homeomorphism
onto the torus is on the closed simplex `s` the affine map `gridAffine i j` followed by the
projection of the plane, and such that the linear part of this affine map is injective on the
vectors tangent to `s`. -/
theorem exists_torusGridHomeomorph_eq {s : Finset (Fin 9)} (hs : s ∈ torusGrid.faces) :
    ∃ i j, (∀ y : torusGrid.stdRealization, (y : Fin 9 → ℝ) ∈ closedFace s →
        torusGridHomeomorph y = proj (gridAffine i j y)) ∧
      ∀ v : Fin 9 → ℝ, (∀ k, k ∉ s → v k = 0) → ∑ k, v k = 0 → gridLinear i j v = 0 → v = 0 := by
  obtain ⟨i, j, h⟩ := exists_square_of_mem_torusGrid hs
  refine ⟨i, j, fun y hy => ?_, fun v hv hsum hL => ?_⟩
  · obtain ⟨-, -, a3, -, -, b3⟩ := gridWeight_of_square (h y hy.2).1
    exact torusGridToTorus_eq y a3 b3
  · exact eq_zero_of_gridLinear_eq_zero (h v hv).1 (h v hv).2 hsum hL

/-- A derivative within a closed simplex of the grid, of a map which agrees on this simplex with
the affine map `gridAffine i j` followed by the projection of the plane, takes a vector tangent
to the simplex to its image under the linear part of the affine map. -/
theorem torusGrid_hasMFDerivWithinAt_apply {s : Finset (Fin 9)} {i j : Fin 3}
    {g : (Fin 9 → ℝ) → Manifold.FlatTorus 2}
    (hg : ∀ w ∈ closedFace s, g w = proj (gridAffine i j w))
    {y : Fin 9 → ℝ} (hy : y ∈ closedFace s)
    {L : TangentSpace 𝓘(ℝ, Fin 9 → ℝ) y →L[ℝ] TangentSpace (𝓡 2) (g y)}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, Fin 9 → ℝ) (𝓡 2) g (closedFace s) y L)
    {v : Fin 9 → ℝ} (hv : ∀ k, k ∉ s → v k = 0) (hsum : ∑ k, v k = 0) :
    L v = gridLinear i j v :=
  hasMFDerivWithinAt_closedFace_apply hL hg
    (hasFDerivAt_gridAffine i j y).hasFDerivWithinAt hy hv hsum

/-- **The homeomorphism from the grid onto the torus is smooth on every closed simplex, with
injective differential there**: on the closed simplex `s` it agrees with a smooth map `g` defined
on the whole space of barycentric coordinates, every derivative of which within the closed simplex
is injective on the vectors tangent to the simplex. -/
theorem torusGridHomeomorph_smooth (n : WithTop ℕ∞) {s : Finset (Fin 9)}
    (hs : s ∈ torusGrid.faces) :
    ∃ g : (Fin 9 → ℝ) → Manifold.FlatTorus 2,
      (∀ y : torusGrid.stdRealization, (y : Fin 9 → ℝ) ∈ closedFace s →
        g y = torusGridHomeomorph y) ∧
      ContMDiffOn 𝓘(ℝ, Fin 9 → ℝ) (𝓡 2) n g (closedFace s) ∧
      ∀ y ∈ closedFace s, ∀ L : TangentSpace 𝓘(ℝ, Fin 9 → ℝ) y →L[ℝ] TangentSpace (𝓡 2) (g y),
        HasMFDerivWithinAt 𝓘(ℝ, Fin 9 → ℝ) (𝓡 2) g (closedFace s) y L →
        ∀ v : Fin 9 → ℝ, (∀ k, k ∉ s → v k = 0) → ∑ k, v k = 0 → L v = 0 → v = 0 := by
  obtain ⟨i, j, h1, h2⟩ := exists_torusGridHomeomorph_eq hs
  have hg : ∀ w ∈ closedFace s, proj (gridAffine i j w) = proj (gridAffine i j w) :=
    fun _ _ => rfl
  refine ⟨fun w => proj (gridAffine i j w), fun y hy => (h1 y hy).symm,
    (contMDiff_proj_gridAffine i j n).contMDiffOn, fun y hy L hL v hv hsum hLv => ?_⟩
  refine h2 v hv hsum ?_
  rw [← torusGrid_hasMFDerivWithinAt_apply hg hy hL hv hsum]
  exact hLv

end AbstractSimplicialComplex

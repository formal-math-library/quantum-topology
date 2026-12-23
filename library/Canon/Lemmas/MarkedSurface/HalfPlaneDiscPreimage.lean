/-
Discs about points of the closed half-plane, and the parts of the model curves over them.
-/
import Canon.Lemmas.MarkedSurface.HalfPlaneDistances

/-!
# The parts of the model curves over discs of the closed half-plane

For tests about the pieces which a disc about a point cuts out of a curve through that point:
the sets of the points of the closed half-plane within a given distance of a point are read in
the identity chart, and the parts over such sets of the half circle from `south` to `north` and
of the round circle run twice are computed, with their connected components.

## Main results

* `Manifold.HalfPlane.exists_chart_dist_le`: the set of the points within distance `r` of `p` is
  the part of a closed ball read in a chart of the smooth structure of the closed half-plane.
* `Manifold.HalfPlane.semicircle_mem_pair_of_mem_boundary`,
  `Manifold.HalfPlane.semicircle_notMem_pair_of_mem_interior`: the half circle passes through
  `south` and `north` at its two ends only.
* `Manifold.HalfPlane.preimage_semicircle_south_one`: the part of the half circle within
  distance `1` of `south` is its first third.
* `Manifold.HalfPlane.eq_of_mem_connectedComponentIn_doubleCircle`: in the part of the doubled
  circle within distance `1` of its point `1 + a`, the two parameters `1` and `-1` over that
  point lie in different connected components.
-/

open Set
open scoped Manifold ContDiff Real

namespace Manifold.HalfPlane

/-- In the identity chart of the closed half-plane, which belongs to its smooth structure, the
set of the points within distance `r` of a point `p` is the set of the points with coordinates in
the closed ball of radius `r` about the coordinates of `p`; the part of that ball in the model
domain lies in the image of the chart. -/
theorem exists_chart_dist_le (p : EuclideanHalfSpace 2) (r : ℝ) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ (EuclideanHalfSpace 2), p ∈ e.source ∧
      Metric.closedBall ((𝓡∂ 2) (e p)) r ∩ range (𝓡∂ 2) ⊆ (𝓡∂ 2) '' e.target ∧
      {q : EuclideanHalfSpace 2 | dist q.val p.val ≤ r} =
        e.source ∩ (fun q => (𝓡∂ 2) (e q)) ⁻¹' Metric.closedBall ((𝓡∂ 2) (e p)) r := by
  refine ⟨OpenPartialHomeomorph.refl _, ?_, mem_univ p, ?_, ?_⟩
  · have := IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ 2) (n := ∞) p
    rwa [chartAt_self_eq] at this
  · rintro y ⟨-, q, rfl⟩
    exact ⟨q, mem_univ q, rfl⟩
  · ext q
    simp [Metric.mem_closedBall]

/-- The half circle sends the two end points of the interval to `south` and `north`. -/
theorem semicircle_mem_pair_of_mem_boundary {t : Icc (0 : ℝ) 1}
    (ht : t ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1)) :
    semicircle t ∈ ({south, north} : Set (EuclideanHalfSpace 2)) := by
  rw [boundary_Icc] at ht
  rcases ht with rfl | rfl
  · rw [semicircle_bot]
    exact mem_insert _ _
  · rw [semicircle_top]
    exact mem_insert_of_mem _ rfl

/-- The half circle sends no interior point of the interval to `south` or to `north`: these
two points lie on the boundary line, which the half circle meets at its ends only. -/
theorem semicircle_notMem_pair_of_mem_interior {t : Icc (0 : ℝ) 1}
    (ht : t ∈ (𝓡∂ 1).interior (Icc (0 : ℝ) 1)) :
    semicircle t ∉ ({south, north} : Set (EuclideanHalfSpace 2)) := by
  obtain ⟨ht0, ht1⟩ := (mem_interior_Icc_iff t).1 ht
  intro h
  refine semicircle_notMem_boundary t ht0 ht1 ((mem_boundary_euclideanHalfSpace_iff _).2 ?_)
  rcases h with h | h
  · rw [h]
    exact val_south_zero
  · rw [h]
    exact val_north_zero

/-- The unit circle has no boundary point. -/
theorem notMem_boundary_circle (z : Circle) : z ∉ (𝓡 1).boundary Circle := by
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
  exact notMem_empty z

/-- Every point of the half circle from `south` to `north` is at distance `1` from the
origin. -/
theorem dist_semicircle_origin (t : Icc (0 : ℝ) 1) : dist (semicircle t).val origin.val = 1 := by
  have h : dist (semicircle t).val origin.val ^ 2 = 1 := by
    rw [dist_sq_eq]
    change (semicirclePath t 0 - origin.val 0) ^ 2 + (semicirclePath t 1 - origin.val 1) ^ 2 = _
    rw [semicirclePath_apply_zero, semicirclePath_apply_one]
    simp only [origin, PiLp.zero_apply]
    nlinarith [Real.sin_sq_add_cos_sq (π * t)]
  have hd := dist_nonneg (x := (semicircle t).val) (y := origin.val)
  nlinarith

/-- The whole half circle lies within distance `3` of `south`. -/
theorem preimage_semicircle_south_three :
    semicircle ⁻¹' {q : EuclideanHalfSpace 2 | dist q.val south.val ≤ 3} = univ :=
  eq_univ_of_forall fun t => (dist_semicircle_south_le t).trans (by norm_num)

/-- The part of the half circle within distance `1` of `south` is its first third. -/
theorem preimage_semicircle_south_one :
    semicircle ⁻¹' {q : EuclideanHalfSpace 2 | dist q.val south.val ≤ 1} =
      {t : Icc (0 : ℝ) 1 | (t : ℝ) ≤ 1 / 3} :=
  ext fun t => dist_semicircle_south_le_one_iff t

/-- The first third of the unit interval is connected. -/
theorem isPreconnected_setOf_le_one_third :
    IsPreconnected {t : Icc (0 : ℝ) 1 | (t : ℝ) ≤ 1 / 3} := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  convert isPreconnected_Icc (a := (0 : ℝ)) (b := 1 / 3) using 1
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t.2.1, ht⟩
  · rintro ⟨h0, h1⟩
    exact ⟨⟨u, h0, h1.trans (by norm_num)⟩, h1, rfl⟩

/-- The part of the doubled circle `z ↦ z² + a` within distance `r` of its point `1 + a`. -/
theorem preimage_doubleCircle (a : ℝ) (ha : 1 ≤ a) (r : ℝ) :
    doubleCircle a ha ⁻¹' {q : EuclideanHalfSpace 2 |
      dist q.val (doubleCircle a ha 1).val ≤ r} = {z : Circle | ‖(z : ℂ) ^ 2 - 1‖ ≤ r} :=
  ext fun z => by
    rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq, dist_doubleCircle_one]

/-- The whole doubled circle lies within distance `2` of its point `1 + a`. -/
theorem preimage_doubleCircle_two (a : ℝ) (ha : 1 ≤ a) :
    doubleCircle a ha ⁻¹' {q : EuclideanHalfSpace 2 |
      dist q.val (doubleCircle a ha 1).val ≤ 2} = univ :=
  eq_univ_of_forall fun z => dist_doubleCircle_one_le a ha z

/-- The points of the unit circle with positive real part form an open set. -/
theorem isOpen_setOf_re_pos : IsOpen {z : Circle | 0 < (z : ℂ).re} :=
  isOpen_lt continuous_const (Complex.continuous_re.comp contMDiff_circle_coe.continuous)

/-- The points of the unit circle with negative real part form an open set. -/
theorem isOpen_setOf_re_neg : IsOpen {z : Circle | (z : ℂ).re < 0} :=
  isOpen_lt (Complex.continuous_re.comp contMDiff_circle_coe.continuous) continuous_const

/-- The points `z` of the unit circle with `‖z² - 1‖ ≤ 1` have real part different from zero,
positive or negative. -/
theorem setOf_norm_sq_sub_one_le_subset :
    {z : Circle | ‖(z : ℂ) ^ 2 - 1‖ ≤ 1} ⊆
      {z : Circle | 0 < (z : ℂ).re} ∪ {z : Circle | (z : ℂ).re < 0} := by
  intro z hz
  rcases lt_trichotomy (z : ℂ).re 0 with h | h | h
  · exact Or.inr h
  · rw [mem_ofPred_eq, norm_sq_sub_one_of_re_eq_zero z h] at hz
    norm_num at hz
  · exact Or.inl h

/-- The connected component of `1` in the set of the points `z` of the unit circle with
`‖z² - 1‖ ≤ 1` stays on the side of `1`. -/
theorem connectedComponentIn_one_subset :
    connectedComponentIn {z : Circle | ‖(z : ℂ) ^ 2 - 1‖ ≤ 1} 1 ⊆ {z : Circle | 0 < (z : ℂ).re} :=
  isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_setOf_re_pos
    isOpen_setOf_re_neg
    (disjoint_left.2 fun z (h1 : 0 < (z : ℂ).re) (h2 : (z : ℂ).re < 0) => lt_asymm h1 h2)
    ((connectedComponentIn_subset _ _).trans setOf_norm_sq_sub_one_le_subset)
    ⟨1, mem_connectedComponentIn (by simp), by simp⟩

/-- The connected component of `-1` in the set of the points `z` of the unit circle with
`‖z² - 1‖ ≤ 1` stays on the side of `-1`. -/
theorem connectedComponentIn_neg_one_subset :
    connectedComponentIn {z : Circle | ‖(z : ℂ) ^ 2 - 1‖ ≤ 1} (-1) ⊆
      {z : Circle | (z : ℂ).re < 0} :=
  isPreconnected_connectedComponentIn.subset_right_of_subset_union isOpen_setOf_re_pos
    isOpen_setOf_re_neg
    (disjoint_left.2 fun z (h1 : 0 < (z : ℂ).re) (h2 : (z : ℂ).re < 0) => lt_asymm h1 h2)
    ((connectedComponentIn_subset _ _).trans setOf_norm_sq_sub_one_le_subset)
    ⟨-1, mem_connectedComponentIn (by simp), by simp⟩

/-- In the part of the doubled circle within distance `1` of its point `1 + a`, the connected
component of a parameter `c` over that point contains no other parameter over that point: the two
parameters `1` and `-1` lie in different components. -/
theorem eq_of_mem_connectedComponentIn_doubleCircle (a : ℝ) (ha : 1 ≤ a) (c : Circle)
    (hc : doubleCircle a ha c = doubleCircle a ha 1) :
    ∀ c' ∈ connectedComponentIn (doubleCircle a ha ⁻¹' {q : EuclideanHalfSpace 2 |
      dist q.val (doubleCircle a ha 1).val ≤ 1}) c,
      doubleCircle a ha c' = doubleCircle a ha 1 → c' = c := by
  intro c' hc' hc'p
  rw [preimage_doubleCircle] at hc'
  rcases (doubleCircle_eq_iff a ha c).1 hc with rfl | rfl
  · rcases (doubleCircle_eq_iff a ha c').1 hc'p with rfl | rfl
    · rfl
    · have := connectedComponentIn_one_subset hc'
      simp at this
      linarith
  · rcases (doubleCircle_eq_iff a ha c').1 hc'p with rfl | rfl
    · have := connectedComponentIn_neg_one_subset hc'
      simp at this
      linarith
    · rfl

/-- The parameter `-1` lies in the part of the doubled circle within distance `1` of its point
`1 + a`, and not in the connected component of the parameter `1` in that part. -/
theorem neg_one_mem_preimage_doubleCircle_and_notMem (a : ℝ) (ha : 1 ≤ a) :
    (-1 : Circle) ∈ doubleCircle a ha ⁻¹' {q : EuclideanHalfSpace 2 |
      dist q.val (doubleCircle a ha 1).val ≤ 1} ∧
    (-1 : Circle) ∉ connectedComponentIn (doubleCircle a ha ⁻¹' {q : EuclideanHalfSpace 2 |
      dist q.val (doubleCircle a ha 1).val ≤ 1}) 1 := by
  rw [preimage_doubleCircle]
  refine ⟨by simp, fun h => ?_⟩
  have := connectedComponentIn_one_subset h
  simp at this
  linarith

end Manifold.HalfPlane

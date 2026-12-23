/-
The double of a compact manifold with boundary, with a collar, and the lift of a slice disc:
the facts in the shapes that the covering, finiteness and duality arguments take.
-/
import Canon.Lemmas.TopManifold.CollarDouble.Chart
import Canon.Lemmas.TopManifold.CollarDouble.Pieces
import Canon.Lemmas.TopManifold.SliceDiscBasic
import Canon.Lemmas.Covering.IntegralCover

/-!
# The double of a manifold with boundary and the lift of a slice disc

Let `X` be a compact Hausdorff space with charts in the closed half-space of `ℝⁿ`, let `Y` be its
boundary, and let `M` be the double of `X` along `Y` with a collar
(`TopManifold.collarDouble Y`).  For a subset `D` of `X` the lift `Σ` of `D` to `M`
(`TopManifold.CollarDouble.lift Y D`) consists of two copies of `D` joined by the cylinder on
`D ∩ Y`.  This file collects, for `Y` given as any set equal to the boundary (so that it applies
to the boundary in Mathlib's sense without a transport of types), what the arguments on the
infinite cyclic coverings of `M ∖ Σ` and of `Y ∖ K` consume.

## Main results

* `TopManifold.isClosed_boundary`, `TopManifold.compactSpace_of_eq_boundary`,
  `TopManifold.exists_chart_of_eq_boundary`: the boundary is closed, compact when `X` is, and
  locally Euclidean of dimension one less.
* `TopManifold.compactSpace_collarDouble_of_eq_boundary`,
  `TopManifold.exists_chart_collarDouble_of_eq_boundary`: the double is compact and locally
  Euclidean.
* `TopManifold.CollarDouble.isPathConnected_lift`: the lift of a path connected set that meets
  `Y` is path connected; `TopManifold.IsSliceDisc.isPathConnected_lift`,
  `TopManifold.IsSliceDisc.isCompact_lift`, `TopManifold.IsSliceDisc.nonempty_lift`: the lift of a
  slice disc is a compact connected nonempty set.
* `TopManifold.IsSliceDisc.preimage_val_eq_range`: a slice disc meets the boundary exactly in
  its boundary knot.
* `TopManifold.CollarDouble.locallyPathConnectedSpace_compl_lift`,
  `TopManifold.CollarDouble.semilocallySimplyConnected_compl_lift`: point-set properties of the
  complements.
-/

open Set Topology Metric CategoryTheory AlgebraicTopology
open scoped Manifold

namespace TopManifold

/-! ### The lift of a subset to the double -/

namespace CollarDouble

section Sets

variable {X : Type*} {Y D : Set X}

/-- The lift of a nonempty set is not empty. -/
theorem nonempty_lift (hD : D.Nonempty) : (lift Y D).Nonempty :=
  let ⟨x, hx⟩ := hD
  ⟨top Y x, hx⟩

/-- The segment of the cylinder of the double over a point of `Y`, as a map from the real line:
the height is cut off at `±1`. -/
private def fibre (x : X) (hx : x ∈ Y) (s : ℝ) : ↥(collarDouble Y) :=
  ⟨(x, max (-1) (min s 1)), Or.inr ⟨hx, abs_le.2 ⟨le_max_left _ _, max_le (by norm_num)
    (min_le_right _ _)⟩⟩⟩

private theorem fibre_of_abs_le (x : X) (hx : x ∈ Y) {s : ℝ} (hs : |s| ≤ 1)
    (h : (x, s) ∈ collarDouble Y) : fibre x hx s = ⟨(x, s), h⟩ := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  exact Subtype.ext (Prod.ext rfl (by
    change max (-1) (min s 1) = s
    rw [min_eq_left h2, max_eq_right h1]))

end Sets

variable {X : Type*} [TopologicalSpace X] {Y D : Set X}

/-- In the double of a compact space along a closed subset, the lift of a closed set is
compact. -/
theorem isCompact_lift [CompactSpace X] (hY : IsClosed Y) (hD : IsClosed D) :
    IsCompact (lift Y D) :=
  haveI := compactSpace_collarDouble hY
  (isClosed_lift Y hD).isCompact

private theorem continuous_fibre (x : X) (hx : x ∈ Y) : Continuous (fibre x hx) :=
  Continuous.subtype_mk (continuous_const.prodMk
    (continuous_const.max (continuous_id.min continuous_const))) _

/-- **The lift of a path connected set that meets `Y` is path connected**: its two copies are
joined by a segment of the cylinder. -/
theorem isPathConnected_lift (hD : IsPathConnected D) (hDY : (D ∩ Y).Nonempty) :
    IsPathConnected (lift Y D) := by
  obtain ⟨k, hkD, hkY⟩ := hDY
  -- the two copies of `D` and the segments over the points of `D ∩ Y`
  have htop : IsPathConnected (top Y '' D) := hD.image (continuous_top Y)
  have hbot : IsPathConnected ((fun x => reflect Y (top Y x)) '' D) :=
    hD.image ((reflect Y).continuous.comp (continuous_top Y))
  have htopsub : top Y '' D ⊆ lift Y D := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have hbotsub : (fun x => reflect Y (top Y x)) '' D ⊆ lift Y D := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have hseg : ∀ (x : X) (hx : x ∈ Y), x ∈ D → ∀ s s' : ℝ,
      JoinedIn (lift Y D) (fibre x hx s) (fibre x hx s') := by
    intro x hx hxD s s'
    refine ((isPathConnected_range (continuous_fibre x hx)).joinedIn _ (mem_range_self s) _
      (mem_range_self s')).mono ?_
    rintro _ ⟨t, rfl⟩
    exact hxD
  have htopk : ∀ x ∈ D, JoinedIn (lift Y D) (top Y x) (top Y k) := fun x hx =>
    (htop.joinedIn _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hkD)).mono htopsub
  have hfib1 : ∀ (x : X) (hx : x ∈ Y), fibre x hx 1 = top Y x := fun x hx =>
    fibre_of_abs_le x hx (by norm_num) _
  refine ⟨top Y k, hkD, fun z hz => JoinedIn.symm ?_⟩
  obtain ⟨⟨x, s⟩, hxs⟩ := z
  have hxD : x ∈ D := hz
  rcases hxs with h | ⟨hxY, hs⟩
  · rcases (abs_eq zero_le_one).1 h with h1 | h1
    · -- a point of the upper copy
      have hz1 : (⟨(x, s), Or.inl h⟩ : ↥(collarDouble Y)) = top Y x :=
        Subtype.ext (Prod.ext rfl h1)
      rw [hz1]
      exact htopk x hxD
    · -- a point of the lower copy: go to the point over `k`, then up the segment
      have hz1 : (⟨(x, s), Or.inl h⟩ : ↥(collarDouble Y)) = reflect Y (top Y x) :=
        Subtype.ext (Prod.ext rfl h1)
      have hk1 : fibre k hkY (-1) = reflect Y (top Y k) :=
        fibre_of_abs_le k hkY (by norm_num) (reflect Y (top Y k)).2
      rw [hz1]
      refine ((hbot.joinedIn _ (mem_image_of_mem _ hxD) _ (mem_image_of_mem _ hkD)).mono
        hbotsub).trans ?_
      rw [← hk1, ← hfib1 k hkY]
      exact hseg k hkY hkD (-1) 1
  · -- a point of the cylinder: go up the segment, then along the upper copy
    rw [← fibre_of_abs_le x hxY hs (Or.inr ⟨hxY, hs⟩)]
    exact (hfib1 x hxY ▸ hseg x hxY hxD s 1).trans (htopk x hxD)

end CollarDouble

/-! ### The boundary -/

section Boundary

variable {X : Type*} [TopologicalSpace X] {n : ℕ} [NeZero n]

/-- The boundary of a space with an atlas of charts in the closed half-space is closed. -/
theorem isClosed_boundary [ChartedSpace (EuclideanHalfSpace n) X] : IsClosed (boundary n X) := by
  rw [boundary_eq_modelBoundary]
  exact Brouwer.isClosed_manifoldBoundary (𝓡∂ n)

/-- The boundary of a compact space with an atlas of charts in the closed half-space is
compact. -/
theorem compactSpace_of_eq_boundary [CompactSpace X] [ChartedSpace (EuclideanHalfSpace n) X]
    {Y : Set X} (hY : Y = boundary n X) : CompactSpace ↥Y :=
  isCompact_iff_compactSpace.1 (hY ▸ isClosed_boundary.isCompact)

/-- Every point of the boundary of a space, seen as a manifold of dimension `n + 1`, lies in
the domain of a chart of the boundary with values in `ℝⁿ`. -/
theorem exists_chart_of_eq_boundary {Y : Set X} (hY : Y = boundary (n + 1) X)
    (y : ↥Y) : ∃ Ψ : OpenPartialHomeomorph ↥Y (EuclideanSpace ℝ (Fin n)), y ∈ Ψ.source := by
  subst hY
  exact exists_chart_boundary y

end Boundary

/-! ### The double -/

section Double

variable {X : Type*} [TopologicalSpace X] {n : ℕ} [NeZero n]
  [ChartedSpace (EuclideanHalfSpace n) X] {Y : Set X}

/-- The double of a compact space with an atlas of charts in the closed half-space, along its
boundary, is compact. -/
theorem compactSpace_collarDouble_of_eq_boundary [CompactSpace X] (hY : Y = boundary n X) :
    CompactSpace ↥(collarDouble Y) :=
  compactSpace_collarDouble (hY ▸ isClosed_boundary)

/-- **The double of a manifold with boundary is locally Euclidean**: every point of the double
of a space with an atlas of charts in the closed half-space, along its boundary, lies in the
domain of a chart with values in `ℝⁿ`. -/
theorem exists_chart_collarDouble_of_eq_boundary (hY : Y = boundary n X)
    (z : ↥(collarDouble Y)) :
    ∃ Θ : OpenPartialHomeomorph ↥(collarDouble Y) (EuclideanSpace ℝ (Fin n)), z ∈ Θ.source :=
  exists_chart_collarDouble hY
    (fun x => ⟨chartAt (EuclideanHalfSpace n) x, mem_chart_source _ x⟩) z

end Double

/-! ### The lift of a slice disc -/

section SliceDisc

variable {X : Type*} [TopologicalSpace X] {Y D K : Set X}

/-- A slice disc is path connected. -/
theorem IsSliceDisc.isPathConnected (h : IsSliceDisc D K) : IsPathConnected D := by
  obtain ⟨-, e, -⟩ := h
  have h1 : IsPathConnected (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall _ _).isPathConnected ⟨0, mem_closedBall_self zero_le_one⟩
  have := isPathConnected_iff_pathConnectedSpace.1 h1
  exact isPathConnected_iff_pathConnectedSpace.2
    (e.surjective.pathConnectedSpace e.continuous)

/-- A slice disc meets the boundary of the ambient space. -/
theorem IsSliceDisc.nonempty_inter_boundary (h : IsSliceDisc D K) :
    (D ∩ boundary 4 X).Nonempty :=
  h.boundary_eq_inter_boundary ▸ h.nonempty_boundary

/-- The lift of a slice disc to the double is path connected. -/
theorem IsSliceDisc.isPathConnected_lift (hY : Y = boundary 4 X) (h : IsSliceDisc D K) :
    IsPathConnected (CollarDouble.lift Y D) :=
  CollarDouble.isPathConnected_lift h.isPathConnected (hY ▸ h.nonempty_inter_boundary)

/-- The lift of a slice disc to the double is not empty. -/
theorem IsSliceDisc.nonempty_lift (h : IsSliceDisc D K) : (CollarDouble.lift Y D).Nonempty :=
  CollarDouble.nonempty_lift (h.nonempty_boundary.mono h.subset)

/-- The lift of a slice disc to the double is closed. -/
theorem IsSliceDisc.isClosed_lift (h : IsSliceDisc D K) : IsClosed (CollarDouble.lift Y D) :=
  CollarDouble.isClosed_lift Y h.isProperSubmanifold.2.1

/-- The lift of a slice disc to the double of a compact manifold with boundary is compact. -/
theorem IsSliceDisc.isCompact_lift [CompactSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (hY : Y = boundary 4 X) (h : IsSliceDisc D K) : IsCompact (CollarDouble.lift Y D) :=
  CollarDouble.isCompact_lift (hY ▸ isClosed_boundary) h.isProperSubmanifold.2.1

/-- The lift of a slice disc to the double has a chart of type (α) at each of its points. -/
theorem IsSliceDisc.hasFlatChartAt_lift (hY : Y = boundary 4 X) (h : IsSliceDisc D K)
    {z : ↥(collarDouble Y)} (hz : z ∈ CollarDouble.lift Y D) :
    HasFlatChartAt 4 2 (CollarDouble.lift Y D) z :=
  h.isProperSubmanifold.hasFlatChartAt_lift hY hz

/-- **The boundary of a slice disc, in the boundary.**  Let `K` be a map to the boundary `Y` of
`X` whose image, in `X`, bounds the slice disc `D`.  Then the points of `Y` that lie on `D` are
the points of the image of `K`. -/
theorem IsSliceDisc.preimage_val_eq_range {S : Type*} (hY : Y = boundary 4 X) {K : S → ↥Y}
    (h : IsSliceDisc D (range fun t => (K t : X))) :
    (Subtype.val ⁻¹' D : Set ↥Y) = range K := by
  have hK := h.boundary_eq_inter_boundary
  ext y
  constructor
  · intro hy
    have h1 : (y : X) ∈ range fun t => (K t : X) := by
      rw [hK]
      exact ⟨hy, hY ▸ y.2⟩
    obtain ⟨t, ht⟩ := h1
    exact ⟨t, Subtype.ext ht⟩
  · rintro ⟨t, rfl⟩
    exact h.subset (mem_range_self t)

end SliceDisc

/-! ### Complements -/

namespace CollarDouble

variable {X : Type*} [TopologicalSpace X] {n : ℕ} [NeZero n]
  [ChartedSpace (EuclideanHalfSpace n) X] {Y D : Set X}

/-- The complement of the lift of a closed set in the double of a manifold with boundary is
locally path connected. -/
theorem locallyPathConnectedSpace_compl_lift (hY : Y = boundary n X) (hD : IsClosed D) :
    LocallyPathConnectedSpace ↥(lift Y D)ᶜ :=
  IsOpen.locallyPathConnectedSpace_of_forall_exists_chart (EuclideanSpace ℝ (Fin n))
    (exists_chart_collarDouble_of_eq_boundary hY) (isClosed_lift Y hD).isOpen_compl

/-- The complement of the lift of a closed set in the double of a manifold with boundary is
semilocally simply connected. -/
theorem semilocallySimplyConnected_compl_lift (hY : Y = boundary n X) (hD : IsClosed D) :
    SemilocallySimplyConnected ↥(lift Y D)ᶜ :=
  IsOpen.semilocallySimplyConnected_of_forall_exists_chart (EuclideanSpace ℝ (Fin n))
    (exists_chart_collarDouble_of_eq_boundary hY) (isClosed_lift Y hD).isOpen_compl

end CollarDouble

end TopManifold

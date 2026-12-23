/-
Computing the boundary of a topological manifold.
-/
import Canon.TopManifold.Boundary
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Manifold3.SolidTorusChart
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Computing `TopManifold.boundary`

By invariance of domain, a point that has a neighbourhood homeomorphic to an open subset of `ℝⁿ`
is sent to the bounding hyperplane by no chart with values in the closed half-space.  Hence the
boundary of a space can be read in any family of charts that covers it.

## Main results

* `TopManifold.notMem_boundary_of_mem_source`: a point in the domain of a chart into `ℝⁿ` is not a
  boundary point.
* `TopManifold.mem_boundary_iff_of_mem_source`: in the domain of a chart into the half-space, the
  boundary points are the points sent to the bounding hyperplane.
* `TopManifold.boundary_eq_modelBoundary`: for a manifold with boundary in Mathlib's sense the
  boundary is `(𝓡∂ n).boundary X`.
* `TopManifold.mem_boundary_iff_of_isOpenEmbedding`, `TopManifold.image_boundary`: open embeddings
  and homeomorphisms respect the boundary.
* `TopManifold.mem_boundary_prod_iff`, `TopManifold.mem_boundary_prod_iff'`: the boundary of the
  product of a manifold with boundary and a manifold without boundary.
* `TopManifold.boundary_halfSpace`, `TopManifold.boundary_unitInterval`,
  `TopManifold.boundary_closedBall`, `TopManifold.boundary_solidTorus`,
  `TopManifold.boundary_torus_prod_unitInterval`, `TopManifold.boundary_torus_prod_circle`:
  values.
* `TopManifold.boundary_of_convex`: the boundary of a closed, bounded, convex subset of `ℝⁿ` with
  nonempty interior is its frontier.
-/

open Set Metric
open scoped Manifold

namespace TopManifold

variable {n : ℕ} [NeZero n] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A point is a boundary point if and only if some chart into the closed half-space sends it to
the bounding hyperplane. -/
theorem mem_boundary_iff {x : X} :
    x ∈ boundary n X ↔
      ∃ Φ : OpenPartialHomeomorph X (EuclideanHalfSpace n), x ∈ Φ.source ∧ (Φ x).1 0 = 0 :=
  Iff.rfl

/-- **A point cannot admit charts of both types**: a point in the domain of a chart with values
in `ℝⁿ` is not a boundary point. -/
theorem notMem_boundary_of_mem_source (Ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))
    {x : X} (hx : x ∈ Ψ.source) : x ∉ boundary n X := by
  rintro ⟨Φ, hΦ, h0⟩
  exact Brouwer.halfSpace_coord_ne_zero_of_mem_source Ψ Φ hx hΦ h0

/-- In the domain of a chart with values in the closed half-space, the boundary points are the
points that this chart sends to the bounding hyperplane. -/
theorem mem_boundary_iff_of_mem_source (Φ : OpenPartialHomeomorph X (EuclideanHalfSpace n))
    {x : X} (hx : x ∈ Φ.source) : x ∈ boundary n X ↔ (Φ x).1 0 = 0 :=
  ⟨fun ⟨Ψ, hΨ, h0⟩ => (Brouwer.halfSpace_coord_eq_zero_iff Ψ Φ hΨ hx).mp h0, fun h => ⟨Φ, hx, h⟩⟩

/-- A space in which every point has a neighbourhood homeomorphic to an open subset of `ℝⁿ` has
empty boundary. -/
theorem boundary_eq_empty_of_forall_exists_chart
    (h : ∀ x : X, ∃ Ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ Ψ.source) :
    boundary n X = ∅ := by
  ext x
  obtain ⟨Ψ, hx⟩ := h x
  simpa using notMem_boundary_of_mem_source Ψ hx

/-- A space charted over `ℝⁿ` has empty boundary. -/
theorem boundary_eq_empty_of_chartedSpace [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] :
    boundary n X = ∅ :=
  boundary_eq_empty_of_forall_exists_chart fun x =>
    ⟨chartAt (EuclideanSpace ℝ (Fin n)) x, mem_chart_source _ x⟩

/-- For a manifold with boundary in Mathlib's sense, charted over the closed half-space, the
boundary is Mathlib's. -/
theorem boundary_eq_modelBoundary [ChartedSpace (EuclideanHalfSpace n) X] :
    boundary n X = (𝓡∂ n).boundary X := by
  ext x
  rw [mem_boundary_iff_of_mem_source (chartAt (EuclideanHalfSpace n) x) (mem_chart_source _ x)]
  exact (Brouwer.isBoundaryPoint_halfSpace_iff _ (mem_chart_source _ x)).symm

/-- An open embedding preserves and reflects boundary points. -/
theorem mem_boundary_iff_of_isOpenEmbedding {f : X → Y} (hf : Topology.IsOpenEmbedding f)
    (x : X) : f x ∈ boundary n Y ↔ x ∈ boundary n X := by
  have : Nonempty X := ⟨x⟩
  constructor
  · rintro ⟨Φ, hΦ, h0⟩
    exact ⟨(hf.toOpenPartialHomeomorph f).trans Φ, by simpa using hΦ, by simpa using h0⟩
  · rintro ⟨Φ, hΦ, h0⟩
    refine ⟨(hf.toOpenPartialHomeomorph f).symm.trans Φ, ?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source]
      refine ⟨by simp, ?_⟩
      rw [mem_preimage, hf.toOpenPartialHomeomorph_left_inv]
      exact hΦ
    · change (Φ ((hf.toOpenPartialHomeomorph f).symm (f x))).1 0 = 0
      rw [hf.toOpenPartialHomeomorph_left_inv]
      exact h0

/-- The boundary of an open subset is the part of the boundary that lies in it. -/
theorem boundary_subtype_of_isOpen {U : Set X} (hU : IsOpen U) :
    boundary n U = Subtype.val ⁻¹' boundary n X := by
  ext x
  exact (mem_boundary_iff_of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal x).symm

/-- A homeomorphism maps the boundary onto the boundary. -/
theorem image_boundary (e : X ≃ₜ Y) : e '' boundary n X = boundary n Y := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding x).mpr hx
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [← mem_boundary_iff_of_isOpenEmbedding (n := n) e.isOpenEmbedding, e.apply_symm_apply]
    exact hy

/-- The preimage of the boundary under a homeomorphism is the boundary. -/
theorem preimage_boundary (e : X ≃ₜ Y) : e ⁻¹' boundary n Y = boundary n X := by
  ext x
  exact mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding x

/-! ### Products -/

/-- A product of a point with a chart into `ℝᵏ` and a point with a chart into `ℝᵐ` has a chart
into `ℝᵏ⁺ᵐ`. -/
theorem exists_chart_prod {k m : ℕ} {y : Y} {x : X}
    (hy : ∃ ψ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin k)), y ∈ ψ.source)
    (hx : ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin m)), x ∈ φ.source) :
    ∃ Θ : OpenPartialHomeomorph (Y × X) (EuclideanSpace ℝ (Fin (k + m))), (y, x) ∈ Θ.source := by
  obtain ⟨ψ, hy⟩ := hy
  obtain ⟨φ, hx⟩ := hx
  exact ⟨(ψ.prod φ).trans (euclideanAppend k m).toOpenPartialHomeomorph, by simp [hy, hx]⟩

/-- **Boundary of a product with a manifold without boundary.**  If `Y` has a chart into the
closed half-space of `ℝᵏ` at `y` and `X` has a chart into `ℝᵐ` at `x`, then `(y, x)` is a boundary
point of `Y × X` exactly when `y` is a boundary point of `Y`. -/
theorem mem_boundary_prod_iff {k m : ℕ} [NeZero k] [NeZero (k + m)] {y : Y} {x : X}
    (hy : ∃ ψ : OpenPartialHomeomorph Y (EuclideanHalfSpace k), y ∈ ψ.source)
    (hx : ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin m)), x ∈ φ.source) :
    (y, x) ∈ boundary (k + m) (Y × X) ↔ y ∈ boundary k Y := by
  obtain ⟨ψ, hy⟩ := hy
  obtain ⟨φ, hx⟩ := hx
  have hΘ : (y, x) ∈ ((ψ.prod φ).trans (halfSpaceAppend k m).toOpenPartialHomeomorph).source := by
    simp [hy, hx]
  rw [mem_boundary_iff_of_mem_source _ hΘ, mem_boundary_iff_of_mem_source ψ hy]
  change (halfSpaceAppend k m (ψ y, φ x)).1 0 = 0 ↔ _
  rw [halfSpaceAppend_val, euclideanAppend_apply_zero]

/-- The same with the factors exchanged: if `X` has a chart into `ℝᵐ` at `x` and `Y` has a chart
into the closed half-space of `ℝᵏ` at `y`, then `(x, y)` is a boundary point of `X × Y` exactly
when `y` is a boundary point of `Y`. -/
theorem mem_boundary_prod_iff' {k m : ℕ} [NeZero k] [NeZero (k + m)] {x : X} {y : Y}
    (hx : ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin m)), x ∈ φ.source)
    (hy : ∃ ψ : OpenPartialHomeomorph Y (EuclideanHalfSpace k), y ∈ ψ.source) :
    (x, y) ∈ boundary (k + m) (X × Y) ↔ y ∈ boundary k Y := by
  rw [← mem_boundary_prod_iff hy hx]
  exact mem_boundary_iff_of_isOpenEmbedding (Homeomorph.prodComm Y X).isOpenEmbedding (y, x)

/-! ### Values -/

/-- The boundary of the closed half-space is the bounding hyperplane. -/
theorem boundary_halfSpace : boundary n (EuclideanHalfSpace n) = {x | x.1 0 = 0} := by
  ext x
  exact mem_boundary_iff_of_mem_source (OpenPartialHomeomorph.refl _) (mem_univ x)

/-- Euclidean space has empty boundary. -/
theorem boundary_euclideanSpace : boundary n (EuclideanSpace ℝ (Fin n)) = ∅ :=
  boundary_eq_empty_of_chartedSpace

/-- The boundary of the unit interval consists of its two end points. -/
theorem boundary_unitInterval : boundary 1 unitInterval = {0, 1} := by
  rw [boundary_eq_modelBoundary, boundary_Icc]
  rfl

/-- The boundary of the closed unit ball of `ℝⁿ` is the unit sphere. -/
theorem boundary_closedBall :
    boundary n (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) =
      {x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 | ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1} := by
  ext x
  constructor
  · intro hx
    by_contra hne
    have hlt : ‖(x : EuclideanSpace ℝ (Fin n))‖ < 1 :=
      lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.2) hne
    refine notMem_boundary_of_mem_source (closedBallInteriorChart n) ?_ hx
    rw [closedBallInteriorChart_source]
    exact hlt
  · intro hx
    obtain ⟨Φ, hΦ, h0, -⟩ := exists_closedBall_halfSpaceChart x hx
    exact ⟨Φ, hΦ, h0⟩

/-- The boundary of the closed unit disc of `ℂ` is the unit circle. -/
theorem boundary_complexClosedBall :
    boundary 2 (closedBall (0 : ℂ) 1) = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
  rw [← preimage_boundary Manifold3.complexClosedBallHomeomorph, boundary_closedBall]
  ext z
  have h : ‖(Manifold3.complexClosedBallHomeomorph z : EuclideanSpace ℝ (Fin 2))‖ = ‖(z : ℂ)‖ :=
    LinearIsometryEquiv.norm_map Complex.orthonormalBasisOneI.repr (z : ℂ)
  simp only [mem_preimage, mem_ofPred_eq, h]

/-- Every point of the circle has a chart into `ℝ`. -/
theorem exists_chart_circle (u : Circle) :
    ∃ φ : OpenPartialHomeomorph Circle (EuclideanSpace ℝ (Fin 1)), u ∈ φ.source :=
  ⟨chartAt (EuclideanSpace ℝ (Fin 1)) u, mem_chart_source _ u⟩

/-- The boundary of the solid torus `D² × S¹` is the torus `‖z‖ = 1`. -/
theorem boundary_solidTorus :
    boundary 3 (closedBall (0 : ℂ) 1 × Circle) = {p | ‖(p.1 : ℂ)‖ = 1} := by
  ext ⟨z, u⟩
  have h := mem_boundary_prod_iff (k := 2) (m := 1) (y := z) (x := u)
    (Manifold3.exists_complexClosedBall_chart z) (exists_chart_circle u)
  change (z, u) ∈ boundary 3 (closedBall (0 : ℂ) 1 × Circle) ↔ _ at h
  rw [h, boundary_complexClosedBall]
  rfl

/-- Every point of the torus has a chart into `ℝ²`. -/
theorem exists_chart_circle_prod_circle (p : Circle × Circle) :
    ∃ φ : OpenPartialHomeomorph (Circle × Circle) (EuclideanSpace ℝ (Fin 2)), p ∈ φ.source :=
  exists_chart_prod (k := 1) (m := 1) (exists_chart_circle p.1) (exists_chart_circle p.2)

/-- The boundary of the thickened torus `T² × [0,1]` consists of its two ends. -/
theorem boundary_torus_prod_unitInterval :
    boundary 3 ((Circle × Circle) × unitInterval) = {p | p.2 = 0 ∨ p.2 = 1} := by
  ext ⟨x, t⟩
  have h := mem_boundary_prod_iff' (k := 1) (m := 2) (x := x) (y := t)
    (exists_chart_circle_prod_circle x) ⟨chartAt (EuclideanHalfSpace 1) t, mem_chart_source _ t⟩
  change (x, t) ∈ boundary 3 ((Circle × Circle) × unitInterval) ↔ _ at h
  rw [h, boundary_unitInterval]
  rfl

/-- The 3-torus `T² × S¹` has empty boundary. -/
theorem boundary_torus_prod_circle : boundary 3 ((Circle × Circle) × Circle) = ∅ :=
  boundary_eq_empty_of_forall_exists_chart fun p =>
    exists_chart_prod (k := 2) (m := 1) (exists_chart_circle_prod_circle p.1)
      (exists_chart_circle p.2)

/-! ### Convex bodies -/

/-- The boundary of a closed, bounded, convex subset of `ℝⁿ` with nonempty interior is its
topological frontier. -/
theorem boundary_of_convex {s : Set (EuclideanSpace ℝ (Fin n))} (hc : Convex ℝ s)
    (hne : (interior s).Nonempty) (hb : Bornology.IsBounded s) (hcl : IsClosed s) :
    boundary n ↥s = {x : ↥s | (x : EuclideanSpace ℝ (Fin n)) ∈ frontier s} := by
  obtain ⟨h, -, h₂, h₃⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hne hb
  rw [hcl.closure_eq] at h₂
  let e : ↥s ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    (h.image s).trans (Homeomorph.setCongr h₂)
  have he : ∀ x : ↥s, (e x : EuclideanSpace ℝ (Fin n)) = h x := fun _ => rfl
  rw [← preimage_boundary e, boundary_closedBall]
  ext x
  simp only [mem_preimage, mem_ofPred_eq, he]
  rw [← mem_sphere_zero_iff_norm, ← h₃, h.injective.mem_set_image]

end TopManifold

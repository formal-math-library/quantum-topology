/-
Closed topological manifolds: recognition, constructions, examples and spaces that are not closed
manifolds.
-/
import Canon.TopManifold.Closed
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.UpperHalfSpace
import Canon.Lemmas.TopManifold.NonManifolds
import Canon.Lemmas.TopManifold.SphereChart
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Topology.CircleFibre
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Canon.Lemmas.TopManifold.Basic.Basic
import Canon.Lemmas.TopManifold.Corner

/-!
# Closed manifolds: recognition and examples

The closed manifolds of `TopManifold.IsClosedManifold` are the compact Hausdorff spaces that can
be charted over `ℝⁿ`; second countability is automatic.  In dimension `n ≥ 1` they are the compact
manifolds of `TopManifold.IsTopologicalManifold` whose boundary `TopManifold.boundary` is empty.

## Main results

* `TopManifold.isClosedManifold_iff_forall_exists_chart`: every point of a closed manifold has a
  neighbourhood homeomorphic to an open subset of `ℝⁿ`, and conversely.
* `TopManifold.isClosedManifold_of_compactSpace`, `TopManifold.isClosedManifold_iff_of_compactSpace`:
  for a compact Hausdorff space the charts suffice.
* `TopManifold.IsClosedManifold.of_chartedSpace`,
  `TopManifold.isClosedManifold_iff_nonempty_chartedSpace`: the link with Mathlib's charted
  spaces.
* `TopManifold.isClosedManifold_iff_isTopologicalManifold`: a closed manifold is a compact
  manifold with empty boundary.
* `TopManifold.isClosedManifold_iff_boundarylessManifold`: for a compact Hausdorff space charted
  over the closed half-space, the closed manifolds are the manifolds that are boundaryless in
  Mathlib's sense.
* `TopManifold.IsClosedManifold.exists_isOpen_homeomorph`: every point of a closed manifold has an
  open neighbourhood homeomorphic to the whole of `ℝⁿ`.
* `TopManifold.IsClosedManifold.of_homeomorph`, `TopManifold.IsClosedManifold.prod`,
  `TopManifold.IsClosedManifold.sum`: homeomorphic copies, products and disjoint unions.
* `TopManifold.IsClosedManifold.dim_unique`: the dimension of a nonempty closed manifold is well
  defined.
* `TopManifold.isClosedManifold_zero_iff`: the closed manifolds of dimension `0` are the finite
  discrete spaces.
* `TopManifold.isClosedManifold_sphere`, `TopManifold.isClosedManifold_circle`,
  `TopManifold.isClosedManifold_torus`, `TopManifold.isClosedManifold_threeTorus`: examples.
* `TopManifold.not_isClosedManifold_of_noncompactSpace`,
  `TopManifold.not_isClosedManifold_unitInterval`, `TopManifold.not_isClosedManifold_closedBall`,
  `TopManifold.not_isClosedManifold_doubledCircle`: spaces that are not closed manifolds.
-/

open Set Topology Metric
open scoped Manifold

namespace TopManifold

variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

namespace IsClosedManifold

/-- A closed manifold is compact. -/
theorem compactSpace (h : IsClosedManifold n X) : CompactSpace X :=
  h.1

/-- A closed manifold is Hausdorff. -/
theorem t2Space (h : IsClosedManifold n X) : T2Space X :=
  h.2.1

/-- A closed manifold is second countable. -/
theorem secondCountableTopology (h : IsClosedManifold n X) : SecondCountableTopology X :=
  h.2.2.1

/-- Every point of a closed manifold of dimension `n` lies in the domain of an open partial
homeomorphism to `ℝⁿ`. -/
theorem exists_chart (h : IsClosedManifold n X) (x : X) :
    ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ Φ.source :=
  exists_upperHalfSpace_chart_iff.1 (h.2.2.2 x)

end IsClosedManifold

/-- A compact space in which every point lies in the domain of an open partial homeomorphism to
`ℝⁿ` is second countable: finitely many domains of charts cover it. -/
theorem secondCountableTopology_of_compactSpace_of_forall_exists_chart [CompactSpace X]
    (h : ∀ x : X, ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ Φ.source) :
    SecondCountableTopology X := by
  choose Φ hΦ using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (Φ x).source)
    (fun x => (Φ x).open_source) (fun x _ => mem_iUnion.2 ⟨x, hΦ x⟩)
  have : ∀ i : t, SecondCountableTopology (Φ i).source :=
    fun i => (Φ i).toHomeomorphSourceTarget.secondCountableTopology
  refine TopologicalSpace.secondCountableTopology_of_countable_cover
    (U := fun i : t => (Φ i).source) (fun i => (Φ i).open_source) ?_
  refine eq_univ_of_forall (fun x => ?_)
  obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  exact mem_iUnion.2 ⟨⟨i, hi⟩, hx⟩

/-- The closed manifolds of dimension `n` are the compact, Hausdorff, second countable spaces in
which every point lies in the domain of an open partial homeomorphism to `ℝⁿ`. -/
theorem isClosedManifold_iff_forall_exists_chart :
    IsClosedManifold n X ↔ CompactSpace X ∧ T2Space X ∧ SecondCountableTopology X ∧
      ∀ x : X, ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ Φ.source :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.exists_chart⟩, fun ⟨h₁, h₂, h₃, h⟩ =>
    ⟨h₁, h₂, h₃, fun x => exists_upperHalfSpace_chart_iff.2 (h x)⟩⟩

/-- A compact Hausdorff space in which every point lies in the domain of an open partial
homeomorphism to `ℝⁿ` is a closed manifold of dimension `n`. -/
theorem isClosedManifold_of_compactSpace [CompactSpace X] [T2Space X]
    (h : ∀ x : X, ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ Φ.source) :
    IsClosedManifold n X :=
  isClosedManifold_iff_forall_exists_chart.2 ⟨inferInstance, inferInstance,
    secondCountableTopology_of_compactSpace_of_forall_exists_chart h, h⟩

/-- Second countability is automatic: the closed manifolds of dimension `n` are the compact
Hausdorff spaces in which every point lies in the domain of an open partial homeomorphism to
`ℝⁿ`. -/
theorem isClosedManifold_iff_of_compactSpace :
    IsClosedManifold n X ↔ CompactSpace X ∧ T2Space X ∧
      ∀ x : X, ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ Φ.source :=
  ⟨fun h => ⟨h.1, h.2.1, h.exists_chart⟩, fun ⟨_, _, h⟩ => isClosedManifold_of_compactSpace h⟩

/-- A compact Hausdorff space charted over `ℝⁿ` is a closed manifold of dimension `n`. -/
theorem IsClosedManifold.of_chartedSpace [CompactSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] : IsClosedManifold n X :=
  isClosedManifold_of_compactSpace fun x =>
    ⟨chartAt (EuclideanSpace ℝ (Fin n)) x, mem_chart_source _ x⟩

/-- The charts of a closed manifold make it a charted space over `ℝⁿ`: the atlas consists of all
open partial homeomorphisms to `ℝⁿ`, and the chart at a point is one whose domain contains
it. -/
@[reducible] noncomputable def IsClosedManifold.chartedSpace (h : IsClosedManifold n X) :
    ChartedSpace (EuclideanSpace ℝ (Fin n)) X where
  atlas := univ
  chartAt x := (h.exists_chart x).choose
  mem_chart_source x := (h.exists_chart x).choose_spec
  chart_mem_atlas _ := mem_univ _

/-- The closed manifolds of dimension `n` are the compact Hausdorff spaces that admit a structure
of charted space over `ℝⁿ`. -/
theorem isClosedManifold_iff_nonempty_chartedSpace :
    IsClosedManifold n X ↔
      CompactSpace X ∧ T2Space X ∧ Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) X) :=
  ⟨fun h => ⟨h.1, h.2.1, ⟨h.chartedSpace⟩⟩, fun ⟨_, _, ⟨_⟩⟩ => .of_chartedSpace⟩

/-- In dimension `n ≥ 1` a closed manifold is a compact manifold, in the sense of
`TopManifold.IsTopologicalManifold`, whose boundary `TopManifold.boundary` is empty. -/
theorem isClosedManifold_iff_isTopologicalManifold [NeZero n] :
    IsClosedManifold n X ↔ IsTopologicalManifold n X ∧ CompactSpace X ∧ boundary n X = ∅ := by
  constructor
  · intro h
    have hm : IsTopologicalManifold n X := ⟨h.2.2.1, h.2.1, fun x => Or.inl (h.exists_chart x)⟩
    exact ⟨hm, h.1, hm.boundary_eq_empty_iff.2 h.exists_chart⟩
  · rintro ⟨hm, hc, hb⟩
    exact isClosedManifold_iff_forall_exists_chart.2
      ⟨hc, hm.t2Space, hm.secondCountableTopology, hm.boundary_eq_empty_iff.1 hb⟩

/-- For a compact Hausdorff space charted over the closed half-space, a manifold with boundary in
Mathlib's sense, being a closed manifold means being boundaryless in Mathlib's sense. -/
theorem isClosedManifold_iff_boundarylessManifold [NeZero n] [CompactSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace n) X] :
    IsClosedManifold n X ↔ BoundarylessManifold (𝓡∂ n) X := by
  have hm : IsTopologicalManifold n X := isTopologicalManifold_of_compactSpace fun x =>
    ⟨chartAt (EuclideanHalfSpace n) x, mem_chart_source _ x⟩
  rw [isClosedManifold_iff_isTopologicalManifold, boundary_eq_modelBoundary,
    ModelWithCorners.Boundaryless.iff_boundary_eq_empty]
  exact ⟨fun h => h.2.2, fun h => ⟨hm, inferInstance, h⟩⟩

/-! ### Constructions -/

/-- A space homeomorphic to a closed manifold is a closed manifold of the same dimension. -/
theorem IsClosedManifold.of_homeomorph (h : IsClosedManifold n X) (e : X ≃ₜ Y) :
    IsClosedManifold n Y := by
  have := h.compactSpace
  have := h.t2Space
  have := h.secondCountableTopology
  refine isClosedManifold_iff_forall_exists_chart.2
    ⟨e.compactSpace, e.t2Space, e.symm.secondCountableTopology, fun y => ?_⟩
  obtain ⟨Φ, hΦ⟩ := h.exists_chart (e.symm y)
  exact ⟨e.symm.toOpenPartialHomeomorph.trans Φ, by simpa using hΦ⟩

/-- The product of a closed manifold of dimension `m` and a closed manifold of dimension `n` is a
closed manifold of dimension `m + n`. -/
theorem IsClosedManifold.prod {m : ℕ} (hX : IsClosedManifold m X) (hY : IsClosedManifold n Y) :
    IsClosedManifold (m + n) (X × Y) := by
  have := hX.compactSpace
  have := hX.t2Space
  have := hY.compactSpace
  have := hY.t2Space
  exact isClosedManifold_of_compactSpace fun p =>
    exists_chart_prod (hX.exists_chart p.1) (hY.exists_chart p.2)

/-- The disjoint union of two closed manifolds of dimension `n` is a closed manifold of dimension
`n`: a closed manifold need not be connected. -/
theorem IsClosedManifold.sum (hX : IsClosedManifold n X) (hY : IsClosedManifold n Y) :
    IsClosedManifold n (X ⊕ Y) := by
  have := hX.compactSpace
  have := hX.t2Space
  have := hY.compactSpace
  have := hY.t2Space
  refine isClosedManifold_of_compactSpace fun p => ?_
  rcases p with x | y
  · obtain ⟨Φ, hΦ⟩ := hX.exists_chart x
    have : Nonempty X := ⟨x⟩
    refine ⟨(IsOpenEmbedding.inl.toOpenPartialHomeomorph (Sum.inl : X → X ⊕ Y)).symm.trans Φ, ?_⟩
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨by simp, ?_⟩
    rw [mem_preimage, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    exact hΦ
  · obtain ⟨Φ, hΦ⟩ := hY.exists_chart y
    have : Nonempty Y := ⟨y⟩
    refine ⟨(IsOpenEmbedding.inr.toOpenPartialHomeomorph (Sum.inr : Y → X ⊕ Y)).symm.trans Φ, ?_⟩
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨by simp, ?_⟩
    rw [mem_preimage, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    exact hΦ

/-- Every point of a closed manifold of dimension `n` has an open neighbourhood that is
homeomorphic to the whole of `ℝⁿ`: the preimage of a ball under a chart. -/
theorem IsClosedManifold.exists_isOpen_homeomorph (h : IsClosedManifold n X) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨Φ, hΦ⟩ := h.exists_chart x
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 Φ.open_target (Φ x) (Φ.map_source hΦ)
  let B : Set (EuclideanSpace ℝ (Fin n)) := ball (Φ x) ε
  have hU : IsOpen (Φ.source ∩ Φ ⁻¹' B) := Φ.isOpen_inter_preimage isOpen_ball
  refine ⟨Φ.source ∩ Φ ⁻¹' B, hU, ⟨hΦ, mem_ball_self hε⟩, ⟨?_⟩⟩
  have e₁ : ↥(Φ.source ∩ Φ ⁻¹' B) ≃ₜ ↥B :=
    { toFun := fun y => ⟨Φ y, y.2.2⟩
      invFun := fun z => ⟨Φ.symm z, Φ.map_target (hball z.2), by
        change Φ (Φ.symm z) ∈ B
        rw [Φ.right_inv (hball z.2)]
        exact z.2⟩
      left_inv := fun y => Subtype.ext (Φ.left_inv y.2.1)
      right_inv := fun z => Subtype.ext (Φ.right_inv (hball z.2))
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact Φ.continuousOn.comp_continuous continuous_subtype_val fun y => y.2.1
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact Φ.continuousOn_symm.comp_continuous continuous_subtype_val fun z => hball z.2 }
  have e₂ : ↥B ≃ₜ ↥(OpenPartialHomeomorph.univBall (Φ x) ε).target :=
    Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target (Φ x) hε).symm
  have e₃ : ↥(OpenPartialHomeomorph.univBall (Φ x) ε).source ≃ₜ EuclideanSpace ℝ (Fin n) :=
    (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source (Φ x) ε)).trans
      (Homeomorph.Set.univ _)
  exact (e₁.trans e₂).trans
    ((OpenPartialHomeomorph.univBall (Φ x) ε).toHomeomorphSourceTarget.symm.trans e₃)

/-! ### The dimension -/

/-- **The dimension of a closed manifold is well defined**: if a point of a closed manifold of
dimension `n` lies in the domain of an open partial homeomorphism to `ℝᵐ`, then `m = n`. -/
theorem IsClosedManifold.eq_of_mem_source {m : ℕ} (h : IsClosedManifold n X)
    (Ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin m))) {x : X} (hx : x ∈ Ψ.source) :
    m = n := by
  obtain ⟨Φ, hΦ⟩ := h.exists_chart x
  simpa using Brouwer.finrank_eq_of_mem_source (𝓡 m) (𝓡 n) Ψ Φ hx hΦ

/-- A nonempty space is a closed manifold of at most one dimension. -/
theorem IsClosedManifold.dim_unique {m : ℕ} [Nonempty X] (hm : IsClosedManifold m X)
    (hn : IsClosedManifold n X) : m = n := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨Ψ, hΨ⟩ := hm.exists_chart x
  exact hn.eq_of_mem_source Ψ hΨ

/-- The closed manifolds of dimension `0` are the finite discrete spaces. -/
theorem isClosedManifold_zero_iff : IsClosedManifold 0 X ↔ Finite X ∧ DiscreteTopology X := by
  constructor
  · intro h
    have hd : DiscreteTopology X := by
      refine discreteTopology_iff_isOpen_singleton.2 fun x => ?_
      obtain ⟨Φ, hΦ⟩ := h.exists_chart x
      have hs : Φ.source = {x} := by
        refine Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.2 hΦ)
        exact Φ.injOn hy hΦ (Subsingleton.elim _ _)
      exact hs ▸ Φ.open_source
    have := h.compactSpace
    exact ⟨finite_of_compact_of_discrete, hd⟩
  · rintro ⟨hf, hd⟩
    have : CompactSpace X := Finite.compactSpace
    refine isClosedManifold_of_compactSpace fun x => ?_
    let Ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 0)) :=
      { toFun := fun _ => 0
        invFun := fun _ => x
        source := {x}
        target := univ
        map_source' := fun _ _ => mem_univ _
        map_target' := fun _ _ => rfl
        left_inv' := fun y hy => hy.symm
        right_inv' := fun y _ => Subsingleton.elim _ _
        open_source := isOpen_discrete _
        open_target := isOpen_univ
        continuousOn_toFun := continuous_const.continuousOn
        continuousOn_invFun := continuous_const.continuousOn }
    exact ⟨Ψ, mem_singleton x⟩

/-! ### Examples -/

/-- The unit sphere of `ℝⁿ⁺¹` is a closed manifold of dimension `n`. -/
theorem isClosedManifold_sphere (n : ℕ) :
    IsClosedManifold n (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  isClosedManifold_of_compactSpace fun x =>
    (exists_sphere_euclideanChart x).imp fun _ h => h.1

/-- The circle is a closed manifold of dimension `1`. -/
theorem isClosedManifold_circle : IsClosedManifold 1 Circle :=
  .of_chartedSpace

/-- The torus is a closed manifold of dimension `2`. -/
theorem isClosedManifold_torus : IsClosedManifold 2 (Circle × Circle) :=
  isClosedManifold_circle.prod isClosedManifold_circle

/-- The 3-torus is a closed manifold of dimension `3`. -/
theorem isClosedManifold_threeTorus : IsClosedManifold 3 ((Circle × Circle) × Circle) :=
  isClosedManifold_torus.prod isClosedManifold_circle

/-- An empty space is a closed manifold of every dimension. -/
theorem isClosedManifold_of_isEmpty [IsEmpty X] : IsClosedManifold n X :=
  isClosedManifold_of_compactSpace fun x => isEmptyElim x

/-- A finite discrete space is a closed manifold of dimension `0`. -/
theorem isClosedManifold_zero_of_finite [Finite X] [DiscreteTopology X] : IsClosedManifold 0 X :=
  isClosedManifold_zero_iff.2 ⟨inferInstance, inferInstance⟩

/-! ### Spaces that are not closed manifolds -/

/-- A closed manifold of dimension `n ≥ 1` has no boundary points. -/
theorem IsClosedManifold.boundary_eq_empty [NeZero n] (h : IsClosedManifold n X) :
    boundary n X = ∅ :=
  (isClosedManifold_iff_isTopologicalManifold.1 h).2.2

/-- A space that is not compact is not a closed manifold. -/
theorem not_isClosedManifold_of_noncompactSpace [NoncompactSpace X] : ¬ IsClosedManifold n X :=
  fun h => not_compactSpace_iff.2 ‹NoncompactSpace X› h.compactSpace

/-- Euclidean space of dimension at least `1` is a manifold without boundary, but it is not a
closed manifold of any dimension, because it is not compact. -/
theorem not_isClosedManifold_euclideanSpace {m : ℕ} [NeZero n] :
    ¬ IsClosedManifold m (EuclideanSpace ℝ (Fin n)) :=
  not_isClosedManifold_of_noncompactSpace

/-- The real line is not a closed manifold. -/
theorem not_isClosedManifold_real : ¬ IsClosedManifold n ℝ :=
  not_isClosedManifold_of_noncompactSpace

/-- The unit interval is a compact manifold of dimension `1`, but not a closed manifold: its end
points are boundary points. -/
theorem not_isClosedManifold_unitInterval : ¬ IsClosedManifold 1 unitInterval := fun h => by
  have h0 : (0 : unitInterval) ∈ boundary 1 unitInterval := by
    rw [boundary_unitInterval]
    exact mem_insert 0 {1}
  rw [h.boundary_eq_empty] at h0
  exact h0

/-- The closed unit ball of `ℝⁿ`, `n ≥ 1`, is a compact manifold of dimension `n`, but not a
closed manifold: the points of the unit sphere are boundary points. -/
theorem not_isClosedManifold_closedBall [NeZero n] :
    ¬ IsClosedManifold n (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := fun h => by
  have hb := h.boundary_eq_empty
  rw [boundary_closedBall] at hb
  have h1 : ‖(EuclideanSpace.single (0 : Fin n) (1 : ℝ))‖ = 1 := by simp
  have hmem : (⟨EuclideanSpace.single (0 : Fin n) (1 : ℝ), mem_closedBall_zero_iff.2 h1.le⟩ :
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ∈
      {x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 | ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1} :=
    h1
  rw [hb] at hmem
  exact hmem

/-- The closed half-space of `ℝⁿ`, `n ≥ 1`, is not a closed manifold: the points of the bounding
hyperplane are boundary points (and it is not compact). -/
theorem not_isClosedManifold_halfSpace [NeZero n] :
    ¬ IsClosedManifold n (EuclideanHalfSpace n) := fun h => by
  have h0 : (⟨0, le_refl _⟩ : EuclideanHalfSpace n) ∈ boundary n (EuclideanHalfSpace n) := by
    rw [boundary_halfSpace]
    rfl
  rw [h.boundary_eq_empty] at h0
  exact h0

/-- The boundary of `W × [0, 1]`, for a manifold with boundary `W` of dimension `k ≥ 1`, consists
of `∂W × [0, 1]` and of the two ends `W × {0}` and `W × {1}`. -/
theorem IsTopologicalManifold.boundary_prod_unitInterval {k : ℕ} [NeZero k]
    (hW : IsTopologicalManifold k X) :
    TopManifold.boundary (k + 1) (X × unitInterval) =
      {p | p.1 ∈ TopManifold.boundary k X ∨ p.2 = 0 ∨ p.2 = 1} := by
  ext ⟨w, t⟩
  rw [mem_boundary_prod_iff_of_halfSpace_charts (hW.exists_halfSpace_chart w)
    (exists_halfSpaceChart_unitInterval t), boundary_unitInterval]
  rfl

/-- For a closed manifold `W` of dimension `n ≥ 1` the boundary of `W × [0, 1]` consists of the
two ends `W × {0}` and `W × {1}`. -/
theorem IsClosedManifold.boundary_prod_unitInterval [NeZero n] (hX : IsClosedManifold n X) :
    TopManifold.boundary (n + 1) (X × unitInterval) = {p | p.2 = 0 ∨ p.2 = 1} := by
  rw [IsTopologicalManifold.boundary_prod_unitInterval
    (isClosedManifold_iff_isTopologicalManifold.1 hX).1, hX.boundary_eq_empty]
  simp

/-- The circle is not a closed manifold of dimension `2`. -/
theorem not_isClosedManifold_two_circle : ¬ IsClosedManifold 2 Circle := fun h => by
  have := h.dim_unique isClosedManifold_circle
  omega

/-- The circle with a doubled point is compact and second countable, and every point of it lies
in the domain of an open partial homeomorphism to `ℝ¹`. -/
theorem doubledCircle_compact_secondCountable_charts :
    CompactSpace (DoubledPoint Circle 1) ∧ SecondCountableTopology (DoubledPoint Circle 1) ∧
      ∀ p : DoubledPoint Circle 1,
        ∃ Φ : OpenPartialHomeomorph (DoubledPoint Circle 1) (EuclideanSpace ℝ (Fin 1)),
          p ∈ Φ.source :=
  ⟨inferInstance, DoubledPoint.secondCountableTopology,
    DoubledPoint.exists_chart exists_chart_circle⟩

/-- The circle with a doubled point is not Hausdorff. -/
theorem not_t2Space_doubledCircle : ¬ T2Space (DoubledPoint Circle 1) :=
  DoubledPoint.not_t2Space (Circle.not_isOpen_singleton 1)

/-- The circle with a doubled point is not a closed manifold, because it is not Hausdorff. -/
theorem not_isClosedManifold_doubledCircle : ¬ IsClosedManifold 1 (DoubledPoint Circle 1) :=
  fun h => not_t2Space_doubledCircle h.t2Space

/-- The disjoint union of a point and a circle is compact and Hausdorff, but it is not a closed
manifold of any dimension: the point has a chart into `ℝ⁰` and the points of the circle have
charts into `ℝ¹`, and the dimension of a closed manifold is the same at all points. -/
theorem not_isClosedManifold_unit_sum_circle : ¬ IsClosedManifold n (Unit ⊕ Circle) := fun h => by
  have h₀ : 0 = n := by
    obtain ⟨Ψ, hΨ⟩ := (isClosedManifold_zero_of_finite (X := Unit)).exists_chart ()
    refine h.eq_of_mem_source
      ((IsOpenEmbedding.inl.toOpenPartialHomeomorph (Sum.inl : Unit → Unit ⊕ Circle)).symm.trans Ψ)
      (x := Sum.inl ()) ?_
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨by simp, ?_⟩
    rw [mem_preimage, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    exact hΨ
  have h₁ : 1 = n := by
    refine h.eq_of_mem_source
      ((IsOpenEmbedding.inr.toOpenPartialHomeomorph (Sum.inr : Circle → Unit ⊕ Circle)).symm.trans
        (chartAt (EuclideanSpace ℝ (Fin 1)) (1 : Circle))) (x := Sum.inr 1) ?_
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨by simp, ?_⟩
    rw [mem_preimage, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    exact mem_chart_source _ _
  omega

/-- The product of a nonempty closed manifold `W` of dimension `n` with the unit interval is not
a closed manifold of dimension `n + 1`: the points of `W × {0}` are boundary points. -/
theorem IsClosedManifold.not_isClosedManifold_prod_unitInterval [Nonempty X]
    (hX : IsClosedManifold n X) : ¬ IsClosedManifold (n + 1) (X × unitInterval) := fun h => by
  obtain ⟨x⟩ := ‹Nonempty X›
  have h' : IsClosedManifold (1 + n) (X × unitInterval) := Nat.add_comm n 1 ▸ h
  have hb : ((x, 0) : X × unitInterval) ∈ boundary (1 + n) (X × unitInterval) := by
    rw [mem_boundary_prod_iff' (hX.exists_chart x)
      (isTopologicalManifold_unitInterval.exists_halfSpace_chart 0), boundary_unitInterval]
    exact mem_insert 0 {1}
  rw [h'.boundary_eq_empty] at hb
  exact hb

end TopManifold

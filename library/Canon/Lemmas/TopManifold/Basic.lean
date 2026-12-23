/-
Recognising topological manifolds.
-/
import Canon.TopManifold.Basic
import Canon.Lemmas.Manifold.HalfSpaceEmbedding
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.Corner
import Canon.Lemmas.TopManifold.Obstructions
import Canon.Lemmas.TopManifold.ProdSlice
import Canon.Lemmas.Topology.CompactMoebiusBand
import Canon.Lemmas.Topology.IBundle
import Canon.Manifold3.ProperSurface
import Mathlib.Geometry.Manifold.Instances.Sphere
import Canon.Lemmas.TopManifold.Basic.Basic

/-!
# Recognising topological manifolds

A second countable Hausdorff space is an `n`-dimensional manifold as soon as every point lies in
the domain of some open partial homeomorphism to the closed half-space: where the point is sent
does not matter, because a chart that sends it off the bounding hyperplane restricts to a chart
into `ℝⁿ`.  Hence the manifolds of `TopManifold.IsTopologicalManifold` are the second countable
Hausdorff spaces that can be charted over Mathlib's `EuclideanHalfSpace n`.

## Main results

* `TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace`: the link with Mathlib's charted
  spaces.
* `TopManifold.IsTopologicalManifold.of_chartedSpace`,
  `TopManifold.IsTopologicalManifold.of_chartedSpace_euclideanSpace`: spaces charted over the
  half-space or over `ℝⁿ` are manifolds.
* `TopManifold.isTopologicalManifold_of_compactSpace`: for a compact space second countability
  is automatic; `TopManifold.isTopologicalManifold_of_isProperSurface`: the compact surfaces of
  `Manifold3.IsProperSurface` are surfaces.
* `TopManifold.IsTopologicalManifold.of_isOpenEmbedding`,
  `TopManifold.IsTopologicalManifold.of_homeomorph`: open subspaces of manifolds and spaces
  homeomorphic to manifolds are manifolds.
* `TopManifold.IsTopologicalManifold.prod`, `TopManifold.IsTopologicalManifold.prod_one`: the
  product of a manifold with a manifold without boundary, or with a manifold of dimension `1`.
* `TopManifold.IsTopologicalManifold.of_isIBundle`: the total space of an `I`-bundle over a
  manifold is a manifold of one dimension more.
* `TopManifold.IsTopologicalManifold.boundary`: the boundary of a manifold is a manifold of one
  dimension less, without boundary.
* `TopManifold.IsTopologicalManifold.eq_of_mem_source`,
  `TopManifold.IsTopologicalManifold.dim_unique`: the dimension is well defined.
* `TopManifold.IsTopologicalManifold.mem_boundary_iff`: the boundary points are the points with
  no chart of type (i).
* `TopManifold.isTopologicalManifold_euclideanSpace`, `TopManifold.isTopologicalManifold_halfSpace`,
  `TopManifold.isTopologicalManifold_closedBall`, `TopManifold.isTopologicalManifold_torus`,
  `TopManifold.isTopologicalManifold_annulus`, `TopManifold.isTopologicalManifold_solidTorus`:
  examples.
* `TopManifold.isTopologicalManifold_euclideanSpace_iff`,
  `TopManifold.not_isTopologicalManifold_sum`,
  `TopManifold.not_isTopologicalManifold_of_discreteTopology`: spaces that are not manifolds of a
  given dimension.
* `TopManifold.isTopologicalManifold_iff`: in positive dimension every point has a chart of one
  of the two types; `TopManifold.isTopologicalManifold_zero_iff`: the manifolds of dimension `0`
  are the countable discrete spaces.
-/

open Set Topology Metric
open scoped Manifold

namespace TopManifold

section AnyDimension

variable {n : ℕ} {X : Type*} [TopologicalSpace X]

/-- A manifold of dimension `0` has charts of type (i) only: every point has an open
neighbourhood homeomorphic to an open subset of the one-point space `ℝ⁰`. -/
theorem IsTopologicalManifold.exists_chart_zero (h : IsTopologicalManifold 0 X) (x : X) :
    ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 0)), x ∈ Φ.source :=
  (h.2.2 x).resolve_right fun ⟨h0, _⟩ => h0.out rfl

/-- A manifold of dimension `0` is discrete: the domain of a chart at a point is open and is
mapped injectively into a one-point space, so it is the point alone. -/
theorem IsTopologicalManifold.discreteTopology (h : IsTopologicalManifold 0 X) :
    DiscreteTopology X := by
  refine discreteTopology_iff_isOpen_singleton.2 fun x => ?_
  obtain ⟨Φ, hx⟩ := h.exists_chart_zero x
  have hs : Φ.source = {x} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => Φ.injOn hy hx (Subsingleton.elim _ _)⟩
  exact hs ▸ Φ.open_source

/-- A manifold of dimension `0` is countable: it is discrete and second countable. -/
theorem IsTopologicalManifold.countable (h : IsTopologicalManifold 0 X) : Countable X :=
  have := h.discreteTopology
  have := h.secondCountableTopology
  TopologicalSpace.separableSpace_iff_countable.1 inferInstance

/-- Every point of a discrete space has an open neighbourhood, the point itself, that is
homeomorphic to the one-point space `ℝ⁰`. -/
theorem exists_chart_zero_of_discreteTopology [DiscreteTopology X] (x : X) :
    ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 0)), x ∈ Φ.source :=
  ⟨{  toFun := fun _ => 0
      invFun := fun _ => x
      source := {x}
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun _ _ => rfl
      left_inv' := fun _ hy => hy.symm
      right_inv' := fun _ _ => Subsingleton.elim _ _
      open_source := isOpen_discrete _
      open_target := isOpen_univ
      continuousOn_toFun := continuousOn_const
      continuousOn_invFun := continuousOn_const }, rfl⟩

/-- **Dimension zero**: the manifolds of dimension `0` are the countable discrete spaces. -/
theorem isTopologicalManifold_zero_iff :
    IsTopologicalManifold 0 X ↔ Countable X ∧ DiscreteTopology X := by
  constructor
  · exact fun h => ⟨h.countable, h.discreteTopology⟩
  · rintro ⟨_, _⟩
    exact isTopologicalManifold_of_forall_exists_euclidean_chart
      exists_chart_zero_of_discreteTopology

/-- An open subset of a manifold is a manifold of the same dimension. -/
theorem IsTopologicalManifold.of_isOpen (h : IsTopologicalManifold n X) {U : Set X}
    (hU : IsOpen U) : IsTopologicalManifold n U :=
  h.of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal

/-- A nonempty space is a manifold of at most one dimension. -/
theorem IsTopologicalManifold.dim_unique {m : ℕ} [Nonempty X] (hm : IsTopologicalManifold m X)
    (hn : IsTopologicalManifold n X) : m = n := by
  obtain ⟨x⟩ := ‹Nonempty X›
  rcases hm.2.2 x with ⟨Ψ, hΨ⟩ | ⟨_, Ψ, hΨ, -⟩
  · exact hn.eq_of_mem_source Ψ hΨ
  · rcases hn.2.2 x with ⟨Φ, hΦ⟩ | ⟨_, Φ, hΦ, -⟩
    · simpa using Brouwer.finrank_eq_of_mem_source (𝓡∂ m) (𝓡 n) Ψ Φ hΨ hΦ
    · simpa using Brouwer.finrank_eq_of_mem_source (𝓡∂ m) (𝓡∂ n) Ψ Φ hΨ hΦ

/-- A second countable Hausdorff space charted over `ℝⁿ` is a manifold. -/
theorem IsTopologicalManifold.of_chartedSpace_euclideanSpace [SecondCountableTopology X]
    [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] : IsTopologicalManifold n X :=
  isTopologicalManifold_of_forall_exists_euclidean_chart fun x =>
    ⟨chartAt (EuclideanSpace ℝ (Fin n)) x, mem_chart_source _ x⟩

end AnyDimension

variable {n : ℕ} [NeZero n] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A compact surface properly embedded in a space, in the sense of `Manifold3.IsProperSurface`,
is a surface. -/
theorem isTopologicalManifold_of_isProperSurface {S : Set X} (h : Manifold3.IsProperSurface S) :
    IsTopologicalManifold 2 S :=
  have : CompactSpace S := isCompact_iff_compactSpace.1 h.1
  have : T2Space S := h.2.1
  isTopologicalManifold_of_compactSpace h.2.2.1

/-! ### Products with manifolds of dimension one, and `I`-bundles -/

section Products

variable {k : ℕ} [NeZero k]

/-- The product of a manifold of dimension `k` and a manifold of dimension `1`, both possibly
with boundary, is a manifold of dimension `k + 1`: the corners are straightened. -/
theorem IsTopologicalManifold.prod_one (hY : IsTopologicalManifold k Y)
    (hX : IsTopologicalManifold 1 X) : IsTopologicalManifold (k + 1) (Y × X) := by
  have := hY.secondCountableTopology
  have := hY.t2Space
  have := hX.secondCountableTopology
  have := hX.t2Space
  refine isTopologicalManifold_of_forall_exists_chart fun p => ?_
  obtain ⟨ψ, hψ⟩ := hY.exists_halfSpace_chart p.1
  obtain ⟨φ, hφ⟩ := hX.exists_halfSpace_chart p.2
  obtain ⟨Θ, hΘ, -⟩ := exists_chart_prod_of_halfSpace_charts ψ hψ φ hφ
  exact ⟨Θ, hΘ⟩

/-- The total space of an `I`-bundle over a manifold of dimension `k`, possibly with boundary, is
a manifold of dimension `k + 1`. -/
theorem IsTopologicalManifold.of_isIBundle {E B : Type*} [TopologicalSpace E]
    [TopologicalSpace B] {p : E → B} (h : IsIBundle p) (hB : IsTopologicalManifold k B) :
    IsTopologicalManifold (k + 1) E := by
  have := hB.secondCountableTopology
  have := hB.t2Space
  have := h.secondCountableTopology
  have := h.t2Space
  refine isTopologicalManifold_of_forall_exists_chart fun x => ?_
  obtain ⟨φ, hφ⟩ := hB.exists_halfSpace_chart (p x)
  obtain ⟨ψ, hψ⟩ := h.exists_chart_prod φ hφ
  obtain ⟨Θ, hΘ, -⟩ := exists_chart_prod_of_halfSpace_charts
    (OpenPartialHomeomorph.refl (EuclideanHalfSpace k)) (mem_univ (ψ x).1)
    (chartAt (EuclideanHalfSpace 1) (ψ x).2) (mem_chart_source _ _)
  exact ⟨ψ.trans Θ, hψ, hΘ⟩

end Products

/-! ### The boundary of a manifold -/

omit [NeZero n] in
/-- Every point of the boundary of a space, seen as a manifold of dimension `n + 1`, has a
neighbourhood in the boundary that is homeomorphic to an open subset of `ℝⁿ`: a chart of type
(ii) at the point, restricted to the boundary, with the half-space coordinate forgotten. -/
theorem exists_chart_boundary (x : boundary (n + 1) X) :
    ∃ Ψ : OpenPartialHomeomorph (boundary (n + 1) X) (EuclideanSpace ℝ (Fin n)),
      x ∈ Ψ.source := by
  obtain ⟨Φ, hx, h0⟩ := x.2
  have h : HasBoundaryChartAt (n + 1) (n + 1) (univ : Set X) (x : X) := by
    refine ⟨Nat.succ_pos n, Φ, hx, h0, ?_⟩
    have : {y : EuclideanHalfSpace (n + 1) | y.1 ∈ coordPlane (n + 1) (n + 1)} = univ :=
      eq_univ_of_forall fun y i hi => absurd i.2 (not_lt.2 hi)
    rw [this, inter_univ, inter_univ, Φ.image_source_eq_target]
  obtain ⟨Ψ, hΨ, -⟩ := h.hasFlatChartAt_boundary
  exact ⟨Ψ, hΨ⟩

omit [NeZero n] in
/-- The boundary of a manifold of dimension `n + 1` is a manifold of dimension `n`, for every
`n`: the boundary of a manifold of dimension `1` is a countable discrete space. -/
theorem IsTopologicalManifold.isTopologicalManifold_boundary
    (h : IsTopologicalManifold (n + 1) X) : IsTopologicalManifold n (boundary (n + 1) X) := by
  have := h.secondCountableTopology
  have := h.t2Space
  exact isTopologicalManifold_of_forall_exists_euclidean_chart exists_chart_boundary

/-- **The boundary of a manifold is a manifold without boundary**: the boundary of a manifold of
dimension `n + 1` is a manifold of dimension `n`, and its own boundary is empty. -/
theorem IsTopologicalManifold.boundary (h : IsTopologicalManifold (n + 1) X) :
    IsTopologicalManifold n (boundary (n + 1) X) ∧ boundary n (boundary (n + 1) X) = ∅ :=
  ⟨h.isTopologicalManifold_boundary,
    boundary_eq_empty_of_forall_exists_chart exists_chart_boundary⟩

/-! ### Values -/

/-- The closed half-space of `ℝⁿ` is an `n`-dimensional manifold. -/
theorem isTopologicalManifold_halfSpace : IsTopologicalManifold n (EuclideanHalfSpace n) :=
  have : SecondCountableTopology (EuclideanHalfSpace n) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})
  have : T2Space (EuclideanHalfSpace n) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})
  .of_chartedSpace

/-- The circle is a `1`-dimensional manifold. -/
theorem isTopologicalManifold_circle : IsTopologicalManifold 1 Circle :=
  .of_chartedSpace_euclideanSpace

/-- The real line is a `1`-dimensional manifold. -/
theorem isTopologicalManifold_real : IsTopologicalManifold 1 ℝ :=
  isTopologicalManifold_euclideanSpace.of_homeomorph
    ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ))

/-- The closed unit ball of `ℝⁿ` is an `n`-dimensional manifold. -/
theorem isTopologicalManifold_closedBall :
    IsTopologicalManifold n (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  isTopologicalManifold_of_forall_exists_chart exists_closedBall_chart

/-- The closed unit disc of `ℂ` is a surface. -/
theorem isTopologicalManifold_complexClosedBall : IsTopologicalManifold 2 (closedBall (0 : ℂ) 1) :=
  isTopologicalManifold_of_forall_exists_chart Manifold3.exists_complexClosedBall_chart

/-- The torus is a surface. -/
theorem isTopologicalManifold_torus : IsTopologicalManifold 2 (Circle × Circle) :=
  ⟨inferInstance, inferInstance, fun p => Or.inl (exists_chart_circle_prod_circle p)⟩

/-- The annulus `[0, 1] × S¹` is a surface. -/
theorem isTopologicalManifold_annulus : IsTopologicalManifold 2 (unitInterval × Circle) :=
  isTopologicalManifold_unitInterval.prod (k := 1) (m := 1) exists_chart_circle

/-- The solid torus `D² × S¹` is a `3`-dimensional manifold. -/
theorem isTopologicalManifold_solidTorus :
    IsTopologicalManifold 3 (closedBall (0 : ℂ) 1 × Circle) :=
  isTopologicalManifold_complexClosedBall.prod (k := 2) (m := 1) exists_chart_circle

/-- The `2`-sphere is a surface. -/
theorem isTopologicalManifold_sphere :
    IsTopologicalManifold 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  .of_chartedSpace_euclideanSpace

/-- The thickened torus `T² × [0, 1]` is a `3`-dimensional manifold. -/
theorem isTopologicalManifold_thickenedTorus :
    IsTopologicalManifold 3 (unitInterval × (Circle × Circle)) :=
  isTopologicalManifold_unitInterval.prod (k := 1) (m := 2) exists_chart_circle_prod_circle

/-- The 3-torus `T² × S¹` is a `3`-dimensional manifold. -/
theorem isTopologicalManifold_threeTorus :
    IsTopologicalManifold 3 ((Circle × Circle) × Circle) :=
  ⟨inferInstance, inferInstance, fun p => Or.inl
    (exists_chart_prod (k := 2) (m := 1) (exists_chart_circle_prod_circle p.1)
      (exists_chart_circle p.2))⟩

/-- The square `[0, 1] × [0, 1]` is a surface. -/
theorem isTopologicalManifold_square : IsTopologicalManifold 2 (unitInterval × unitInterval) :=
  isTopologicalManifold_unitInterval.prod_one isTopologicalManifold_unitInterval

/-- The closed Möbius band is a surface. -/
theorem isTopologicalManifold_compactMoebiusBand : IsTopologicalManifold 2 CompactMoebiusBand :=
  IsTopologicalManifold.of_isIBundle (k := 1) (p := CompactMoebiusBand.proj)
    CompactMoebiusBand.exists_trivialization isTopologicalManifold_circle

omit [NeZero n] in
/-- `ℝⁿ` is an `m`-dimensional manifold only for `m = n`. -/
theorem isTopologicalManifold_euclideanSpace_iff {m : ℕ} :
    IsTopologicalManifold m (EuclideanSpace ℝ (Fin n)) ↔ m = n := by
  constructor
  · intro h
    exact (h.eq_of_mem_source (OpenPartialHomeomorph.refl _) (mem_univ 0)).symm
  · rintro rfl
    exact isTopologicalManifold_euclideanSpace

/-- The circle is not a surface. -/
theorem not_isTopologicalManifold_two_circle : ¬ IsTopologicalManifold 2 Circle := fun h => by
  have := h.eq_of_mem_source (chartAt (EuclideanSpace ℝ (Fin 1)) (1 : Circle))
    (mem_chart_source _ _)
  omega

omit [NeZero n] in
/-- The disjoint union of `ℝᵏ` and `ℝᵐ` with `k ≠ m` is not a manifold of any dimension. -/
theorem not_isTopologicalManifold_sum {k m : ℕ} (hkm : k ≠ m) :
    ¬ IsTopologicalManifold n (EuclideanSpace ℝ (Fin k) ⊕ EuclideanSpace ℝ (Fin m)) := fun h => by
  have h₁ := h.eq_of_mem_source (IsOpenEmbedding.inl.toOpenPartialHomeomorph (Sum.inl :
      EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) ⊕ EuclideanSpace ℝ (Fin m))).symm
    (x := Sum.inl 0) (by simp)
  have h₂ := h.eq_of_mem_source (IsOpenEmbedding.inr.toOpenPartialHomeomorph (Sum.inr :
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) ⊕ EuclideanSpace ℝ (Fin m))).symm
    (x := Sum.inr 0) (by simp)
  exact hkm (h₁.trans h₂.symm)

/-- A nonempty discrete space is not a manifold of positive dimension. -/
theorem not_isTopologicalManifold_of_discreteTopology [DiscreteTopology X] [Nonempty X] :
    ¬ IsTopologicalManifold n X := fun h => by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨Ψ, hΨ⟩ := exists_chart_zero_of_discreteTopology x
  exact NeZero.ne n (h.eq_of_mem_source Ψ hΨ).symm

end TopManifold

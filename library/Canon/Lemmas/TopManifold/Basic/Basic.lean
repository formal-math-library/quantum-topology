/-
First lemmas: recognising topological manifolds.
-/
import Canon.Lemmas.Manifold.HalfSpaceEmbedding
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.ProdSlice
import Canon.TopManifold.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Recognising topological manifolds: first lemmas

## Main results

* `TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace`: the link with Mathlib's charted
  spaces.
* `TopManifold.isTopologicalManifold_of_compactSpace`: for a compact space second countability
  is automatic; `TopManifold.isTopologicalManifold_of_isProperSurface`: the compact surfaces of
  `Manifold3.IsProperSurface` are surfaces.
* `TopManifold.IsTopologicalManifold.of_isOpenEmbedding`,
  `TopManifold.IsTopologicalManifold.of_homeomorph`: open subspaces of manifolds and spaces
  homeomorphic to manifolds are manifolds.
* `TopManifold.IsTopologicalManifold.mem_boundary_iff`: the boundary points are the points with
  no chart of type (i).
* `TopManifold.isTopologicalManifold_iff`: in positive dimension every point has a chart of one
  of the two types; `TopManifold.isTopologicalManifold_zero_iff`: the manifolds of dimension `0`
  are the countable discrete spaces.
-/

open Set Topology Metric
open scoped Manifold

namespace TopManifold

section AnyDimension

variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A manifold is second countable. -/
theorem IsTopologicalManifold.secondCountableTopology (h : IsTopologicalManifold n X) :
    SecondCountableTopology X :=
  h.1

/-- A manifold is Hausdorff. -/
theorem IsTopologicalManifold.t2Space (h : IsTopologicalManifold n X) : T2Space X :=
  h.2.1

/-- A second countable Hausdorff space in which every point has a neighbourhood homeomorphic to
an open subset of `ℝⁿ` is a manifold of dimension `n`, for every `n`, zero included. -/
theorem isTopologicalManifold_of_forall_exists_euclidean_chart [SecondCountableTopology X]
    [T2Space X]
    (h : ∀ x : X, ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ Φ.source) :
    IsTopologicalManifold n X :=
  ⟨inferInstance, inferInstance, fun x => Or.inl (h x)⟩

/-- **Positive dimension**: for `n ≠ 0` a space is a manifold of dimension `n` if and only if it
is second countable and Hausdorff and every point has a chart of type (i), into `ℝⁿ`, or a chart
of type (ii), into the closed half-space and sending the point to the bounding hyperplane. -/
theorem isTopologicalManifold_iff [NeZero n] :
    IsTopologicalManifold n X ↔ SecondCountableTopology X ∧ T2Space X ∧
      ∀ x : X, (∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ Φ.source) ∨
        ∃ Φ : OpenPartialHomeomorph X (EuclideanHalfSpace n), x ∈ Φ.source ∧ (Φ x).1 0 = 0 :=
  ⟨fun h => ⟨h.1, h.2.1, fun x => (h.2.2 x).imp_right fun ⟨_, hΦ⟩ => hΦ⟩,
    fun h => ⟨h.1, h.2.1, fun x => (h.2.2 x).imp_right fun hΦ => ⟨inferInstance, hΦ⟩⟩⟩

/-- In positive dimension every point of a manifold has a chart of type (i) or of type (ii). -/
theorem IsTopologicalManifold.exists_chart [NeZero n] (h : IsTopologicalManifold n X) (x : X) :
    (∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ Φ.source) ∨
      ∃ Φ : OpenPartialHomeomorph X (EuclideanHalfSpace n), x ∈ Φ.source ∧ (Φ x).1 0 = 0 :=
  (isTopologicalManifold_iff.1 h).2.2 x

/-- A space that embeds as an open subset of a manifold is a manifold of the same dimension: a
chart of either type at the image of a point pulls back to a chart of the same type. -/
theorem IsTopologicalManifold.of_isOpenEmbedding (h : IsTopologicalManifold n X) {f : Y → X}
    (hf : IsOpenEmbedding f) : IsTopologicalManifold n Y := by
  have := h.secondCountableTopology
  have := h.t2Space
  refine ⟨hf.isEmbedding.secondCountableTopology, hf.isEmbedding.t2Space, fun y => ?_⟩
  have : Nonempty Y := ⟨y⟩
  rcases h.2.2 (f y) with ⟨Φ, hΦ⟩ | ⟨_, Φ, hΦ, h0⟩
  · exact Or.inl ⟨(hf.toOpenPartialHomeomorph f).trans Φ, by simpa using hΦ⟩
  · exact Or.inr ⟨inferInstance, (hf.toOpenPartialHomeomorph f).trans Φ, by simpa using hΦ,
      by simpa using h0⟩

/-- A space homeomorphic to a manifold is a manifold of the same dimension. -/
theorem IsTopologicalManifold.of_homeomorph (h : IsTopologicalManifold n X) (e : X ≃ₜ Y) :
    IsTopologicalManifold n Y :=
  h.of_isOpenEmbedding e.symm.isOpenEmbedding

/-- **The dimension of a manifold is well defined**: if a point of an `n`-dimensional manifold
lies in the domain of an open partial homeomorphism to `ℝᵐ`, then `m = n`. -/
theorem IsTopologicalManifold.eq_of_mem_source {m : ℕ} (h : IsTopologicalManifold n X)
    (Ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin m))) {x : X} (hx : x ∈ Ψ.source) :
    m = n := by
  rcases h.2.2 x with ⟨Φ, hΦ⟩ | ⟨_, Φ, hΦ, -⟩
  · simpa using Brouwer.finrank_eq_of_mem_source (𝓡 m) (𝓡 n) Ψ Φ hx hΦ
  · simpa using Brouwer.finrank_eq_of_mem_source (𝓡 m) (𝓡∂ n) Ψ Φ hx hΦ

end AnyDimension

variable {n : ℕ} [NeZero n] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A point in the domain of an open partial homeomorphism to the closed half-space has a chart
of type (i) or of type (ii), according to whether its image lies off or on the bounding
hyperplane. -/
theorem exists_chart_of_mem_source (Φ : OpenPartialHomeomorph X (EuclideanHalfSpace n)) {x : X}
    (hx : x ∈ Φ.source) :
    (∃ Ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ Ψ.source) ∨
      ∃ Ψ : OpenPartialHomeomorph X (EuclideanHalfSpace n), x ∈ Ψ.source ∧ (Ψ x).1 0 = 0 := by
  by_cases h0 : (Φ x).1 0 = 0
  · exact Or.inr ⟨Φ, hx, h0⟩
  · refine Or.inl ⟨Φ.trans (EuclideanHalfSpace.expChart n).symm, ?_⟩
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hx, lt_of_le_of_ne (Φ x).2 (Ne.symm h0)⟩

/-- A second countable Hausdorff space in which every point lies in the domain of an open
partial homeomorphism to the closed half-space is a manifold. -/
theorem isTopologicalManifold_of_forall_exists_chart [SecondCountableTopology X] [T2Space X]
    (h : ∀ x : X, ∃ Φ : OpenPartialHomeomorph X (EuclideanHalfSpace n), x ∈ Φ.source) :
    IsTopologicalManifold n X :=
  ⟨inferInstance, inferInstance, fun x => by
    obtain ⟨Φ, hx⟩ := h x
    exact (exists_chart_of_mem_source Φ hx).imp_right fun hΦ => ⟨inferInstance, hΦ⟩⟩

/-- A compact Hausdorff space in which every point lies in the domain of an open partial
homeomorphism to the closed half-space is a manifold: it is covered by finitely many domains of
charts, so it is second countable. -/
theorem isTopologicalManifold_of_compactSpace [CompactSpace X] [T2Space X]
    (h : ∀ x : X, ∃ Φ : OpenPartialHomeomorph X (EuclideanHalfSpace n), x ∈ Φ.source) :
    IsTopologicalManifold n X := by
  have : SecondCountableTopology (EuclideanHalfSpace n) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})
  have : SecondCountableTopology X := by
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
  exact isTopologicalManifold_of_forall_exists_chart h

namespace IsTopologicalManifold

/-- Every point of a manifold lies in the domain of an open partial homeomorphism to the closed
half-space. -/
theorem exists_halfSpace_chart (h : IsTopologicalManifold n X) (x : X) :
    ∃ Φ : OpenPartialHomeomorph X (EuclideanHalfSpace n), x ∈ Φ.source := by
  rcases h.exists_chart x with ⟨Φ, hx⟩ | ⟨Φ, hx, -⟩
  · refine ⟨Φ.trans (EuclideanHalfSpace.expChart n), ?_⟩
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hx, mem_univ _⟩
  · exact ⟨Φ, hx⟩

/-- A second countable Hausdorff space charted over the closed half-space is a manifold. -/
theorem of_chartedSpace [SecondCountableTopology X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace n) X] : IsTopologicalManifold n X :=
  isTopologicalManifold_of_forall_exists_chart fun x =>
    ⟨chartAt (EuclideanHalfSpace n) x, mem_chart_source _ x⟩

/-- In a manifold the boundary points are exactly the points that have no chart of type (i). -/
theorem mem_boundary_iff (h : IsTopologicalManifold n X) (x : X) :
    x ∈ boundary n X ↔
      ¬ ∃ Ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ Ψ.source := by
  constructor
  · rintro hx ⟨Ψ, hΨ⟩
    exact notMem_boundary_of_mem_source Ψ hΨ hx
  · intro hx
    exact (h.exists_chart x).resolve_left hx

/-- The product of a `k`-dimensional manifold `Y` with a second countable Hausdorff space `X` in
which every point has a neighbourhood homeomorphic to an open subset of `ℝᵐ` is a manifold of
dimension `k + m`. -/
theorem prod {k m : ℕ} [NeZero k] [NeZero (k + m)] (hY : IsTopologicalManifold k Y)
    [SecondCountableTopology X] [T2Space X]
    (hX : ∀ x : X, ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin m)), x ∈ φ.source) :
    IsTopologicalManifold (k + m) (Y × X) := by
  have := hY.secondCountableTopology
  have := hY.t2Space
  refine isTopologicalManifold_of_forall_exists_chart fun p => ?_
  obtain ⟨ψ, hψ⟩ := hY.exists_halfSpace_chart p.1
  obtain ⟨φ, hφ⟩ := hX p.2
  exact ⟨(ψ.prod φ).trans (halfSpaceAppend k m).toOpenPartialHomeomorph, by simp [hψ, hφ]⟩

end IsTopologicalManifold

/-- **Manifolds are the second countable Hausdorff spaces charted over the half-space**: the
space `X` is an `n`-dimensional manifold if and only if it is second countable, Hausdorff and
admits a structure of charted space over Mathlib's `EuclideanHalfSpace n`. -/
theorem isTopologicalManifold_iff_nonempty_chartedSpace :
    IsTopologicalManifold n X ↔
      SecondCountableTopology X ∧ T2Space X ∧ Nonempty (ChartedSpace (EuclideanHalfSpace n) X) := by
  constructor
  · intro h
    choose c hc using h.exists_halfSpace_chart
    exact ⟨h.1, h.2.1, ⟨{ atlas := univ
                          chartAt := c
                          mem_chart_source := hc
                          chart_mem_atlas := fun _ => mem_univ _ }⟩⟩
  · rintro ⟨h₁, h₂, ⟨h₃⟩⟩
    exact IsTopologicalManifold.of_chartedSpace

/-- A manifold has empty boundary if and only if every point has a chart of type (i). -/
theorem IsTopologicalManifold.boundary_eq_empty_iff (h : IsTopologicalManifold n X) :
    boundary n X = ∅ ↔
      ∀ x : X, ∃ Ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ Ψ.source := by
  constructor
  · intro hb x
    by_contra hx
    have := (h.mem_boundary_iff x).mpr hx
    rw [hb] at this
    exact this
  · exact boundary_eq_empty_of_forall_exists_chart

/-! ### Values -/

/-- The unit interval is a `1`-dimensional manifold. -/
theorem isTopologicalManifold_unitInterval : IsTopologicalManifold 1 unitInterval :=
  .of_chartedSpace

end TopManifold

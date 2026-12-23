/-
First properties and standard examples of submanifolds of topological manifolds.
-/
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.FlatChart

/-!
# Submanifolds: first properties and the standard examples: basic lemmas

Lemmas on the notions of `Canon/TopManifold/Submanifold.lean`:

* invariance of submanifolds and proper submanifolds under homeomorphisms of the ambient space,
  as equivalences (the implications are in `Canon/Lemmas/TopManifold/FlatChart.lean`);
* the model planes, `ℝⁿ`, the closed half-space and the closed unit ball as proper submanifolds;
* the flat `k`-disc in the closed unit ball of `ℝⁿ` and the great `k`-sphere in the unit sphere of
  `ℝⁿ⁺¹` are proper `k`-dimensional submanifolds;
* locally flat knots `f : S¹ → Y` and their images: a set is the image of a knot exactly when it
  is a proper `1`-dimensional submanifold homeomorphic to the circle
  (`isKnotImage_iff_exists_isLocallyFlatKnot`); the standard unknot `greatCircleKnot` of the
  `3`-sphere, with image the great circle `x₂ = x₃ = 0`;
* closed discs and half-planes in `ℝⁿ` are submanifolds with charts of type (γ);
* a proper submanifold of codimension `0` is open and closed, so a closed half-space is not
  proper; a point is not a submanifold of positive dimension; a punctured plane is a submanifold
  that is not proper;
* by invariance of domain, charts of type (β) sit exactly at the points of the boundary
  `TopManifold.boundary n M` of the ambient space (`HasBoundaryChartAt.mem_boundary`,
  `HasFlatChartAt.notMem_boundary`, `IsProperSubmanifold.hasBoundaryChartAt_iff_mem_boundary`),
  and the image of an open subset of `ℝⁿ` under a continuous injective map into an `n`-manifold
  is an open submanifold (`isSubmanifold_image_of_continuousOn_of_injOn`);
* a set that is locally Euclidean of dimension `k` at a point has no chart of type (β) or (γ) of
  dimension `k` there (`not_hasBoundaryChartAt_of_chart`,
  `not_hasInteriorBoundaryChartAt_of_chart`); so the images of locally flat knots only have
  charts of type (α), miss the boundary of the ambient space, and are the submanifolds of
  dimension one homeomorphic to the circle (`isKnotImage_iff_isSubmanifold`);
* if a set homeomorphic to the closed unit disc has a chart of type (α), respectively (β), of
  dimension two at a point, this point corresponds to a point of the open disc, respectively of
  the unit circle (`norm_lt_one_of_hasFlatChartAt`, `norm_eq_one_of_hasBoundaryChartAt`); so a
  closed disc in `ℝ⁴` is not a proper submanifold (`not_isProperSubmanifold_closedDisc`);
* at a point of a submanifold `S` of dimension `k` with a chart of type (α), the ambient
  `(k + m)`-manifold contains an embedded bidisc `Dᵏ × Dᵐ` centred at the point that meets `S`
  exactly in `Dᵏ × {0}` and misses the boundary (`HasFlatChartAt.exists_isEmbedding_bidisc`); at
  a point with a chart of type (β) it contains an embedded half bidisc that meets `S` in its core
  and the boundary in a face (`HasBoundaryChartAt.exists_isEmbedding_halfBidisc`).
-/

open Set Metric

namespace TopManifold

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

/-! ### The model planes -/

/-- The model `n`-plane of `ℝⁿ` is the whole space. -/
theorem coordPlane_self (n : ℕ) : coordPlane n n = univ := by
  ext y
  simp only [coordPlane, mem_ofPred_eq, mem_univ, iff_true]
  intro i hi
  exact absurd i.2 (not_lt.2 hi)

section Boundary

variable {n : ℕ} [NeZero n]

/-! ### Submanifold charts and the boundary of the ambient manifold -/

/-- A submanifold chart of type (β) at `x` makes `x` a boundary point of the ambient space. -/
theorem HasBoundaryChartAt.mem_boundary {k : ℕ} {S : Set M} {x : M}
    (h : HasBoundaryChartAt n k S x) : x ∈ boundary n M := by
  obtain ⟨-, Ψ, hxs, hx0, -⟩ := h
  exact ⟨Ψ, hxs, hx0⟩

/-- A submanifold chart of type (α) only exists away from the boundary of the ambient space. -/
theorem HasFlatChartAt.notMem_boundary {k : ℕ} {S : Set M} {x : M}
    (h : HasFlatChartAt n k S x) : x ∉ boundary n M := by
  obtain ⟨Φ, hxs, -⟩ := h
  exact notMem_boundary_of_mem_source Φ hxs

/-- A proper submanifold has its charts of type (β) exactly at its points on the boundary of the
ambient space. -/
theorem IsProperSubmanifold.hasBoundaryChartAt_iff_mem_boundary {k : ℕ} {S : Set M}
    (h : IsProperSubmanifold n k S) {x : M} (hx : x ∈ S) :
    HasBoundaryChartAt n k S x ↔ x ∈ boundary n M := by
  refine ⟨fun hβ => hβ.mem_boundary, fun hb => ?_⟩
  rcases h.2.2 x hx with hα | hβ
  · exact absurd hb hα.notMem_boundary
  · exact hβ

/-- A proper submanifold has its charts of type (α) exactly at its points off the boundary of the
ambient space. -/
theorem IsProperSubmanifold.hasFlatChartAt_iff_notMem_boundary {k : ℕ} {S : Set M}
    (h : IsProperSubmanifold n k S) {x : M} (hx : x ∈ S) :
    HasFlatChartAt n k S x ↔ x ∉ boundary n M := by
  refine ⟨fun hα => hα.notMem_boundary, fun hb => ?_⟩
  rcases h.2.2 x hx with hα | hβ
  · exact hα
  · exact absurd hβ.mem_boundary hb

end Boundary

/-! ### Submanifolds that are manifolds without boundary have no charts of type (β) or (γ) -/

/-- The first `k` coordinates of a point of `ℝⁿ`, filled up with zeros if `n < k`. -/
noncomputable def coordProj (n k : ℕ) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i : Fin k => if h : (i : ℕ) < n then y ⟨i, h⟩ else 0

/-- Taking the first `k` coordinates is continuous. -/
theorem continuous_coordProj (n k : ℕ) : Continuous (coordProj n k) := by
  unfold coordProj
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  by_cases h : (i : ℕ) < n
  · simp only [dif_pos h]
    fun_prop
  · simp only [dif_neg h]
    fun_prop

/-- Taking the first `k` coordinates keeps the coordinate of index `0`. -/
theorem coordProj_zero {n k : ℕ} [NeZero n] [NeZero k] (y : EuclideanSpace ℝ (Fin n)) :
    coordProj n k y 0 = y 0 := by
  have h : ((0 : Fin k) : ℕ) < n := by
    rw [Fin.val_zero]
    exact Nat.pos_of_ne_zero (NeZero.ne n)
  change (if h : ((0 : Fin k) : ℕ) < n then y ⟨((0 : Fin k) : ℕ), h⟩ else 0) = y 0
  rw [dif_pos h]
  exact congrArg (fun j : Fin n => y j) (Fin.ext (by simp))

/-- On the model plane `coordPlane n k` the first `k` coordinates determine the point. -/
theorem injOn_coordProj (n k : ℕ) : InjOn (coordProj n k) (coordPlane n k) := by
  intro y hy y' hy' h
  ext i
  by_cases hik : k ≤ (i : ℕ)
  · rw [hy i hik, hy' i hik]
  · have hi : (i : ℕ) < k := not_le.1 hik
    have := congrArg (fun v : EuclideanSpace ℝ (Fin k) => v ⟨i, hi⟩) h
    change (if h : (i : ℕ) < n then y ⟨i, h⟩ else 0) = (if h : (i : ℕ) < n then y' ⟨i, h⟩ else 0)
      at this
    rwa [dif_pos i.2, dif_pos i.2] at this

end TopManifold

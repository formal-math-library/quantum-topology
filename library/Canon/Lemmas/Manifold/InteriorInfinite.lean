/-
The interior of a manifold with corners is dense and, in positive dimension, infinite.
-/
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The interior of a manifold with corners is dense

Near every point of a manifold with corners of class `C^1`, the extended chart covers a nonempty
open set of the model vector space all of whose points come from interior points of the
manifold, because the range of the model is a convex set with nonempty interior.  Hence the
interior of the manifold is dense, and it is infinite if the manifold is not empty and its model
vector space is not trivial; then there are `n` distinct interior points for every `n`.

## Main results

* `ModelWithCorners.dense_interior`: the interior of a manifold with corners is dense.
* `ModelWithCorners.infinite_interior`: the interior of a nonempty manifold of positive dimension
  is infinite.
* `ModelWithCorners.exists_injective_mem_interior`: such a manifold has `n` distinct interior
  points, for every `n`.
-/

open Set
open scoped Manifold Topology

namespace ModelWithCorners

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- Near every point `p` of a manifold with corners, the extended chart at `p` covers a nonempty
open set of the model vector space which its inverse maps into a given neighbourhood of `p` and
into the interior of the manifold. -/
theorem exists_isOpen_symm_mem_interior (p : M) {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ W : Set E, IsOpen W ∧ W.Nonempty ∧ W ⊆ (extChartAt I p).target ∧
      ∀ y ∈ W, (extChartAt I p).symm y ∈ U ∩ I.interior M := by
  have h1 : (extChartAt I p).target ∈ 𝓝[range I] (extChartAt I p p) :=
    extChartAt_target_mem_nhdsWithin p
  have h2 : (extChartAt I p).symm ⁻¹' U ∈ 𝓝[range I] (extChartAt I p p) := by
    refine mem_nhdsWithin_of_mem_nhds ((continuousAt_extChartAt_symm p).preimage_mem_nhds ?_)
    rwa [extChartAt_to_inv]
  obtain ⟨O, hO, hyO, hOA⟩ := mem_nhdsWithin.1 (Filter.inter_mem h1 h2)
  have hcl : extChartAt I p p ∈ closure (interior (range I)) := by
    rw [I.convex_range.closure_interior_eq_closure_of_nonempty_interior I.nonempty_interior]
    exact subset_closure (mem_range_self _)
  obtain ⟨y, hy⟩ := mem_closure_iff.1 hcl O hO hyO
  refine ⟨O ∩ interior (range I), hO.inter isOpen_interior, ⟨y, hy⟩,
    fun z hz => (hOA ⟨hz.1, interior_subset hz.2⟩).1, fun z hz => ?_⟩
  have hzA := hOA ⟨hz.1, interior_subset hz.2⟩
  refine ⟨hzA.2, ?_⟩
  have hsrc : (extChartAt I p).symm z ∈ (chartAt H p).source := by
    have := (extChartAt I p).map_target hzA.1
    rwa [extChartAt_source] at this
  refine (I.isInteriorPoint_iff_of_mem_atlas one_ne_zero (chart_mem_atlas H p) hsrc).2 ?_
  have hz' : (chartAt H p).extend I ((extChartAt I p).symm z) = z :=
    (extChartAt I p).right_inv hzA.1
  rw [hz']
  exact mem_interior.2 ⟨O ∩ interior (range I),
    fun w hw => (hOA ⟨hw.1, interior_subset hw.2⟩).1, hO.inter isOpen_interior, hz⟩

/-- The interior of a manifold with corners is dense. -/
theorem dense_interior : Dense (I.interior M) := by
  intro p
  refine mem_closure_iff_nhds.2 fun U hU => ?_
  obtain ⟨W, -, ⟨y, hy⟩, -, hW⟩ := I.exists_isOpen_symm_mem_interior p hU
  exact ⟨_, hW y hy⟩

/-- The interior of a nonempty manifold with corners of positive dimension is infinite. -/
theorem infinite_interior [Nonempty M] [Nontrivial E] : (I.interior M).Infinite := by
  obtain ⟨p⟩ := ‹Nonempty M›
  obtain ⟨W, hWo, ⟨y, hy⟩, hWt, hW⟩ := I.exists_isOpen_symm_mem_interior p
    (Filter.univ_mem : (univ : Set M) ∈ 𝓝 p)
  have : (𝓝[≠] y).NeBot := Module.punctured_nhds_neBot ℝ E y
  have hWinf : W.Infinite := infinite_of_mem_nhds y (hWo.mem_nhds hy)
  refine (hWinf.image ((extChartAt I p).symm.injOn.mono hWt)).mono ?_
  rintro _ ⟨z, hz, rfl⟩
  exact (hW z hz).2

/-- A nonempty manifold with corners of positive dimension has, for every `n`, `n` distinct
points in its interior. -/
theorem exists_injective_mem_interior [Nonempty M] [Nontrivial E] (n : ℕ) :
    ∃ x : Fin n → M, Function.Injective x ∧ ∀ i, x i ∈ I.interior M := by
  obtain ⟨f⟩ : Nonempty (ℕ ↪ I.interior M) := ⟨(I.infinite_interior (M := M)).natEmbedding _⟩
  exact ⟨fun i => (f i).1, fun i j h => Fin.val_injective (f.injective (Subtype.ext h)),
    fun i => (f i).2⟩

end ModelWithCorners

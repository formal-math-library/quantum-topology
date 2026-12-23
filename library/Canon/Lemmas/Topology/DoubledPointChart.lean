/-
The two charts of a space with one point doubled.
-/
import Canon.Lemmas.Topology.DoubledPoint

/-!
# The charts of a space with a doubled point

The space `DoubledPoint T N` is covered by two open copies of `T`. The inverses of the two copies
are charts with values in `T`, and on the overlap of their domains the two charts are equal: the
change of charts is the identity. So a space with a doubled point carries every local structure
of `T` that is given by an atlas, although it is not Hausdorff when `N` is not isolated
(`DoubledPoint.not_t2Space`).

* `DoubledPoint.chart N k`: the chart on the copy `k` of `T`.
* `DoubledPoint.exists_mem_chart_source`: the two charts cover the space.
* `DoubledPoint.eventually_chart_eq`: near a point of the overlap the two charts are equal.
-/

open Set Topology

noncomputable section

namespace DoubledPoint

variable {T : Type*} [TopologicalSpace T] [T1Space T] {N : T}

/-- The chart of the space with a doubled point on its copy `k` of `T`: the inverse of the
inclusion of that copy, with values in `T`. -/
def chart (N : T) (k : Bool) : OpenPartialHomeomorph (DoubledPoint T N) T :=
  haveI : Nonempty T := ⟨N⟩
  ((isOpenEmbedding_copy k).toOpenPartialHomeomorph (copy N k)).symm

/-- The domain of the chart `k` is the copy `k` of `T`. -/
theorem chart_source (k : Bool) : (chart N k).source = range (copy N k) :=
  haveI : Nonempty T := ⟨N⟩
  (isOpenEmbedding_copy k).toOpenPartialHomeomorph_target

/-- The chart `k` sends the point `x` of the copy `k` to `x`. -/
theorem chart_copy (k : Bool) (x : T) : chart N k (copy N k x) = x :=
  haveI : Nonempty T := ⟨N⟩
  (isOpenEmbedding_copy k).toOpenPartialHomeomorph_left_inv

/-- Every point lies in the domain of one of the two charts. -/
theorem exists_mem_chart_source (p : DoubledPoint T N) : ∃ k, p ∈ (chart N k).source := by
  obtain ⟨k, x, rfl⟩ := exists_copy_eq p
  exact ⟨k, by rw [chart_source]; exact mem_range_self x⟩

/-- On the overlap of their domains the two charts are equal. -/
theorem chart_eq_of_mem_source {k l : Bool} {p : DoubledPoint T N} (hk : p ∈ (chart N k).source)
    (hl : p ∈ (chart N l).source) : chart N k p = chart N l p := by
  rw [chart_source] at hk hl
  obtain ⟨x, rfl⟩ := hk
  obtain ⟨y, hy⟩ := hl
  rw [chart_copy, ← hy, chart_copy]
  exact ((copy_eq_copy_iff.mp hy).1).symm

/-- Near a point of the overlap of their domains the two charts are equal, so the change of
charts is the identity. -/
theorem eventually_chart_eq {k l : Bool} {p : DoubledPoint T N} (hk : p ∈ (chart N k).source)
    (hl : p ∈ (chart N l).source) : ∀ᶠ q in 𝓝 p, chart N l q = chart N k q :=
  Filter.mem_of_superset
    (((chart N k).open_source.inter (chart N l).open_source).mem_nhds ⟨hk, hl⟩)
    fun _ hq => chart_eq_of_mem_source hq.2 hq.1

end DoubledPoint

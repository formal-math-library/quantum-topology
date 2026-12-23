/-
Products with the rational numbers contain no submanifolds.
-/
import Canon.TopManifold.Submanifold
import Mathlib.Topology.Instances.RatLemmas

/-!
# Products with the rational numbers contain no submanifolds

A point in the domain of a chart with values in Euclidean space, or in a Euclidean half-space,
has a compact neighbourhood.  No point of a product `X × ℚ` has one, since its projection would
be a compact set of rational numbers with non-empty interior.  So a product `X × ℚ` has no
charts at all, and its only submanifold is the empty set.  This gives spaces in which notions
built on embedded surfaces take their default values.

## Main results

* `TopManifold.exists_isCompact_mem_nhds_of_chart`: a compact neighbourhood from a chart.
* `TopManifold.not_isCompact_of_mem_nhds_prod_rat`: no compact neighbourhoods in `X × ℚ`.
* `TopManifold.IsProperSubmanifold.eq_empty_of_prod_rat`: a proper submanifold of `X × ℚ` is
  empty.
-/

open Set Topology

namespace TopManifold

/-- A point in the source of a chart with values in a locally compact space has a compact
neighbourhood. -/
theorem exists_isCompact_mem_nhds_of_chart {M H : Type*} [TopologicalSpace M]
    [TopologicalSpace H] [LocallyCompactSpace H] (Φ : OpenPartialHomeomorph M H) {x : M}
    (hx : x ∈ Φ.source) : ∃ K ∈ 𝓝 x, IsCompact K := by
  obtain ⟨K', hK', hsub, hcomp⟩ := local_compact_nhds (Φ.open_target.mem_nhds (Φ.map_source hx))
  refine ⟨Φ.symm '' K', ?_, hcomp.image_of_continuousOn (Φ.continuousOn_symm.mono hsub)⟩
  have h1 : Φ.source ∩ Φ ⁻¹' K' ⊆ Φ.symm '' K' := by
    rintro y ⟨hy, hyK⟩
    exact ⟨Φ y, hyK, Φ.left_inv hy⟩
  exact Filter.mem_of_superset
    (Filter.inter_mem (Φ.open_source.mem_nhds hx) ((Φ.continuousAt hx).preimage_mem_nhds hK')) h1

/-- No point of a product with the rational numbers has a compact neighbourhood. -/
theorem not_isCompact_of_mem_nhds_prod_rat {X : Type*} [TopologicalSpace X] {K : Set (X × ℚ)}
    {x : X × ℚ} (hK : K ∈ 𝓝 x) : ¬ IsCompact K := by
  intro hc
  have h1 : IsCompact (Prod.snd '' K) := hc.image continuous_snd
  have h2 : Prod.snd '' K ∈ 𝓝 x.2 := isOpenMap_snd.image_mem_nhds hK
  have h3 := Rat.interior_compact_eq_empty h1
  have h4 : x.2 ∈ interior (Prod.snd '' K) := mem_interior_iff_mem_nhds.2 h2
  rw [h3] at h4
  exact h4

/-- A product with the rational numbers has no chart of type (α) at any point. -/
theorem not_hasFlatChartAt_prod_rat {X : Type*} [TopologicalSpace X] (n k : ℕ) (S : Set (X × ℚ))
    (x : X × ℚ) : ¬ HasFlatChartAt n k S x := by
  rintro ⟨Φ, hx, -⟩
  obtain ⟨K, hK, hc⟩ := exists_isCompact_mem_nhds_of_chart Φ hx
  exact not_isCompact_of_mem_nhds_prod_rat hK hc

/-- A product with the rational numbers has no chart of type (β) at any point. -/
theorem not_hasBoundaryChartAt_prod_rat {X : Type*} [TopologicalSpace X] (n k : ℕ) [NeZero n]
    (S : Set (X × ℚ)) (x : X × ℚ) : ¬ HasBoundaryChartAt n k S x := by
  rintro ⟨-, Φ, hx, -⟩
  have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y 0} :=
    isClosed_le continuous_const (by fun_prop)
  have : LocallyCompactSpace (EuclideanHalfSpace n) := hclosed.locallyCompactSpace
  obtain ⟨K, hK, hc⟩ := exists_isCompact_mem_nhds_of_chart Φ hx
  exact not_isCompact_of_mem_nhds_prod_rat hK hc

/-- The only proper submanifold of a product with the rational numbers is the empty set. -/
theorem IsProperSubmanifold.eq_empty_of_prod_rat {X : Type*} [TopologicalSpace X] {n k : ℕ}
    [NeZero n] {S : Set (X × ℚ)} (h : IsProperSubmanifold n k S) : S = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  rcases h.2.2 x hx with h1 | h1
  · exact not_hasFlatChartAt_prod_rat n k S x h1
  · exact not_hasBoundaryChartAt_prod_rat n k S x h1

end TopManifold

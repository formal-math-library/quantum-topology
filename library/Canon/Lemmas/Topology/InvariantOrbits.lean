/-
Invariant compact sets that are locally orbit pieces of a flow.
-/
import Canon.Lemmas.Topology.OrbitPieces

/-!
# Invariant compact sets that are locally orbit pieces

A compact set that is invariant under a flow and lies near each of its points in a short piece of
the orbit is a finite union of periodic orbits.

## Main results

* `Flow.isLocallyOrbit_of_isInvariant`: such a set is locally an orbit piece without end points.
* `Flow.IsLocallyOrbit.finite_orbits`: it meets only finitely many orbits.
-/

open scoped Topology
open Set Filter Metric

namespace Flow

variable {X : Type*} [TopologicalSpace X] {ϕ : Flow ℝ X} {K : Set X}

/-- **An invariant compact set** is locally an orbit piece if near each of its points it lies in a
short piece of the orbit. -/
theorem isLocallyOrbit_of_isInvariant [T2Space X] (hK : IsCompact K) (hi : IsInvariant ϕ K)
    (h : ∀ x ∈ K, ∃ δ > 0, InjOn (fun t => ϕ t x) (Icc (-δ) δ) ∧
      ∀ᶠ y in 𝓝 x, y ∈ K → ∃ t ∈ Icc (-δ) δ, ϕ t x = y) : ϕ.IsLocallyOrbit K ∅ := by
  refine ⟨hK, fun x hx => ?_, fun x hx => hx.elim⟩
  obtain ⟨δ, hδ, hi', h1⟩ := h x hx.1
  obtain ⟨N, hN, hNo, hxN⟩ := mem_nhds_iff.1 h1
  have hcont : Continuous fun t : ℝ => ϕ t x := ϕ.continuous continuous_id continuous_const
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 ((hcont.tendsto 0).eventually
    (hNo.mem_nhds ((ϕ.map_zero_apply x).symm ▸ hxN)))
  have h0 {t : ℝ} (ht : t ∈ Ioo (-(min ε δ)) (min ε δ)) : t ∈ Icc (-δ) δ ∧ ϕ t x ∈ N := by
    have h2 := abs_lt.2 ht
    refine ⟨abs_le.1 (h2.le.trans (min_le_right _ _)), hεN (mem_ball.2 ?_)⟩
    rw [Real.dist_0_eq_abs]
    exact h2.trans_le (min_le_left _ _)
  refine ⟨min ε δ, lt_min hε hδ, N \ (fun t => ϕ t x) '' (Icc (-δ) δ \ Ioo (-(min ε δ)) (min ε δ)),
    hNo.sdiff ((isCompact_Icc.diff isOpen_Ioo).image hcont).isClosed, ⟨hxN, ?_⟩,
    Subset.antisymm ?_ ?_, hi'.mono fun t ht => (h0 ht).1⟩
  · rintro ⟨t, ht, h2⟩
    have h3 := hi' ht.1 ⟨neg_nonpos.2 hδ.le, hδ.le⟩ (h2.trans (ϕ.map_zero_apply x).symm)
    exact ht.2 (h3 ▸ ⟨neg_lt_zero.2 (lt_min hε hδ), lt_min hε hδ⟩)
  · rintro y ⟨hy, hyN, hy'⟩
    obtain ⟨t, ht, rfl⟩ := hN hyN hy
    by_contra h2
    exact hy' ⟨t, ⟨ht, fun h3 => h2 ⟨t, h3, rfl⟩⟩, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨hi t hx.1, (h0 ht).2, ?_⟩
    rintro ⟨t', ht', h2⟩
    exact ht'.2 (hi' ht'.1 (h0 ht).1 h2 ▸ ht)

/-- The orbits of the points of an orbit are equal. -/
theorem orbit_eq_of_mem {x y : X} (h : y ∈ ϕ.orbit x) : ϕ.orbit y = ϕ.orbit x :=
  (@AddAction.orbit_eq_iff ℝ X _ ϕ.toAddAction _ _).2 h

/-- A set that is locally an orbit piece meets **finitely many orbits**. -/
theorem IsLocallyOrbit.finite_orbits {B : Set X} (h : ϕ.IsLocallyOrbit K B) :
    (ϕ.orbit '' K).Finite := by
  choose! U hU hxU hUK using fun x (hx : x ∈ K) => h.exists_isOpen_inter_subset_orbitPiece hx
  obtain ⟨t, ht, hKt⟩ := h.isCompact.elim_nhds_subcover U fun x hx => (hU x hx).mem_nhds (hxU x hx)
  refine (t.finite_toSet.image ϕ.orbit).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hKt hy)
  obtain ⟨s, -, hs⟩ := hUK x (ht x hx) ⟨hy, hyx⟩
  exact ⟨x, hx, (orbit_eq_of_mem ⟨s, hs⟩).symm⟩

end Flow

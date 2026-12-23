import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.ReversedRegluing

/-!
# The two sides of a middle surface

A middle surface cuts the manifold into the part below it, the lower graph with the negative times
of the collar, and the part above.

## Main definitions

* `HeegaardFlow.MiddleSurface.lowSide`, `highSide`: the two sides.

## Main results

* `HeegaardFlow.MiddleSurface.closure_lowSide`: the frontier and the closure of the lower side.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.HeegaardFlow.MiddleSurface

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)

/-- The side below the middle surface: the lower graph and the negative times. -/
def lowSide : Set M.carrier := H.lowGraph ∪ m.collar '' (univ ×ˢ Iio 0)

/-- The side above the middle surface: the upper graph and the positive times. -/
def highSide : Set M.carrier := H.highGraph ∪ m.collar '' (univ ×ˢ Ioi 0)

/-- The side below is open. -/
theorem isOpen_lowSide : IsOpen m.lowSide := by
  have h := m.reverse.isTame.isOpen_upperHalf
  have e : m.reverse.upperHalf = m.lowSide := by
    rw [upperHalf, lowSide, show H.reverse.highGraph = H.lowGraph from
      H.toLinearZeroFlow.highGraph_reverse]
    congr 1
    ext x
    constructor
    · rintro ⟨⟨p, t⟩, ⟨-, ht : 0 < t⟩, rfl⟩
      exact ⟨(p, -t), ⟨mem_univ _, neg_lt_zero.2 ht⟩, rfl⟩
    · rintro ⟨⟨p, t⟩, ⟨-, ht : t < 0⟩, rfl⟩
      exact ⟨(p, -t), ⟨mem_univ _, neg_pos.2 ht⟩, (m.reverse_collar p _).trans (by rw [neg_neg])⟩
  exact e ▸ h

/-- The level zero and the side above make up the complement of the side below. -/
theorem compl_lowSide : m.lowSideᶜ = m.collar '' (univ ×ˢ {0}) ∪ m.highSide := by
  ext x
  have hd := m.isTame.disjoint
  by_cases hx : x ∈ range m.collar
  · obtain ⟨⟨p, t⟩, rfl⟩ := hx
    have hn : m.collar (p, t) ∈ (H.lowGraph ∪ H.highGraph)ᶜ := m.range_eq ▸ mem_range_self _
    simp only [mem_compl_iff, mem_union, not_or] at hn
    simp [lowSide, highSide, hn.1, hn.2, m.injective.eq_iff, le_iff_eq_or_lt, eq_comm]
  · have hg : x ∈ H.lowGraph ∪ H.highGraph := not_not.1 (m.range_eq ▸ hx :
      x ∉ (H.lowGraph ∪ H.highGraph)ᶜ)
    have hi : ∀ S, x ∉ m.collar '' S := fun S h => hx (image_subset_range _ _ h)
    simp only [lowSide, highSide, mem_compl_iff, mem_union, hi, or_false, false_or]
    exact ⟨hg.resolve_left, fun h h' => disjoint_left.1 hd h' h⟩

/-- The frontier of the side below is the level zero, and its closure misses just the side
above. -/
theorem closure_lowSide : frontier m.lowSide = m.collar '' (univ ×ˢ {0}) ∧
    (closure m.lowSide)ᶜ = m.highSide := by
  have hzero : m.collar '' (univ ×ˢ {0}) ⊆ closure m.lowSide := by
    rintro _ ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩
    have h : Tendsto (fun s => m.collar (p, s)) (𝓝[<] (0 : ℝ)) (𝓝 (m.collar (p, 0))) :=
      ((m.isLocalDiffeomorph.contMDiff.continuous.comp
        (continuous_const.prodMk continuous_id)).tendsto 0).mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto h (eventually_nhdsWithin_of_forall fun s hs =>
      .inr ⟨(p, s), ⟨mem_univ _, hs⟩, rfl⟩)
  have hzero' : Disjoint (m.collar '' (univ ×ˢ {0})) m.lowSide :=
    disjoint_left.2 fun x hx => (m.compl_lowSide ▸ Or.inl hx : x ∈ m.lowSideᶜ)
  have hhigh : Disjoint (closure m.lowSide) m.highSide := by
    refine Disjoint.closure_left (disjoint_right.2 fun x hx => ?_) m.isTame.isOpen_upperHalf
    exact (m.compl_lowSide ▸ Or.inr hx : x ∈ m.lowSideᶜ)
  have hcl : closure m.lowSide = m.lowSide ∪ m.collar '' (univ ×ˢ {0}) := by
    refine subset_antisymm (fun x hx => ?_) (union_subset subset_closure hzero)
    by_cases h : x ∈ m.lowSide
    · exact .inl h
    · have h' : x ∈ m.collar '' (univ ×ˢ {0}) ∪ m.highSide := m.compl_lowSide ▸ h
      exact .inr (h'.resolve_right fun hh => disjoint_left.1 hhigh hx hh)
  refine ⟨?_, ?_⟩
  · rw [m.isOpen_lowSide.frontier_eq, hcl, union_sdiff_left, hzero'.sdiff_eq_left]
  · refine Subset.antisymm (fun x hx => ?_) fun x hx h => disjoint_left.1 hhigh h hx
    have h1 : x ∈ m.lowSideᶜ := fun h => hx (subset_closure h)
    rw [m.compl_lowSide] at h1
    exact h1.resolve_left fun h => hx (hzero h)

end Canon.HeegaardFlow.MiddleSurface

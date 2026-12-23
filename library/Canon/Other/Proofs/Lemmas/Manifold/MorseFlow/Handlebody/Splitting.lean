import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.MiddleSurface
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Handlebody.Genus
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Handlebody.Standard
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.ReversedRegluing

/-!
# A middle surface splits the manifold into two handlebodies

The side below every time is carried by the flow to the side below a time above all tubes, which
is the standard handlebody. The side above is the side below of the reversed flow, so every level
of the collar is a Heegaard surface, of genus the number of saddles of index one.

## Main results

* `HeegaardFlow.MiddleSurface.isHandlebody_sideBelow`;
* `HeegaardFlow.MiddleSurface.isHeegaardSplitting`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.HeegaardFlow.MiddleSurface

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)

/-- The flow carries the sides below times to one another. -/
theorem preimage_flow_sideBelow (c c' : ℝ) :
    H.flow (c' - c) ⁻¹' m.sideBelow c' = m.sideBelow c := by
  ext x
  rw [m.sideBelow_eq, m.sideBelow_eq, mem_preimage, mem_preimage, mem_preimage,
    ← H.isFlow.map_add, show -c' + (c' - c) = -c by ring]

/-- The bands can be chosen in charts which agree with the orientation. -/
theorem exists_saddleBands_positive :
    ∃ B : m.SaddleBands, ∀ q,
      PreservesOrientationAt (standardOrientation 3) M.orientation (B.chart q).symm 0 := by
  choose φ hφ hpos r hr hsub using fun q : H.zeros 1 =>
    GraphSplitting.exists_positive_chart H.toLinearZeroFlow M.orientation q.2
  obtain ⟨B, hB⟩ := m.exists_saddleBands_chart_eq φ hφ r hr hsub
  exact ⟨B, fun q => hB ▸ hpos q⟩

/-- The side below every time is a handlebody, its genus the number of saddles of index one. -/
theorem isHandlebody_sideBelow (c : ℝ) :
    IsHandlebody (H.zeros 1).card (m.sideBelow c) := by
  obtain ⟨B, hB⟩ := m.exists_saddleBands_positive
  obtain ⟨c', hc'⟩ := B.exists_isAboveTubes
  obtain ⟨h⟩ := B.nonempty_homeomorph_standardHandlebody hB hc'
    (Fintype.equivFinOfCardEq (Fintype.card_coe (H.zeros 1))).symm
  exact ⟨((H.isFlow.timeDiffeo (c' - c)).toHomeomorph.sets
    (m.preimage_flow_sideBelow c c').symm).trans h.symm⟩

/-- The side below of the reversed flow is the side above. -/
theorem reverse_sideBelow (c : ℝ) :
    m.reverse.sideBelow (-c) = H.highGraph ∪ m.collar '' (univ ×ˢ Ici c) := by
  refine congrArg₂ (· ∪ ·) H.toLinearZeroFlow.lowGraph_reverse ?_
  ext x
  constructor
  · rintro ⟨⟨p, t⟩, ⟨-, ht : t ≤ -c⟩, rfl⟩
    exact ⟨(p, -t), ⟨trivial, le_neg.1 ht⟩, (m.reverse_collar p t).symm⟩
  · rintro ⟨⟨p, t⟩, ⟨-, ht : c ≤ t⟩, rfl⟩
    exact ⟨(p, -t), ⟨trivial, neg_le_neg ht⟩, (m.reverse_collar p (-t)).trans (by rw [neg_neg])⟩

/-- The two sides of a level cover the manifold. -/
theorem sideBelow_union_reverse (c : ℝ) : m.sideBelow c ∪ m.reverse.sideBelow (-c) = univ := by
  refine eq_univ_of_forall fun x => ?_
  rw [reverse_sideBelow]
  by_cases hx : x ∈ range m.collar
  · obtain ⟨⟨p, t⟩, rfl⟩ := hx
    rcases le_total t c with h | h
    · exact .inl (.inr ⟨(p, t), ⟨trivial, h⟩, rfl⟩)
    · exact .inr (.inr ⟨(p, t), ⟨trivial, h⟩, rfl⟩)
  · rcases not_not.1 (m.range_eq ▸ hx : x ∉ (H.lowGraph ∪ H.highGraph)ᶜ) with h | h
    exacts [.inl (.inl h), .inr (.inl h)]

/-- The two sides of a level meet in it. -/
theorem sideBelow_inter_reverse (c : ℝ) :
    m.sideBelow c ∩ m.reverse.sideBelow (-c) = m.collar '' (univ ×ˢ {c}) := by
  have := m.connectedSpace
  rw [reverse_sideBelow]
  refine subset_antisymm ?_ ?_
  · rintro x ⟨hx, hx' | ⟨⟨p, t⟩, ⟨-, ht : c ≤ t⟩, rfl⟩⟩
    · exact absurd hx' (m.notMem_highGraph_of_mem_sideBelow hx)
    · exact ⟨(p, t), ⟨trivial, le_antisymm (m.collar_mem_sideBelow_iff.1 hx) ht⟩, rfl⟩
  · rintro _ ⟨⟨p, t⟩, ⟨-, rfl : t = c⟩, rfl⟩
    exact ⟨m.collar_mem_sideBelow_iff.2 le_rfl, .inr ⟨(p, t), ⟨trivial, le_refl t⟩, rfl⟩⟩

/-- Every level of the collar is a Heegaard surface. -/
theorem isHeegaardSplitting (c : ℝ) :
    IsHeegaardSplitting (H.zeros 1).card (m.sideBelow c) (m.reverse.sideBelow (-c)) where
  isClosed_left := (m.isCompact_sideBelow c).isClosed
  isClosed_right := (m.reverse.isCompact_sideBelow (-c)).isClosed
  union_eq_univ := m.sideBelow_union_reverse c
  isHandlebody_left := m.isHandlebody_sideBelow c
  isHandlebody_right := by
    have h := m.reverse.isHandlebody_sideBelow (-c)
    rwa [show (H.reverse.zeros 1).card = (H.zeros 1).card from
      (congrArg Finset.card (H.toLinearZeroFlow.reverse_zeros (show 1 ≤ 3 by omega))).trans
        m.card_zeros_two] at h
  inter_eq_boundary_left := by
    rw [(m.isTopologicalManifoldWithBoundary_sideBelow c).2, m.sideBelow_inter_reverse]
  inter_eq_boundary_right := by
    rw [(m.reverse.isTopologicalManifoldWithBoundary_sideBelow (-c)).2, m.sideBelow_inter_reverse]
    ext x
    constructor
    · rintro ⟨⟨p, t⟩, ⟨-, rfl : t = -c⟩, rfl⟩
      exact ⟨(p, c), ⟨trivial, rfl⟩, congrArg m.collar (Prod.ext rfl (neg_neg c).symm)⟩
    · rintro ⟨⟨p, t⟩, ⟨-, rfl : t = c⟩, rfl⟩
      exact ⟨(p, -t), ⟨trivial, rfl⟩, congrArg m.collar (Prod.ext rfl (neg_neg t))⟩

end Canon.HeegaardFlow.MiddleSurface

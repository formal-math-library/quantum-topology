/-
The quotient of a compact space by a free involution.
-/
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Quotients by free involutions

A continuous map of a compact Hausdorff space onto a Hausdorff space whose fibres are the orbits
of an involution without fixed points is a covering map.

## Main result

* `isCoveringMap_of_involution`.
-/

open Set Function Topology

/-- A map of compact Hausdorff spaces whose fibres are the orbits of an involution without fixed
points is a covering map. -/
theorem isCoveringMap_of_involution {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [CompactSpace E] [T2Space E] [T2Space X] {π : E → X} (hπ : Continuous π)
    (hs : Surjective π) {T : E → E} (hT : Continuous T) (hTT : Involutive T)
    (hfree : ∀ a, T a ≠ a) (hker : ∀ a b, π a = π b ↔ b = a ∨ b = T a) : IsCoveringMap π := by
  have hopen : IsOpenMap π := fun U hU => by
    refine (hπ.isClosedMap.isQuotientMap hπ hs).isOpen_preimage.1 ?_
    have h : π ⁻¹' (π '' U) = U ∪ T ⁻¹' U := by
      ext b
      constructor
      · rintro ⟨a, ha, he⟩
        rcases (hker a b).1 he with rfl | rfl
        · exact Or.inl ha
        · exact Or.inr (by rwa [mem_preimage, hTT a])
      · rintro (hb | hb)
        · exact ⟨b, hb, rfl⟩
        · exact ⟨T b, hb, ((hker _ _).2 (Or.inr (hTT b).symm))⟩
    rw [h]
    exact hU.union (hU.preimage hT)
  have hloc : IsLocalHomeomorph π := by
    rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
    intro a
    obtain ⟨U, V, hU, hV, haU, haV, hUV⟩ := t2_separation (hfree a).symm
    refine ⟨U ∩ T ⁻¹' V, (hU.inter (hV.preimage hT)).mem_nhds ⟨haU, haV⟩,
      .of_continuous_injective_isOpenMap (hπ.comp continuous_subtype_val) ?_
        (hopen.comp (hU.inter (hV.preimage hT)).isOpenMap_subtype_val)⟩
    rintro ⟨b, hb⟩ ⟨c, hc⟩ he
    rcases (hker b c).1 he with h | h
    · exact Subtype.ext h.symm
    · exact (Set.disjoint_left.1 hUV hc.1 (h ▸ hb.2)).elim
  exact fun _ => IsEvenlyCovered.of_openPartialHomeomorph hπ
    fun u _ => (hloc u).imp fun _ h => ⟨h.1, h.2.symm⟩

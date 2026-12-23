/-
The closed curves of a tangle as sets.
-/
import Canon.Lemmas.Tangle.CarrierReparam

/-!
# The closed curves of a tangle

The closed curves of a tangle are determined by its image.

## Main results

* `TangleB.exists_range_circle_eq_iff`: the closed curves are the connected sets inside the box that
  are open and closed in the tangle.
-/

open Set

namespace TangleB

/-- The closed curves of a tangle are the connected sets inside the box that are open and closed in
the tangle. -/
theorem exists_range_circle_eq_iff {a c : ℕ} (T : TangleB a c) {S : Set (ℝ × ℝ × ℝ)} :
    (∃ j, range (T.circle j) = S) ↔ S ⊆ openBox T.width T.height ∧ IsConnected S ∧ IsClosed S ∧
      ∃ U, IsOpen U ∧ T.carrier ∩ U = S := by
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨range_subset_iff.2 (T.circle_mem_openBox j), ⟨range_nonempty _,
      T.isPreconnected_component (Sum.inr j)⟩, T.isClosed_component (Sum.inr j),
      (⋃ m ∈ {m | m ≠ Sum.inr j}, T.component m)ᶜ,
      ((Set.toFinite _).isClosed_biUnion fun m _ => T.isClosed_component m).isOpen_compl, ?_⟩
    rw [T.carrier_eq_iUnion_component]
    refine Subset.antisymm ?_ fun x hx => ⟨mem_iUnion.2 ⟨Sum.inr j, hx⟩, fun h => ?_⟩
    · rintro x ⟨hx, hx'⟩
      obtain ⟨m, hm⟩ := mem_iUnion.1 hx
      obtain rfl : m = Sum.inr j := by_contra fun h => hx' (mem_iUnion₂.2 ⟨m, h, hm⟩)
      exact hm
    · obtain ⟨m, hm, hxm⟩ := mem_iUnion₂.1 h
      exact hm (T.eq_of_component_inter_nonempty ⟨x, hxm, hx⟩)
  · rintro ⟨hb, ⟨⟨x, hx⟩, hS⟩, hc, U, hU, e⟩
    have hST : S ⊆ ⋃ m, T.component m := by
      rw [← T.carrier_eq_iUnion_component, ← e]
      exact inter_subset_left
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hST hx)
    have hmT : T.component m ⊆ T.carrier := by
      rw [T.carrier_eq_iUnion_component]
      exact subset_iUnion _ m
    have hmS : T.component m = S := by
      refine Subset.antisymm ?_ (subset_of_isPreconnected_of_subset_iUnion T.isClosed_component
        (fun _ _ => T.eq_of_component_inter_nonempty) hS hST ⟨x, hx, hm⟩)
      have h := isPreconnected_iff_subset_of_disjoint.1 (T.isPreconnected_component m) U Sᶜ hU
        hc.isOpen_compl (fun y hy => ?_) ?_
      · exact h.elim (fun h y hy => e.subset ⟨hmT hy, h hy⟩) fun h => absurd hx (h hm)
      · by_cases h : y ∈ S
        · exact Or.inl (e.symm.subset h).2
        · exact Or.inr h
      · exact eq_empty_iff_forall_notMem.2 fun y hy => hy.2.2 (e.subset ⟨hmT hy.1, hy.2.1⟩)
    rcases m with i | j
    · exact absurd (T.arc_zero_mem i) (notMem_endLines_of_mem_openBox
        (hb (hmS.subset ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩)))
    · exact ⟨j, hmS⟩

end TangleB

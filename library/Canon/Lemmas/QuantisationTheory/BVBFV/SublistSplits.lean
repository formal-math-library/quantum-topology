/-
The parts of a division of a list of variables are sublists.
-/
import Canon.FieldTheory.BVBFV.FormalFunctional

/-!
# Parts of divisions

## Main results

* `QuantisationTheory.BVBFV.sublist_of_mem_splits`
-/

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

/-- Each part of a division is a sublist. -/
theorem sublist_of_mem_splits {W : GradedSpace.{0}} {R : Type*} [CommRing R] {l : List W.Point} :
    ∀ {s : List W.Point × List W.Point × R}, s ∈ splits R l →
      s.1.Sublist l ∧ s.2.1.Sublist l := by
  induction l with
  | nil =>
    intro s hs
    obtain rfl := List.mem_singleton.1 hs
    exact ⟨List.Sublist.refl _, List.Sublist.refl _⟩
  | cons x l ih =>
    intro s hs
    obtain ⟨t, ht, hs⟩ := List.mem_flatMap.1 hs
    obtain rfl | rfl := List.mem_pair.1 hs
    · exact ⟨(ih ht).1.cons_cons x, (ih ht).2.cons x⟩
    · exact ⟨(ih ht).1.cons x, (ih ht).2.cons_cons x⟩

end QuantisationTheory.BVBFV

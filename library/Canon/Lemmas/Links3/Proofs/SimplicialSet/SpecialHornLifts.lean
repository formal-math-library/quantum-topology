import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceHorns
import Canon.Published3.SimplicialSet.SpecialHornLifts

/-!
# Lifts of special outer horns, with inverse edges

An edge of a simplicial set can be called an equivalence if some edge is inverse to it up to
2-simplices. In a quasicategory these are the edges whose class is an isomorphism of the homotopy
category; in general there are fewer of them. The proofs use the lifting condition for the left
horns of dimension at least two.

## Main results

* `Published3.Links.hasEquivalenceHornLifts_iff`: for maps out of a quasicategory the condition of
  the proofs is the one on left horns.
* `Published3.Links.hasEquivalenceHornLifts_of_special`: a map that lifts special outer horns has
  the condition of the proofs.
-/

universe u

open CategoryTheory Simplicial

namespace Published3.Links

variable {X Y : SSet.{u}} {p : X ⟶ Y}

/-- A map that lifts special outer horns lifts the left horns whose first edge has an inverse
edge. -/
theorem hasEquivalenceHornLifts_of_special (h : HasEquivalenceHornLifts p) :
    SSet.HasEquivalenceHornLifts p := fun _ σ v hv ⟨I⟩ =>
  h.left _ σ v hv (SSet.isIso_homMk_of_invStruct I)

/-- **Special horns.** For a map out of a quasicategory the condition of the proofs is the one on
the special left horns of dimension at least two. -/
theorem hasEquivalenceHornLifts_iff [SSet.Quasicategory X] :
    SSet.HasEquivalenceHornLifts p ↔ ∀ n, LiftsHornsWithEquivalence p n 0 0 1 (Fin.zero_le _) (by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
      exact Finset.card_le_two.trans (Nat.le_add_left 2 n)) :=
  ⟨fun h _ f b hb he => h f b hb (SSet.nonempty_invStruct_of_isIso_homMk _ he),
    fun h _ σ v hv ⟨I⟩ => h _ σ v hv (SSet.isIso_homMk_of_invStruct I)⟩

end Published3.Links

/-
A virtual link diagram of genus zero has no arrow numbers.
-/
import Canon.Virtual.SupportingGenus
import Canon.Lemmas.Virtual.Arrow.CarrierGenus
import Canon.Lemmas.Virtual.Arrow.SmoothSplice

/-!
# States of a diagram of genus zero

If the surface of an oriented virtual link diagram is a union of spheres, every loop of every
state has cusp sum zero.

* `Virtual.Arrow.loopSums_smooth_eq_zero_of_genus_eq_zero`: the loop sums vanish.
-/

open Diagram CombinatorialMapB Finset

namespace Virtual.Arrow

variable (X : Virtual.LinkDiagram)

/-- The pieces counted by reaching are at least the orbits of turn and arcs. -/
theorem numOrbits_le_numPieces :
    numOrbits ({X.turn, X.code.edgePerm} : Set (Equiv.Perm X.code.Dart)) ≤ X.numPieces := by
  have hsucc : ∀ d k, X.reach d (k + 1) =
      X.reach d k ∪ (X.reach d k).image X.code.edgePerm ∪ (X.reach d k).image X.turn := by
    intro d k
    ext y
    simp only [LinkDiagram.reach, mem_biUnion, mem_union, mem_image, mem_insert, mem_singleton]
    constructor
    · rintro ⟨x, hx, rfl | rfl | rfl⟩
      exacts [Or.inl (Or.inl hx), Or.inl (Or.inr ⟨x, hx, rfl⟩), Or.inr ⟨x, hx, rfl⟩]
    · rintro ((hy | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
      exacts [⟨y, hy, Or.inl rfl⟩, ⟨x, hx, Or.inr (Or.inl rfl)⟩, ⟨x, hx, Or.inr (Or.inr rfl)⟩]
  refine numOrbits_le_card_image _ (fun d => X.reach d (4 * X.code.numCrossings))
    (fun d => ?_) (fun d => mem_orbit_of_growing X.turn X.code.edgePerm (X.reach d) d rfl
      (hsucc d) _)
  generalize 4 * X.code.numCrossings = k
  induction k with
  | zero => exact mem_singleton_self d
  | succ k ih =>
    rw [hsucc]
    exact mem_union_left _ (mem_union_left _ ih)

/-- **No arrow number at genus zero.**  The loop sums of every state of an oriented diagram whose
surface has genus zero are zero. -/
theorem loopSums_smooth_eq_zero_of_genus_eq_zero (o : X.code.Orientation) (h : X.genus = 0)
    (s : X.State) {n : ℕ}
    (hn : n ∈ loopSums X.code.edgePerm (X.smoothPerm s)
      (smoothWeight X.code o (X.smoothPerm s))) : n = 0 := by
  have euler := euler_turn_of_genus_le_zero X X.numPieces (numOrbits_le_numPieces X) h
  have hsplice : StateSplice o (univ.filter fun c => X.isVirtual c = true) (X.smoothPerm s)
      (smoothWeight X.code o (X.smoothPerm s)) :=
    stateSplice_smooth o _ (fun c => if hc : X.isVirtual c = false then s ⟨c, hc⟩ else false)
      (X.smoothPerm s) (fun d => X.smooth_involutive s d)
      (fun d hd => dif_neg (by rw [(mem_filter.1 hd).2]; exact Bool.noConfusion))
      (fun d hd => by
        have hc : X.isVirtual d.1 = false := by simpa using hd
        show X.smooth s d = _
        rw [LinkDiagram.smooth, dif_pos hc, PD.smooth, PD.smooth, dif_pos hc])
  exact Multiset.sum_eq_zero_iff.1 (loopSums_sum_eq_zero_of_euler_turn X o euler _ _ hsplice) n hn

end Virtual.Arrow

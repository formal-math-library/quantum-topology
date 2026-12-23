import Canon.Other.Proofs.Lemmas.Knot.Flyping.Realisation.RouteSteps
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Realisation.Cut

/-!
# The routes next to the crossings and the squares to their left

A route runs straight on at the foot of its first step and so at that of its last one. Only there
does it pass next to a crossing, and the squares to the left of its steps lie in one region.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.routeStep_one`: the route is straight at the foot.
* `Canon.UnorientedDiagram.Layout.IsValid.sameRegion_leftSquare`: the squares to the left.
-/

namespace Canon.UnorientedDiagram.Layout

variable {D : UnorientedDiagram} {P : D.Layout}

namespace IsValid

variable (hP : P.IsValid)
include hP

/-- A half route starts with two steps one way. -/
theorem halfDirections_one (x : Fin D.numCrossings × Fin 4) :
    1 < (P.halfDirections x).length ∧
      (P.halfDirections x).getD 1 0 = (P.halfDirections x).getD 0 0 := by
  obtain ⟨c, s⟩ := x
  obtain ⟨o1, o2, o3⟩ := hP.column_order c
  have hb := hP.birth_lt_cap (c, s)
  have run : ∀ (n : ℕ) (d : Fin 4) (l : List (Fin 4)), 2 ≤ n →
      1 < (List.replicate n d ++ l).length ∧
        (List.replicate n d ++ l).getD 1 0 = (List.replicate n d ++ l).getD 0 0 := by
    intro n d l hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm]
    simp [List.replicate_succ, List.length_append]
  rcases P.slot_cases (c, s) with e | e | e | e <;>
    simp only [Prod.mk.injEq, true_and] at e <;> subst e <;>
    simp only [halfDirections, stubRow, left_eq_add, add_right_inj, add_eq_left, Fin.reduceEq,
      ↓reduceIte, sub_self, Int.toNat_zero, List.replicate_zero, List.nil_append, List.append_assoc]
      at hb ⊢
  · exact run _ _ _ (by simp only [crossingPoint, abscissa]; omega)
  · simp only [crossingPoint, sub_self, Int.natAbs_zero, List.replicate_zero, List.nil_append]
    have := run (P.top (c, P.first c + 3) - 4 * (P.birth c : ℤ)).toNat 1 [] (by
      simp only [top] at hb ⊢; omega)
    simpa using this
  · exact run _ _ _ (by simp only [crossingPoint, abscissa]; omega)
  · exact run _ _ _ (by omega)

/-- **A route runs straight on at the foot of its first step.** -/
theorem routeStep_one (x : Fin D.numCrossings × Fin 4) :
    P.routeStep x 1 = P.routeStep x 0 := by
  obtain ⟨h1, h2⟩ := hP.halfDirections_one x
  simp only [routeStep, routeDirections, List.append_assoc]
  simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left h1,
    List.getElem?_append_left (zero_lt_one.trans h1)] using h2

/-- A route runs straight on at the foot of its last step. -/
theorem routeStep_sub_two (x : Fin D.numCrossings × Fin 4) :
    P.routeStep x (P.routeLength x - 2) = P.routeStep x (P.routeLength x - 1) := by
  have h := hP.two_lt_routeLength x
  have e := hP.routeStep_one (D.edge x)
  rw [hP.routeStep_edge x (by omega), hP.routeStep_edge x (by omega)] at e
  simpa [Nat.sub_sub] using e

/-- Drawn sides at an inner point of a route are its two steps. -/
theorem eq_or_eq_of_isSide_route {x : Fin D.numCrossings × Fin 4} {i : ℕ}
    (hi : i + 1 < P.routeLength x) {k : Fin 4} (hk : P.IsSide (P.routePoint x (i + 1)) k) :
    k = P.routeStep x (i + 1) ∨ k = P.routeStep x i + 2 := by
  obtain ⟨hc, hne⟩ := hP.routePoint_ne i.succ_pos hi
  refine hP.eq_or_eq_of_isSide hc hne (hP.isSide_routeStep hi) ?_ hk
  rw [IsValid.routePoint_succ (by omega), isSide_add]
  exact hP.isSide_routeStep (by omega)

/-- **A route passes next to a crossing only at the feet of its end steps**, along those steps. -/
theorem eq_of_add_eq_crossingPoint {x : Fin D.numCrossings × Fin 4} {i : ℕ}
    (hi : i + 1 < P.routeLength x) {k : Fin 4} {c : Fin D.numCrossings}
    (hk : P.routePoint x (i + 1) + axisVector k = P.crossingPoint c) :
    (i = 0 ∧ k = P.routeStep x i + 2) ∨ (i + 2 = P.routeLength x ∧ k = P.routeStep x (i + 1)) := by
  have hs : P.IsSide (P.routePoint x (i + 1)) k := by
    rw [← isSide_add, hk]; exact hP.isSide_crossingPoint c _
  rcases hP.eq_or_eq_of_isSide_route hi hs with rfl | rfl
  · refine .inr ⟨?_, rfl⟩
    by_contra hne
    exact (hP.routePoint_ne (i + 1).succ_pos (show i + 1 + 1 < P.routeLength x by omega)).1 c
      ((IsValid.routePoint_succ hi).trans hk)
  · refine .inl ⟨?_, rfl⟩
    by_contra hne
    refine (hP.routePoint_ne (Nat.pos_of_ne_zero hne) (show i < P.routeLength x by omega)).1 c ?_
    rw [← hk, IsValid.routePoint_succ (by omega), axisVector_add_two, add_neg_cancel_right]

/-- **The squares to the left of the steps of a route are in one region.** -/
theorem sameRegion_leftSquare {x : Fin D.numCrossings × Fin 4} {i : ℕ}
    (hi : i < P.routeLength x) :
    P.SameRegion (squareAt (P.routePoint x i) (P.routeStep x i)) (P.sectorSquare x) := by
  induction i with
  | zero => rw [IsValid.routePoint_zero, hP.routeStep_zero]; exact .refl _
  | succ i ih =>
    refine .trans ?_ (ih (by omega))
    have hne := (hP.routePoint_ne i.succ_pos hi).2
    have h := sameRegion_turn (P := P) (v := P.routePoint x (i + 1))
      (d := P.routeStep x i + 2) (e := P.routeStep x (i + 1)) hne.symm
      fun k hk => (hP.eq_or_eq_of_isSide_route hi hk).symm
    rw [show P.routeStep x i + 2 - 1 = P.routeStep x i + 1 by omega,
      IsValid.routePoint_succ (show i < P.routeLength x by omega), (squareAt_add _ _).1] at h
    rw [IsValid.routePoint_succ (show i < P.routeLength x by omega)]
    exact h.symm

end IsValid

end Canon.UnorientedDiagram.Layout

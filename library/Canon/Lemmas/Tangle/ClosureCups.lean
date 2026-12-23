/-
The closed curves and the bracket of a tangle diagram code closed up by cups.
-/
import Canon.Lemmas.Tangle.ClosureSum

/-!
# The bracket of a diagram code closed up by cups

A tangle diagram code `D` with `2 N` end points on the bottom line and none on the top line is
closed up to the code `D.closeCups` of a link diagram by joining the end points `2 j` and `2 j + 1`.
This file compares the two: the closed curves of a resolution of `D.closeCups` are the closed
components without crossings of `D` together with the closed curves that the resolution of `D` forms
with the pairing `TemperleyLiebB.cupsPerm N` of its end points, so that the bracket of `D.closeCups`
is the state sum `TangleB.RawPD.closedSum D (TemperleyLiebB.cupsPerm N)`, and the numbers of
crossings of the two kinds do not change.

## Main results

* `TangleB.RawPD.numCircles_closeCups`: the closed curves of a resolution of the closed-up code.
* `TangleB.RawPD.bracket_closeCups`: the bracket of the closed-up code is the closed state sum.
* `TangleB.RawPD.xCount_closeCups`, `TangleB.RawPD.yCount_closeCups`: the counts of crossings whose
  `1`-resolution, or `0`-resolution, respects the orientation are those of `D`.
-/

open Equiv LaurentPolynomial

namespace TangleB.RawPD

/-- The end at a crossing to which an end at a crossing is joined after the end points have been
joined in pairs. -/
def cupRunInl {N : ℕ} (D : RawPD (2 * N) 0) (x : D.Crossing × ZMod 4) : D.Crossing × ZMod 4 :=
  Sum.elim id (fun _ => x) ((cupRun D).1 (Sum.inl x))

/-- The arc after the joins that starts at an end at a crossing. -/
theorem cupRun_inl {N : ℕ} (D : RawPD (2 * N) 0) (x : D.Crossing × ZMod 4) :
    (cupRun D).1 (Sum.inl x) = Sum.inl (D.cupRunInl x) := by
  obtain ⟨y, h1, -, -⟩ := exists_cupRun_inl D x
  rw [cupRunInl, h1]
  rfl

/-- After the joins the end points are retired. -/
theorem cupRun_inr {N : ℕ} (D : RawPD (2 * N) 0) (p : Fin (2 * N) ⊕ Fin 0) :
    (cupRun D).1 (Sum.inr p) = Sum.inr p :=
  ((isPairing_cupRun D).2 _).2 ⟨p, rfl⟩

/-- The arcs after the joins pair the ends at the crossings. -/
theorem cupRunInl_cupRunInl {N : ℕ} (D : RawPD (2 * N) 0) (x : D.Crossing × ZMod 4) :
    D.cupRunInl (D.cupRunInl x) = x := by
  have h := (isPairing_cupRun D).1 (Sum.inl x)
  rw [cupRun_inl, cupRun_inl] at h
  exact Sum.inl_injective h

/-- The arcs after the joins, as a permutation of the ends at the crossings. -/
def cupRunInlPerm {N : ℕ} (D : RawPD (2 * N) 0) : Perm (D.Crossing × ZMod 4) :=
  Function.Involutive.toPerm D.cupRunInl D.cupRunInl_cupRunInl

/-- The arcs after the joins, as a permutation of the darts. -/
def cupRunPerm {N : ℕ} (D : RawPD (2 * N) 0) : Perm D.Dart :=
  Function.Involutive.toPerm (cupRun D).1 (isPairing_cupRun D).1

/-- The arcs after the joins act on the ends at the crossings and fix the end points. -/
theorem cupRunPerm_eq {N : ℕ} (D : RawPD (2 * N) 0) :
    D.cupRunPerm = Perm.sumCongr D.cupRunInlPerm 1 := by
  ext w
  rcases w with x | p
  · exact D.cupRun_inl x
  · exact D.cupRun_inr p

/-- An arc of the closed-up code joins an end at a crossing to the end to which it is joined
after the end points have been joined in pairs. -/
theorem closeCups_edge_inl {N : ℕ} (D : RawPD (2 * N) 0) (x : D.Crossing × ZMod 4) :
    (D.closeCups.edge (Sum.inl x) : D.closeCups.Dart) = Sum.inl (D.cupRunInl x) :=
  (inl_closeCups_edge D x).2.trans
    (congrArg (Sum.elim Sum.inl fun _ => Sum.inl x) (D.cupRun_inl x))

/-- A permutation of an empty type has no cycle. -/
theorem numCycles_eq_zero_of_isEmpty {α : Type*} [Fintype α] [DecidableEq α] [IsEmpty α]
    (ρ : Perm α) : Diagram.numCycles ρ = 0 := by
  have h := Diagram.numCycles_le_card ρ
  rwa [Fintype.card_eq_zero, Nat.le_zero] at h

/-- In a code without end points whose arcs are given by a permutation `τ` of the ends at the
crossings, twice the number of closed curves of a resolution is twice the number of closed
components without crossings plus the number of cycles of the permutation that follows an arc
of the code and then the arc of the resolution. -/
theorem two_mul_numCircles_of_edge_inl (D : RawPD 0 0) (s : D.State)
    (τ : Perm (D.Crossing × ZMod 4)) (hτ : ∀ x, D.edge (Sum.inl x) = Sum.inl (τ x)) :
    2 * D.numCircles s = 2 * D.loops + Diagram.numCycles (D.smoothPerm s * τ) := by
  have h1 := D.two_mul_numCircles_add_numCycles s 1
  have e1 : Perm.sumCongr (D.smoothPerm s) (1 : Perm (Fin 0 ⊕ Fin 0)) * D.edgePerm =
      Perm.sumCongr (D.smoothPerm s * τ) 1 := by
    ext w
    rcases w with x | p
    · have hx : D.edgePerm (Sum.inl x) = Sum.inl (τ x) := hτ x
      rw [Perm.mul_apply, hx]
      rfl
    · exact isEmptyElim p
  rw [numCycles_eq_zero_of_isEmpty, e1, Diagram.numCycles_sumCongr,
    numCycles_eq_zero_of_isEmpty (1 : Perm (Fin 0 ⊕ Fin 0))] at h1
  omega

/-- **The closed curves of a resolution of the closed-up code.**  They are the closed components
without crossings of `D` together with the closed curves of the resolution of `D` closed up by
the consecutive pairs of end points: the classes of the darts of `D` under the arcs of `D`, the
arcs of the resolution at the crossings and the pairing of the end points `2 j` and `2 j + 1`. -/
theorem numCircles_closeCups {N : ℕ} (D : RawPD (2 * N) 0) (s : D.State) :
    D.closeCups.numCircles s =
      D.loops +
        StateCircles.numCircles D.edge (Sum.map (D.smooth s) (TemperleyLiebB.cupsPerm N)) := by
  classical
  -- the resolution of the closed-up code, which has no end points
  have h1 : 2 * D.closeCups.numCircles s =
      2 * (cupRun D).2 + Diagram.numCycles (D.smoothPerm s * D.cupRunInlPerm) :=
    two_mul_numCircles_of_edge_inl D.closeCups s D.cupRunInlPerm fun x => closeCups_edge_inl D x
  -- the joins of the end points, followed through the cycle count
  have hpair : TemperleyLiebB.IsPairing (⇑D.edgePerm) (∅ : Set D.Dart) :=
    ⟨D.edge_edge, fun w => ⟨fun h => (D.edge_ne w h).elim, fun h => h.elim⟩⟩
  have key := TemperleyLiebB.card_cycles_foldl_joinStep_of_agree (cupPairs D.numCrossings N)
    D.edgePerm (Perm.sumCongr (D.smoothPerm s) (TemperleyLiebB.cupsPerm N)) D.loops ∅ hpair
    (joinable_map_cupPair D.numCrossings _ (List.nodup_finRange N) ∅ fun _ _ => ⟨id, id⟩)
    (fun y hy => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
      have hj : 2 * (j : ℕ) + 1 < 2 * N := by have := j.isLt; omega
      exact ⟨congrArg Sum.inr (TemperleyLiebB.cupsPerm_even N j hj),
        congrArg Sum.inr (TemperleyLiebB.cupsPerm_odd N j hj)⟩)
    (Perm.sumCongr (D.smoothPerm s) 1)
    (fun w hw => by
      rw [pairPoints_cupPairs] at hw
      obtain ⟨p, rfl⟩ := hw
      rfl)
    (fun w hw => by
      rw [pairPoints_cupPairs] at hw
      rcases w with x | p
      · rfl
      · exact (hw ⟨p, rfl⟩).elim)
    D.cupRunPerm (fun w => rfl)
  have e2 : Perm.sumCongr (D.smoothPerm s) (1 : Perm (Fin (2 * N) ⊕ Fin 0)) * D.cupRunPerm =
      Perm.sumCongr (D.smoothPerm s * D.cupRunInlPerm) 1 := by
    rw [cupRunPerm_eq]
    ext w
    rcases w with x | p <;> rfl
  have hlen : (cupPairs D.numCrossings N).length = N := by simp [cupPairs]
  have hcard : Fintype.card (Fin (2 * N) ⊕ Fin 0) = 2 * N := by simp
  rw [e2, ← Diagram.numCycles_eq_natCard, ← Diagram.numCycles_eq_natCard,
    Diagram.numCycles_sumCongr, Diagram.numCycles_one, hcard, hlen] at key
  have e3 : (cupPairs D.numCrossings N).foldl TemperleyLiebB.joinStep (⇑D.edgePerm, D.loops) =
      cupRun D := rfl
  rw [e3] at key
  -- the closed curves of the resolution of `D` closed up by the pairs
  have h2 := Diagram.numCycles_mul_eq (α := D.edgePerm)
    (τ := Perm.sumCongr (D.smoothPerm s) (TemperleyLiebB.cupsPerm N)) D.edge_edge D.edge_ne
    (fun w => by
      rcases w with x | p
      · exact congrArg Sum.inl (D.smooth_involutive s x)
      · exact congrArg Sum.inr (TemperleyLiebB.cupsPerm_cupsPerm N p))
    (fun w hw => by
      rcases w with x | p
      · exact D.smooth_ne_self s x (Sum.inl_injective hw)
      · exact TemperleyLiebB.cupsPerm_ne N p (Sum.inr_injective hw))
  have e4 : StateCircles.numCircles (⇑D.edgePerm)
      (⇑(Perm.sumCongr (D.smoothPerm s) (TemperleyLiebB.cupsPerm N))) =
        StateCircles.numCircles D.edge (Sum.map (D.smooth s) (⇑(TemperleyLiebB.cupsPerm N))) := rfl
  rw [h2, e4] at key
  omega

/-- A function on the end points of a strip without end points is the pairing of a crossingless
diagram. -/
theorem isDiagram_of_noEnds (f : Fin 0 ⊕ Fin 0 → Fin 0 ⊕ Fin 0) : TemperleyLiebB.IsDiagram f :=
  ⟨fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x⟩

/-- **The bracket of the closed-up code.**  The coefficient of the empty pairing, the only
crossingless pairing of no end points, in the bracket of the closed-up code is the state sum of
`D` closed up by the consecutive pairs of its end points. -/
theorem bracket_closeCups {N : ℕ} (D : RawPD (2 * N) 0) (e : TemperleyLiebB.Diagram 0 0) :
    D.closeCups.bracket e = closedSum D (TemperleyLiebB.cupsPerm N) := by
  have hsub : Subsingleton (TemperleyLiebB.Diagram 0 0) :=
    ⟨fun f g => Subtype.ext (funext fun x => isEmptyElim x)⟩
  unfold bracket closedSum
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dif_pos (isDiagram_of_noEnds _), Finsupp.single_apply, if_pos (Subsingleton.elim _ _)]
  rw [show D.closeCups.numCircles s = D.loops + StateCircles.numCircles D.edge
    (Sum.map (D.smooth s) (TemperleyLiebB.cupsPerm N)) from numCircles_closeCups D s]
  rfl

/-- The crossings whose `1`-resolution respects the orientation are those of `D`. -/
theorem xCount_closeCups {N : ℕ} (D : RawPD (2 * N) 0) (o : D.Orientation)
    (h : ∀ j : Fin N, o.out (cupPair D.numCrossings j).2 = !o.out (cupPair D.numCrossings j).1) :
    D.closeCups.xCount (o.closeCups h) = D.xCount o :=
  rfl

/-- The crossings whose `0`-resolution respects the orientation are those of `D`. -/
theorem yCount_closeCups {N : ℕ} (D : RawPD (2 * N) 0) (o : D.Orientation)
    (h : ∀ j : Fin N, o.out (cupPair D.numCrossings j).2 = !o.out (cupPair D.numCrossings j).1) :
    D.closeCups.yCount (o.closeCups h) = D.yCount o :=
  rfl

end TangleB.RawPD

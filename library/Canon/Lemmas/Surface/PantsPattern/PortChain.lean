/-
The innermost arc round a port of a pants pattern.
-/
import Canon.Lemmas.Surface.PantsPattern.CornerSlide
import Canon.Lemmas.Surface.VertexSlide.TwistStates

/-!
# The innermost arc round a port of a pants pattern

Let `x` be corner numbers on the triangles of a pants pattern.  The five corners of a pair of
pants at a port lie between the two ends of the loop on the curve at this port.  If all five
carry an arc, the five arcs nearest to the vertex (`Surface.isItineraryStep_cornerPerm`) form a
strand which leaves the loop, runs round the port inside the pair of pants and comes back to the
loop without meeting another loop: a curve with these corner numbers crosses the pants curve
twice in a row.

## Main statements

* `Surface.PantsPattern.exists_chain_of_forall_portCorner_pos`: the strand round a port all of
  whose five corners carry an arc.
-/

open Sum

namespace Surface

open IdealRealization

namespace PantsPattern

variable {P Γ : Type*} {Q : PantsPattern P Γ} {p p' : P} {j j' : Fin 3}
  {x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}

/-- **The strand round a port.**  Let the five corners of the pair of pants `p` at its port `j`
all carry an arc.  Then the arc which starts at the first point of the loop on the curve at this
port, at its first corner, is followed by four more arcs round the port, through arcs of the
pair of pants only, and the fifth one ends on the same loop, at the first point of its side in
the other pair of pants on the curve. -/
theorem exists_chain_of_forall_portCorner_pos (hc : Q.colour p' = !Q.colour p)
    (h : Q.curve p' j' = Q.curve p j)
    (hpos : ∀ i : Fin 5, 0 < x (Q.portCorner p j i).1 (Q.portCorner p j i).2) :
    ∃ A : ℕ → (P × (Bool ⊕ Fin 3)) × Fin 3 × ℕ,
      A 0 = ((Q.portCorner p j 0).1, (Q.portCorner p j 0).2, 0) ∧
      (∀ l < 5, IsItineraryStep Q.side (fun g k => x g k + x g (k + 1)) (A l) (A (l + 1))) ∧
      Q.side (A 0).1 (A 0).2.1 = inl (Q.curve p j) ∧
      Q.side (A 5).1 (A 5).2.1 = inl (Q.curve p j) ∧
      ∀ l, 0 < l → l < 5 → ¬ (Q.side (A l).1 (A l).2.1).isLeft := by
  have hstep : ∀ i : Fin 4, IsItineraryStep Q.side (fun g k => x g k + x g (k + 1))
      ((Q.portCorner p j i.castSucc).1, (Q.portCorner p j i.castSucc).2, 0)
      ((Q.portCorner p j i.succ).1, (Q.portCorner p j i.succ).2, 0) := fun i => by
    have h1 := isItineraryStep_cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side
      (Q.portCorner p j i.castSucc) (hpos i.castSucc)
    rwa [Q.cornerPerm_portCorner_castSucc p j i] at h1
  have hlast : IsItineraryStep Q.side (fun g k => x g k + x g (k + 1))
      ((Q.portCorner p j 4).1, (Q.portCorner p j 4).2, 0)
      ((Q.portCorner p' j' 0).1, (Q.portCorner p' j' 0).2, 0) := by
    have h1 := isItineraryStep_cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side
      (Q.portCorner p j 4) (hpos 4)
    rwa [cornerPerm_portCorner_last hc h] at h1
  have harc : ∀ i : Fin 4, ¬ (Q.side (Q.portCorner p j i.succ).1
      (Q.portCorner p j i.succ).2).isLeft := fun i => by
    obtain ⟨l, b, hl, -⟩ := Q.exists_side_portCorner_succ p j i
    rw [hl]
    simp
  refine ⟨fun l => if hl : l < 5 then
      ((Q.portCorner p j ⟨l, hl⟩).1, (Q.portCorner p j ⟨l, hl⟩).2, 0)
    else ((Q.portCorner p' j' 0).1, (Q.portCorner p' j' 0).2, 0), rfl, fun l hl => ?_,
    Q.side_portCorner_zero p j, (Q.side_portCorner_zero p' j').trans (congrArg inl h),
    fun l hl0 hl => ?_⟩
  · interval_cases l
    · exact hstep 0
    · exact hstep 1
    · exact hstep 2
    · exact hstep 3
    · exact hlast
  · interval_cases l
    · exact harc 0
    · exact harc 1
    · exact harc 2
    · exact harc 3

end PantsPattern

end Surface

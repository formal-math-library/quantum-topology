/-
Twists along a loop edge: the numbers after the twist arise by inserting chains.
-/
import Canon.Lemmas.Surface.PantsPattern.TwistRun
import Canon.Lemmas.Surface.VertexSlide.ChainTrack

/-!
# The twist along a loop edge inserts chains

The numbers of points after the twist around the closed curve along a loop edge
(`Canon/Lemmas/Surface/VertexSlide/TwistStates.lean`) arise from the old numbers by inserting
chains of states, in the sense of `Surface.IsChainInsertion`: the chain of a piece is the piece
itself and, when it starts or ends on the loop, one turn around the closed curve
(`Surface.twistChain`).  So the curves of two cut normal curve systems with the old and the new
numbers correspond one to one (`Canon/Lemmas/Surface/VertexSlide/ChainTrack.lean`).

## Main results

* `Surface.IsTwistRun.isChainInsertion`: the twist inserts chains.
* `Surface.PantsPattern.isChainInsertion`: the twist around the push-off of a curve of a pants
  pattern inserts chains.
-/

open Sum

namespace Surface

open IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E} (hs : SideLeTwo side)
  (hb : ∀ f k, ¬ IsBoundarySide side f k) {x : F → Fin 3 → ℕ} {q : F × Fin 3} {m : ℕ} {h : F}
  {a : Fin 3}
  (hx : ∀ f k, x f k + x f (k + 1) = x (partner side f k).1 (partner side f k).2 +
    x (partner side f k).1 ((partner side f k).2 + 1))
  (hrun : IsTwistRun (cornerPerm hs hb) x q m h a)

include hx hrun in
/-- **The twist inserts chains.**  The numbers of points after the twist around the closed
curve along a loop edge arise from the old numbers by inserting, after every piece which starts
or ends on the loop, the pieces of one turn around the closed curve. -/
theorem IsTwistRun.isChainInsertion :
    IsChainInsertion side (fun f k => x f k + x f (k + 1))
      (fun f k => twistNumbers (cornerPerm hs hb) x q m h a f k +
        twistNumbers (cornerPerm hs hb) x q m h a f (k + 1))
      (twistState (cornerPerm hs hb) x q m h a) (twistLength x m h a)
      (twistChain side (cornerPerm hs hb) x q m h a) where
  pos := twistLength_pos
  zero := twistChain_zero
  lt := fun _ hP => hrun.twistState_lt hs hb hP
  rev := fun _ hP => hrun.stateRev_twistState hs hb hP
  step := fun _ _ _ hPP' _ hl => hrun.isItineraryStep_twistChain hs hb hx hPP' hl
  inj := fun _ _ _ _ hP hQ hl hl' heq => hrun.eq_of_twistChain_eq hs hb hx hP hQ hl hl' heq
  cover := fun P' hP' => by
    have h0 := hrun.zero
    rcases hrun.exists_twistState_eq hs hb hx hP' with
      ⟨P, hP, rfl⟩ | ⟨i, hi, r, hr, rfl⟩ | ⟨i, hi, r, hr, rfl⟩
    · exact ⟨P, 0, hP, twistLength_pos P, twistChain_zero P⟩
    · refine ⟨(h, a + 1, r), i + 1, ?_, ?_, twistChain_right_succ r i⟩
      · dsimp only
        omega
      · rw [twistLength_right hr]
        omega
    · refine ⟨(h, a, x h (a + 1) - 1 - r), m - i + 1, ?_, ?_, ?_⟩
      · dsimp only
        omega
      · rw [twistLength_left]
        omega
      · rw [twistChain_left_succ, Nat.sub_sub_self hi,
          show x h (a + 1) - 1 - (x h (a + 1) - 1 - r) = r by omega]

namespace PantsPattern

variable {P Γ : Type*} (Q : PantsPattern P Γ)

/-- **The twist around the push-off inserts chains.**  For corner numbers `x` of a pants
pattern with no arc around the corner of the hole triangle of the port `j` of the pair of pants
`p` at the start of the loop, the numbers of points of `x` plus as many copies of the push-off
of the curve into `p` as there are points on the loop arise from the numbers of points of `x`
by inserting, after every piece which starts or ends on the loop, the four pieces of one turn
around the push-off. -/
theorem isChainInsertion (p : P) (j : Fin 3) {x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}
    (hx : ∀ f k, x f k + x f (k + 1) = x (partner Q.side f k).1 (partner Q.side f k).2 +
      x (partner Q.side f k).1 ((partner Q.side f k).2 + 1))
    (h0 : x (p, inr j) 1 = 0) :
    IsChainInsertion Q.side (fun f k => x f k + x f (k + 1))
      (fun f k => x f k + x (p, inr j) 2 * Q.pushOffCorners p j f k +
        (x f (k + 1) + x (p, inr j) 2 * Q.pushOffCorners p j f (k + 1)))
      (twistState (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side) x
        (Q.portCorner p j 1) 3 (p, inr j) 1)
      (twistLength x 3 (p, inr j) 1)
      (twistChain Q.side (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side) x
        (Q.portCorner p j 1) 3 (p, inr j) 1) := by
  have h1 := (Q.isTwistRun p j h0).isChainInsertion Q.sideLeTwo_side Q.not_isBoundarySide_side hx
  have h2 : (fun f k => twistNumbers (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side) x
      (Q.portCorner p j 1) 3 (p, inr j) 1 f k +
      twistNumbers (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side) x
        (Q.portCorner p j 1) 3 (p, inr j) 1 f (k + 1)) =
      fun f k => x f k + x (p, inr j) 2 * Q.pushOffCorners p j f k +
        (x f (k + 1) + x (p, inr j) 2 * Q.pushOffCorners p j f (k + 1)) := by
    funext f k
    rw [twistNumbers_portCorner, twistNumbers_portCorner]
  rw [h2] at h1
  exact h1

end PantsPattern

end Surface

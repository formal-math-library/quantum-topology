import Canon.Other.Proofs.Lemmas.Knot.Flyping.Pieces
import Canon.Other.Proofs.Lemmas.Knot.Flyping.SystemCode

/-!
# The codes of states

A state of maximal excess has a code. When it has no curve, every crossing is a band and the
code is that of the frame.

## Main results

* `Canon.Flyping.State.exists_isCodeFrame`, `Canon.Flyping.State.isCodeFrame_of_isEmpty`
-/

open Function

namespace Canon.Flyping

variable {C : Type} {F : Frame C} [Fintype C]

namespace ArcSystem

/-- The code of the bands alone is that of the frame. -/
theorem isCodeFrame_self (S : ArcSystem F) (hb : ∀ c, S.band c = true)
    (hn : ∀ e, S.numEnds e = 0) : S.IsCodeFrame F := by
  let q : (C × Bool) × Bool → (C × Bool) × Bool := fun z =>
    if z.2 then (Frame.flip z.1, false) else (z.1, true)
  have hq : ∀ z, q (q z) = (Frame.flip z.1, z.2) := by rintro ⟨k, _ | _⟩ <;> simp [q]
  let e : (C × Bool) × Bool ≃ S.Marked S.systemArc S.band :=
    { toFun := fun z => ⟨⟨.inr (q z), hb _⟩, hb _⟩
      invFun := fun x => match x with
        | ⟨⟨.inl (p, _), _⟩, _⟩ => absurd p.2.isLt (by simp [hn])
        | ⟨⟨.inr z, _⟩, _⟩ => if z.2 then (z.1, false) else (Frame.flip z.1, true)
      left_inv := by rintro ⟨k, _ | _⟩ <;> simp [q]
      right_inv := by
        rintro ⟨⟨⟨p, _⟩ | ⟨k, _ | _⟩, _⟩, _⟩
        · exact absurd p.2.isLt (by simp [hn])
        · simp [q]
        · simp [q] }
  refine ⟨e, fun k b => Subtype.ext (Subtype.ext ?_), fun k b => Subtype.ext (Subtype.ext ?_),
    fun k => Subtype.ext (Subtype.ext ?_)⟩
  · show S.halfAcross (.inr (q (k, b))) = .inr (q (k, !b))
    cases b <;> simp [q, halfAcross]
  · show S.halfTurn (.inr (q (k, b))) = .inr (q (Frame.flip k, b))
    cases b <;> simp [q, halfTurn]
  · have hall : ∀ h : S.Half, S.IsSystemHalf h = true ∧ halfLabel S.systemArc S.band h = true := by
      rintro (⟨p, b⟩ | z)
      · exact absurd p.2.isLt (by simp [hn])
      · exact ⟨hb _, hb _⟩
    have h₁ : S.chain.link (e (k, false)).1 = ⟨S.halfLink (e (k, false)).1.1, (hall _).1⟩ := by
      rw [chain_link]
      exact passLink_eq_of_iterate _ _ _ _ _ _ (n := 1) rfl Nat.one_pos fun j h₁ h₂ => by omega
    have h₂ : (S.chain.restrict _ (isLabel_halfLabel S.isArcLabel_systemArc S.band)).link
        (e (k, false)) = ⟨S.chain.link (e (k, false)).1, (hall _).2⟩ := by
      rw [ArcChain.restrict_link]
      exact passLink_eq_of_iterate _ _ _ _ _ _ (n := 1) rfl Nat.one_pos fun j h₁ h₂ => by omega
    rw [h₂, h₁]
    have hlast : ∀ a, (Fin.last _ : Fin (S.numEnds a + 1)) = 0 := fun a => Fin.ext (hn a)
    simp [e, q, halfLink, dartEquiv, hlast, Frame.whiteNext]

end ArcSystem

namespace State

variable {S : State F}

/-- A state of maximal excess has a code. -/
theorem exists_isCodeFrame (hF : F.IsSpherical) (hFr : F.IsReduced) (hS : S.IsNonCrossing)
    (he : (F.numBlack : ℤ) - 1 ≤ S.excess) :
    ∃ (A : Type) (_ : Fintype A) (G : Frame A), S.toArcSystem.IsCodeFrame G := by
  obtain ⟨P, _, ⟨V⟩⟩ := exists_piecePotential hF hS he
  exact ArcSystem.exists_isCodeFrame hF hFr hS.1 V

/-- A state without curves has the code of the frame. -/
theorem isCodeFrame_of_isEmpty [IsEmpty S.TopPoint] : S.toArcSystem.IsCodeFrame F := by
  have hnot : ∀ (p : S.FaceItem), False := fun p => IsEmpty.false (α := S.TopPoint) (.inl p)
  have hn : ∀ e, S.numEnds e = 0 := fun e => by
    by_contra h
    exact hnot (.inl ⟨e, ⟨0, Nat.pos_of_ne_zero h⟩⟩)
  refine ArcSystem.isCodeFrame_self _ (fun c => ?_) hn
  by_contra h
  exact IsEmpty.false (α := S.TopPoint) (.inr ⟨(c, false), ⟨0, by
    simp [Marks.numLetters, Marks.listLength, h, hn]⟩⟩)

end State

end Canon.Flyping

import Canon.Other.Proofs.Lemmas.Knot.Flyping.Pieces
import Canon.Other.Proofs.Lemmas.Knot.Flyping.PushedState
import Canon.Other.Proofs.Lemmas.Knot.Flyping.PushedUnion
import Canon.Other.Proofs.Lemmas.Knot.Flyping.SystemExchange

/-!
# The flip does not change the code

At maximal excess the state and the pushed state have their rows at the crossings, and side by
side they are one system. So their codes are flype-related.

## Main results

* `Canon.Flyping.Leaf.flypeEquiv_code_pushed`
-/

open Function

namespace Canon.Flyping

namespace Leaf

open scoped Classical

variable {C : Type} [Fintype C] {F : Frame C} {S : State F} {L : Leaf S}

namespace CopySide

variable {keep : S.FaceItem → Bool} (K : L.CopySide keep)
include K

omit [Fintype C] in
theorem endKey_lt_iff (e : C × Bool) (i i' : Fin (L.pushedMarks.numEnds e)) :
    K.endKey e (.inr i) < K.endKey e (.inr i') ↔ i < i' := by
  have hmono : StrictMono fun i => K.endKey e (.inr i) := fun a b hab => by
    have h : (L.place e a : ℕ) < L.place e b := ((L.places e).orderEmbOfFin rfl).strictMono hab
    have := (L.place e b).isLt
    simp only [endKey]
    split_ifs <;> omega
  exact hmono.lt_iff_lt

omit [Fintype C] in
theorem lt_endEquiv_symm_iff (e : C × Bool) (a b : EdgeEnd L keep e) :
    (K.endEquiv e).symm a < (K.endEquiv e).symm b ↔ K.endKey e a < K.endKey e b := by
  refine (key_rankEquiv_lt_iff (K.endKey e) (K.endKey_injective e) _ _).symm.trans ?_
  show K.endKey e (K.endEquiv e ((K.endEquiv e).symm a)) <
    K.endKey e (K.endEquiv e ((K.endEquiv e).symm b)) ↔ _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The kept arcs in the union. -/
noncomputable def keptCopy : S.toArcSystem.MarkedCopy keep K.union where
  toFun p := K.partEquiv.symm (.inl p)
  injective := K.partEquiv.symm.injective.comp Sum.inl_injective
  band c hc := decide_eq_true (.inl hc)
  map_faceMate p h := by
    show _ = K.partEquiv.symm (K.partMate (K.partEquiv (K.partEquiv.symm _)))
    rw [Equiv.apply_symm_apply]
    rfl
  map_eventFlip v h h' := ⟨_, rfl, rfl⟩
  map_endpoint p h := ⟨_, rfl⟩
  blackCorner_map := by rintro ⟨p | v, h⟩ <;> rfl
  map_lt := by
    rintro ⟨e, j⟩ ⟨e', j'⟩ hp hq p' q' h₁ h₂ (rfl : e = e')
    cases h₁
    cases h₂
    refine (Iff.symm ((K.lt_endEquiv_symm_iff e _ _).trans ?_))
    simp only [endKey]
    omega

/-- The pushed system in the union. -/
noncomputable def pushedCopy (u : L.pushedSystem.FaceItem → Bool) :
    L.pushedSystem.MarkedCopy u K.union where
  toFun p := K.partEquiv.symm (.inr p.1)
  injective := K.partEquiv.symm.injective.comp (Sum.inr_injective.comp Subtype.val_injective)
  band c hc := hc
  map_faceMate p h := by
    show _ = K.partEquiv.symm (K.partMate (K.partEquiv (K.partEquiv.symm _)))
    rw [Equiv.apply_symm_apply]
    rfl
  map_eventFlip v h h' := ⟨_, rfl, rfl⟩
  map_endpoint p h := ⟨_, rfl⟩
  blackCorner_map := by rintro ⟨p | v, h⟩ <;> rfl
  map_lt := by
    rintro ⟨e, j⟩ ⟨e', j'⟩ hp hq p' q' h₁ h₂ (rfl : e = e')
    cases h₁
    cases h₂
    exact (Iff.symm ((K.lt_endEquiv_symm_iff e _ _).trans (K.endKey_lt_iff e j j')))

end CopySide

/-- **The flip does not change the code**: at maximal excess the codes of a state and of the state
pushed off a leaf are flype-related, if that of the pushed one is planar, connected and reduced. -/
theorem flypeEquiv_code_pushed (hF : F.IsSpherical) (hFr : F.IsReduced) (hS : S.IsNonCrossing)
    (he : (F.numBlack : ℤ) - 1 ≤ S.excess) (hS' : L.pushed.IsNonCrossing)
    (he' : (F.numBlack : ℤ) - 1 ≤ L.pushed.excess)
    (K : L.CopySide S.toArcSystem.systemArc) (hK : K.union.IsNonCrossing)
    {A A' : Type} [Fintype A] [Fintype A'] {G : Frame A} {G' : Frame A'}
    (hG : S.toArcSystem.IsCodeFrame G) (hG' : L.pushedSystem.IsCodeFrame G')
    (hp : G'.code.IsPlanar) (hc : G'.code.IsConnected) (hr : G'.code.IsReduced) :
    G.code.FlypeEquiv G'.code := by
  obtain ⟨P, _, ⟨V⟩⟩ := State.exists_piecePotential hF hS he
  obtain ⟨P', _, ⟨V'⟩⟩ := State.exists_piecePotential hF hS' he'
  exact Relation.EqvGen.symm _ _ (ArcSystem.flypeEquiv_of_copies hF hFr hK
    (K.pushedCopy L.pushedSystem.systemArc) K.keptCopy V' V hG' hG hp hc hr)

end Leaf

end Canon.Flyping

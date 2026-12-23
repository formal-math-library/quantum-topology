import Canon.Other.Proofs.Knot.Tangle.StrandTrace
import Mathlib.Data.Fintype.Card

/-!
# Bottom tangles without components

A word of slices that starts at the empty line and is not empty starts with a minimum, and a piece
of strand once begun never disappears. So a bottom tangle without components has no slices.

## Main results

* `Canon.BottomTangleDiagram.slices_eq_nil`
-/

namespace Canon

namespace SlicedTangle.StrandTrace

universe u

variable {κ : Type u} {s : List (TangleEnd κ)}

/-- A slice keeps a piece. -/
theorem addSlice_numPieces_pos : ∀ (x : Slice κ (NoCoupon κ)) (p : StrandTrace s x.src),
    0 < p.numPieces → 0 < (addSlice x p).numPieces
  | ⟨_, .crossing _ _ _, _⟩, _, h => h
  | ⟨_, .cup _, _⟩, p, _ => Nat.succ_pos p.numPieces
  | ⟨l, .cap a, r⟩, ⟨0, top, _⟩, _ =>
    (top (middle l [a, a.flip] r ⟨0, by simp⟩)).elim0
  | ⟨l, .cap a, r⟩, ⟨n + 1, top, bottom⟩, _ => by
    show 0 < (addCap l r a ⟨n + 1, top, bottom⟩).numPieces
    simp only [addCap]
    split_ifs with h
    · exact Nat.succ_pos n
    · refine Nat.pos_of_ne_zero fun hn => ?_
      change n = 0 at hn
      subst hn
      exact h (Subsingleton.elim (α := Fin 1) _ _)
  | ⟨_, .coupon box, _⟩, _, _ => nomatch box

/-- A word keeps a piece. -/
theorem addWord_numPieces_pos : ∀ {t u : List (TangleEnd κ)} (w : List (Slice κ (NoCoupon κ)))
    (h : IsPath t w u) (p : StrandTrace s t), 0 < p.numPieces → 0 < (addWord w h p).numPieces
  | _, _, [], h, p, hp => by
    cases h
    exact hp
  | _, _, x :: w, ⟨hx, h⟩, p, hp => by
    cases hx
    exact addWord_numPieces_pos w h _ (addSlice_numPieces_pos x p hp)

end SlicedTangle.StrandTrace

namespace BottomTangleDiagram

open SlicedTangle StrandTrace

/-- A bottom tangle without components has no slices. -/
theorem slices_eq_nil (T : BottomTangleDiagram 0) : T.diagram.slices = [] := by
  have h0 : T.diagram.strandTrace.numPieces = 0 := by
    simpa using (Fintype.card_congr (Equiv.ofBijective _ T.bijective_component)).symm
  suffices key : ∀ (s : List (TangleEnd Unit)) (w : List (Slice Unit (NoCoupon Unit)))
      (hp : IsPath s w []), s = [] → ((initial s).addWord w hp).numPieces = 0 → w = [] from
    key _ _ T.diagram.isPath rfl h0
  intro s w hp hs h0
  rcases w with _ | ⟨x, w⟩
  · rfl
  exfalso
  refine (Nat.ne_of_gt ?_) h0
  obtain ⟨hx, h⟩ := hp
  subst hs
  refine addWord_numPieces_pos w h _ ?_
  obtain ⟨l, g, r⟩ := x
  cases g with
  | crossing a b o =>
    exact absurd (congrArg List.length hx) (by simp [Slice.src, Generator.src])
  | cap a => exact absurd (congrArg List.length hx) (by simp [Slice.src, Generator.src])
  | cup a => exact Nat.succ_pos _
  | coupon box => exact nomatch box

end BottomTangleDiagram

end Canon

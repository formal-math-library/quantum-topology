/-
Moves of brackets between any two bracketings of one cut.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.Ring.DrawsLevels

/-!
# Moves of brackets

Any two bracketings of the same number of letters are joined by levels that are moves of brackets,
and these draw nothing.

## Main results

* `SkeinStructure.NullType.exists_bracketMoves`: the moves.
-/

open Autonomous.WordCat TangleB
open Kontsevich (Level leftComb)
open Kontsevich.Level.Shape SkeinStructure.LoopExpansion

namespace SkeinStructure.NullType

/-- A level that is a move of brackets. -/
def IsBracketMove (l : Level.Shape) : Prop :=
  ∃ (rev : Bool) (t : FreeMagma Unit) (i : ℕ) (A B C : FreeMagma Unit) (hi : i < t.length),
    l = .move rev t i A B C (hi := hi)

/-- Runs of moves between two bracketings. -/
def MovesJoin (u v : FreeMagma Unit) : Prop :=
  ∃ ls : List Level.Shape, LoopExpansion.IsChain u ls v ∧ ∀ l ∈ ls, IsBracketMove l

/-- No move. -/
theorem MovesJoin.refl (u : FreeMagma Unit) : MovesJoin u u :=
  ⟨[], LoopExpansion.IsChain.nil _, fun _ h => absurd h List.not_mem_nil⟩

/-- One run after another. -/
theorem MovesJoin.trans {u v w : FreeMagma Unit} (h : MovesJoin u v) (h' : MovesJoin v w) :
    MovesJoin u w := by
  obtain ⟨l, hl, hl'⟩ := h
  obtain ⟨r, hr, hr'⟩ := h'
  exact ⟨l ++ r, hl.append hr, fun x hx => (List.mem_append.1 hx).elim (hl' x) (hr' x)⟩

/-- One move, in either direction. -/
theorem movesJoin_assoc (rev : Bool) (A B C : FreeMagma Unit) :
    MovesJoin (if rev then A * B * C else A * (B * C))
      (if rev then A * (B * C) else A * B * C) := by
  refine ⟨[.move rev (.of ()) 0 A B C (hi := Nat.one_pos)], ?_,
    fun l hl => ⟨rev, _, 0, A, B, C, _, List.mem_singleton.1 hl⟩⟩
  cases rev <;> exact LoopExpansion.IsChain.cons rfl (LoopExpansion.IsChain.nil _)

/-- Moves inside a part of a bracketing, given by a map of levels. -/
theorem MovesJoin.map {u v u' v' : FreeMagma Unit} (h : MovesJoin u v)
    (F : NonAssocWord Unit → NonAssocWord Unit)
    (hu : F u = u') (hv : F v = v')
    (hF : ∀ l, IsBracketMove l → ∃ l', IsBracketMove l' ∧ l'.above = F l.above ∧
      l'.below = F l.below) : MovesJoin u' v' := by
  obtain ⟨ls, hls, hmove⟩ := h
  suffices key : ∀ (ls : List Level.Shape) (y z : NonAssocWord Unit),
      LoopExpansion.IsChain y ls z → (∀ l ∈ ls, IsBracketMove l) →
      ∃ ls', LoopExpansion.IsChain (F y) ls' (F z) ∧ ∀ l ∈ ls', IsBracketMove l by
    have := key ls _ _ hls hmove
    rwa [hu, hv] at this
  intro ls
  induction ls with
  | nil =>
    intro y z h _
    obtain rfl : z = y := by simpa [LoopExpansion.IsChain] using h
    exact ⟨[], LoopExpansion.IsChain.nil _, fun _ h => absurd h List.not_mem_nil⟩
  | cons a ls ih =>
    intro y z h hm
    have h' : a.above = y ∧ LoopExpansion.IsChain a.below ls z := by
      unfold LoopExpansion.IsChain at h ⊢
      simpa using h
    obtain ⟨a', ha', e1, e2⟩ := hF a (hm a List.mem_cons_self)
    obtain ⟨ls', hls', hm'⟩ := ih _ _ h'.2 fun l hl => hm l (List.mem_cons_of_mem _ hl)
    refine ⟨a' :: ls', LoopExpansion.IsChain.cons (e1.trans (by rw [h'.1])) (e2 ▸ hls'),
      fun l hl => ?_⟩
    rcases List.mem_cons.1 hl with rfl | hl
    exacts [ha', hm' l hl]

/-- Moves in the left factor. -/
theorem MovesJoin.mul_right {u v : FreeMagma Unit} (h : MovesJoin u v) (y : FreeMagma Unit) :
    MovesJoin (u * y) (v * y) := by
  refine h.map (· * (y : NonAssocWord Unit)) rfl rfl ?_
  rintro _ ⟨rev, t, i, A, B, C, hi, rfl⟩
  have hi' : i < (t * y).length := lt_of_lt_of_le hi (Nat.le_add_right t.length y.length)
  refine ⟨.move rev (t * y) i A B C (hi := hi'), ⟨rev, _, i, A, B, C, _, rfl⟩, ?_, ?_⟩ <;>
    cases rev <;> exact (substAt_mul _ t y i).trans (if_pos hi)

/-- Moves in the right factor. -/
theorem MovesJoin.mul_left {u v : FreeMagma Unit} (h : MovesJoin u v) (x : FreeMagma Unit) :
    MovesJoin (x * u) (x * v) := by
  refine h.map ((x : NonAssocWord Unit) * ·) rfl rfl ?_
  rintro _ ⟨rev, t, i, A, B, C, hi, rfl⟩
  have hi' : x.length + i < (x * t).length := Nat.add_lt_add_left hi x.length
  have e : ∀ v, NonAssocWord.substAt v (x * t) (x.length + i) =
      (x : NonAssocWord Unit) * NonAssocWord.substAt v t i := fun v => by
    rw [substAt_mul, if_neg (by omega), Nat.add_sub_cancel_left]
  refine ⟨.move rev (x * t) (x.length + i) A B C (hi := hi'),
    ⟨rev, _, _, A, B, C, _, rfl⟩, ?_, ?_⟩ <;> cases rev <;> exact e _

/-- A product of left-normed bracketings is rebracketed left-normed, and back. -/
theorem movesJoin_comb_mul (a : ℕ) : ∀ b,
    MovesJoin (leftComb a * leftComb b) (leftComb (a + b + 1)) ∧
      MovesJoin (leftComb (a + b + 1)) (leftComb a * leftComb b)
  | 0 => ⟨.refl _, .refl _⟩
  | b + 1 => by
    obtain ⟨h1, h2⟩ := movesJoin_comb_mul a b
    have f := movesJoin_assoc false (leftComb a) (leftComb b) (.of ())
    have g := movesJoin_assoc true (leftComb a) (leftComb b) (.of ())
    simp only [Bool.false_eq_true, if_false, if_true] at f g
    exact ⟨f.trans (h1.mul_right _), (h2.mul_right _).trans g⟩

/-- Any bracketing is joined to the left-normed one, both ways. -/
theorem movesJoin_leftComb (u : FreeMagma Unit) :
    MovesJoin u (leftComb (u.length - 1)) ∧ MovesJoin (leftComb (u.length - 1)) u := by
  induction u with
  | ih1 a => exact ⟨.refl _, .refl _⟩
  | ih2 x y hx hy =>
    have hlx := FreeMagma.length_pos x
    have hly := FreeMagma.length_pos y
    have e : (x * y).length - 1 = (x.length - 1) + (y.length - 1) + 1 := by
      show x.length + y.length - 1 = _
      omega
    obtain ⟨h1, h2⟩ := movesJoin_comb_mul (x.length - 1) (y.length - 1)
    rw [e]
    exact ⟨((hx.1.mul_right y).trans (hy.1.mul_left _)).trans h1,
      h2.trans ((hy.2.mul_left _).trans (hx.2.mul_right y))⟩

/-- A move of brackets draws nothing on a cut with as many letters as its brackets. -/
theorem IsBracketMove.draws₁ {l : Level.Shape} (h : IsBracketMove l) {Z : List Bool}
    (hZ : Z.length = l.above.length) : l.Draws₁ none Z Z := by
  obtain ⟨rev, t, i, A, B, C, hi, rfl⟩ := h
  have := (width_move rev t i A B C hi).1
  exact draws₁_move' _ _ _ _ _ hi _ (by omega)

/-- Moves of brackets keep the number of letters. -/
theorem IsBracketMove.length_below {l : Level.Shape} (h : IsBracketMove l) :
    l.below.length = l.above.length := by
  obtain ⟨rev, t, i, A, B, C, hi, rfl⟩ := h
  have := width_move rev t i A B C hi
  omega

/-- Moves of brackets draw nothing. -/
theorem drawsLevels_of_moves : ∀ {ls : List Level.Shape} {y z : NonAssocWord Unit} {Z : List Bool},
    LoopExpansion.IsChain y ls z → (∀ l ∈ ls, IsBracketMove l) → Z.length = y.length →
      DrawsLevels ls [] Z Z
  | [], _, _, Z, _, _, _ => .nil Z
  | a :: ls, y, z, Z, h, hm, hZ => by
    have h' : a.above = y ∧ LoopExpansion.IsChain a.below ls z := by
      unfold LoopExpansion.IsChain at h ⊢
      simpa using h
    have ha := hm a List.mem_cons_self
    simpa using DrawsLevels.cons (ha.draws₁ (h'.1 ▸ hZ))
      (drawsLevels_of_moves (Z := Z) h'.2 (fun l hl => hm l (List.mem_cons_of_mem _ hl))
        (by rw [ha.length_below, h'.1, hZ]))

/-- **Moves between any two bracketings**: two bracketings with the same number of letters are
joined by moves of brackets, and these draw nothing. -/
theorem exists_bracketMoves {u v : FreeMagma Unit} (h : u.length = v.length) :
    ∃ ls : List Level.Shape, LoopExpansion.IsChain u ls v ∧ (∀ l ∈ ls, IsBracketMove l) ∧
      ∀ Z : List Bool, Z.length = u.length → DrawsLevels ls [] Z Z := by
  obtain ⟨ls, hls, hm⟩ := (movesJoin_leftComb u).1.trans (h ▸ (movesJoin_leftComb v).2)
  exact ⟨ls, hls, hm, fun Z hZ => drawsLevels_of_moves hls hm
    (by rw [hZ, NonAssocWord.length_coe])⟩

end SkeinStructure.NullType

import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Cancellation
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Positions
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.WordReverse

/-!
# The pairs of two letters under a word of exchanges

When a word carries the letters of some pairs to a list beginning with `a`, `b`, these two letters
belong to one pair or to two; up to moves, a regauging brings that pair or these pairs to the front,
and the word begins accordingly.

## Main results

* `SwapWord.exists_move_lift`: a word fixing the first position is a lift, up to a move.
* `SwapWord.exists_partners`: the two cases for the first two letters of the target.
-/

namespace Canon.SymmetricMonoidalBicategoryData

universe o

variable {O : Type o} {a b : O}

namespace SwapWord

/-- A word of exchanges keeps the number of letters. -/
theorem length_eq : ∀ {L L' : List O}, SwapWord L L' → L.length = L'.length
  | _, _, .id _ => rfl
  | _, _, .swap _ _ _ => rfl
  | _, _, .comp e e' => (length_eq e).trans (length_eq e')
  | _, _, .lift _ e => congrArg (· + 1) (length_eq e)

/-- A word of exchanges carries every letter with it. -/
theorem getElem?_position : ∀ {L L' : List O} (e : SwapWord L L') (i : ℕ),
    L'[e.position i]? = L[i]?
  | _, _, .id _, _ => rfl
  | _, _, .swap _ _ _, 0 => by simp [position]
  | _, _, .swap _ _ _, 1 => by simp [position]
  | _, _, .swap _ _ _, i + 2 => by simp [position, Equiv.swap_apply_def]
  | _, _, .comp e e', i => (getElem?_position e' _).trans (getElem?_position e i)
  | _, _, .lift _ _, 0 => rfl
  | _, _, .lift _ e, i + 1 => by simp [position, getElem?_position e i]

/-- A word fixing the first position is a lifted word, up to a move. -/
theorem exists_move_lift {x : O} {L L' : List O} (e : SwapWord (x :: L) (x :: L'))
    (h : e.position 0 = 0) : ∃ r : SwapWord L L', Nonempty (SwapMove e (.lift x r)) := by
  obtain ⟨R, Q, r, ⟨m⟩⟩ := exists_move_bring e (.head (x := x) L')
  have hQ : Q.index = 0 := by
    apply e.position_bijective.1
    rw [h]
    have := congrFun ((SwapMove.rightUnit e).symm.trans m).position_eq Q.index
    simpa [position, Pick.position_bring] using this
  obtain ⟨rfl, hQ'⟩ := Pick.eq_of_index_eq Q (.head L) (hQ.trans rfl)
  obtain rfl := eq_of_heq hQ'
  exact ⟨r, ⟨(SwapMove.rightUnit e).symm.trans (m.trans (.leftUnit _))⟩⟩

/-- A word fixing the first two positions is lifted twice, up to a move. -/
theorem exists_move_lift_lift {x y : O} {L L' : List O}
    (e : SwapWord (x :: y :: L) (x :: y :: L')) (h : e.position 0 = 0) (h' : e.position 1 = 1) :
    ∃ r : SwapWord L L', Nonempty (SwapMove e (.lift x (.lift y r))) := by
  obtain ⟨r, ⟨m⟩⟩ := exists_move_lift e h
  have h₀ : r.position 0 = 0 := by
    have := congrFun m.position_eq 1
    simpa [position, h'] using this.symm
  obtain ⟨r', ⟨m'⟩⟩ := exists_move_lift r h₀
  exact ⟨r', ⟨m.trans (.lift x m')⟩⟩

/-- Every position in a list has a pick. -/
theorem exists_pick : ∀ (L : List O) {i : ℕ} {x : O}, L[i]? = some x →
    ∃ (R : List O) (Q : Pick x L R), Q.index = i
  | [], _, _, h => by simp at h
  | y :: L, 0, x, h => by
    obtain rfl : y = x := by simpa using h
    exact ⟨L, .head L, rfl⟩
  | y :: L, i + 1, x, h => by
    obtain ⟨R, Q, hQ⟩ := exists_pick L (i := i) (x := x) (by simpa using h)
    exact ⟨y :: R, .tail y Q, by simp [Pick.index, hQ]⟩

/-- A word on places of pairs moves the two letters of a pair together. -/
theorem position_double : ∀ {P P' : List Unit} (g : SwapWord P P') (k : ℕ),
    (g.double a b).position (2 * k) = 2 * g.position k ∧
      (g.double a b).position (2 * k + 1) = 2 * g.position k + 1
  | _, _, .id _, _ => ⟨rfl, rfl⟩
  | _, _, .swap _ _ _, k => by
    match k with
    | 0 => simp [position, Equiv.swap_apply_def]
    | 1 => simp [position, Equiv.swap_apply_def]
    | k + 2 => simp [position, Equiv.swap_apply_def, Nat.mul_add]
  | _, _, .comp e e', k => by
    simp [position, (position_double e k).1, (position_double e k).2,
      (position_double e' (e.position k)).1, (position_double e' (e.position k)).2]
  | _, _, .lift _ _, 0 => by simp [position]
  | _, _, .lift _ e, k + 1 => by
    simp [position, Nat.mul_add, (position_double e k).1, (position_double e k).2]

/-- The letters of the pairs alternate. -/
theorem getElem?_pairList : ∀ (P : List Unit) {i : ℕ} {x : O},
    (pairList a b P)[i]? = some x →
      ∃ k, P[k]? = some () ∧ (i = 2 * k ∧ x = a ∨ i = 2 * k + 1 ∧ x = b)
  | [], _, _, h => by simp at h
  | _ :: P, 0, x, h => ⟨0, rfl, .inl ⟨rfl, by simpa using h.symm⟩⟩
  | _ :: P, 1, x, h => ⟨0, rfl, .inr ⟨rfl, by simpa using h.symm⟩⟩
  | _ :: P, i + 2, x, h => by
    obtain ⟨k, hk, hk'⟩ := getElem?_pairList P (i := i) (x := x) (by simpa using h)
    refine ⟨k + 1, by simpa using hk, ?_⟩
    rcases hk' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨by omega, rfl⟩
    · exact .inr ⟨by omega, rfl⟩

/-- Regauging behind a word. -/
def regauge {P P' : List Unit} (g : SwapWord P P') {L : List O}
    (w : SwapWord (pairList a b P) L) :
    SwapMove (.comp (g.double a b) (.comp (g.double a b).reverse w)) w :=
  .trans (.symm (.assoc _ _ _))
    (.trans (.whiskerRight (SwapMove.compReverse _) _) (.leftUnit _))

/-- The two first letters of the target of a word belong to one pair, brought to the front, or to
two pairs, brought to the front and crossed. -/
theorem exists_partners (hab : a ≠ b) {P : List Unit} {L : List O}
    (w : SwapWord (pairList a b P) (a :: b :: L)) :
    (∃ (P' : List Unit) (g : SwapWord P (() :: P')) (r : SwapWord (pairList a b P') L),
      Nonempty (SwapMove (.comp (g.double a b) (.lift a (.lift b r))) w)) ∨
    (∃ (P' : List Unit) (g : SwapWord P (() :: () :: P'))
      (r : SwapWord (a :: b :: pairList a b P') L),
      Nonempty (SwapMove
        (.comp (g.double a b) (.comp (pairCross a b (pairList a b P')) (.lift a (.lift b r))))
        w)) := by
  obtain ⟨i, hi⟩ := w.position_bijective.2 0
  obtain ⟨j, hj⟩ := w.position_bijective.2 1
  have hia : (pairList a b P)[i]? = some a := by rw [← w.getElem?_position i, hi]; rfl
  have hjb : (pairList a b P)[j]? = some b := by rw [← w.getElem?_position j, hj]; rfl
  obtain ⟨k, hk, hk'⟩ := getElem?_pairList P hia
  obtain ⟨l, hl, hl'⟩ := getElem?_pairList P hjb
  obtain ⟨rfl, -⟩ : i = 2 * k ∧ a = a := hk'.resolve_right fun h => hab h.2
  obtain ⟨rfl, -⟩ : j = 2 * l + 1 ∧ b = b := hl'.resolve_left fun h => hab h.2.symm
  obtain ⟨P₁, Q, rfl⟩ := exists_pick P hk
  let g : SwapWord P (() :: P₁) := Q.bring
  let w₁ := SwapWord.comp (g.double a b).reverse w
  have hw₁ : ∀ n, w₁.position ((g.double a b).position n) = w.position n := fun n =>
    congrFun (regauge g w).position_eq n
  have hg : g.position Q.index = 0 := Q.position_bring
  by_cases hkl : Q.index = l
  · subst hkl
    have h₀ : w₁.position 0 = 0 :=
        by simpa [(position_double g _).1, hg, hi] using hw₁ (2 * Q.index)
    have h₁ : w₁.position 1 = 1 := by
      simpa [(position_double g _).2, hg, hj] using hw₁ (2 * Q.index + 1)
    obtain ⟨r, ⟨m⟩⟩ := exists_move_lift_lift (L' := L) w₁ h₀ h₁
    exact .inl ⟨P₁, g, r, ⟨.trans (.whiskerLeft _ m.symm) (regauge g w)⟩⟩
  · obtain ⟨l', hl'⟩ : ∃ l', g.position l = l' + 1 := by
      refine ⟨g.position l - 1, (Nat.succ_pred_eq_of_ne_zero fun h0 => hkl ?_).symm⟩
      exact g.position_bijective.1 (hg.trans h0.symm)
    have hl₁ : P₁[l']? = some () := by
      have := g.getElem?_position l
      rw [hl', hl] at this
      simpa using this
    obtain ⟨P₂, Q', rfl⟩ := exists_pick P₁ hl₁
    let g' : SwapWord P (() :: () :: P₂) := .comp g (.lift () Q'.bring)
    have hg₀ : g'.position Q.index = 0 := by simp [g', position, hg]
    have hg₁ : g'.position l = 1 := by simp [g', position, hl', Pick.position_bring]
    let w₂ := SwapWord.comp (g'.double a b).reverse w
    have hw₂ : ∀ n, w₂.position ((g'.double a b).position n) = w.position n := fun n =>
      congrFun (regauge g' w).position_eq n
    let w₃ := SwapWord.comp (pairCross a b (pairList a b P₂)) w₂
    have h₂₀ : w₂.position 0 = 0 := by
      simpa [(position_double g' _).1, hg₀, hi] using hw₂ (2 * Q.index)
    have h₂₃ : w₂.position 3 = 1 := by
      simpa [(position_double g' _).2, hg₁, hj] using hw₂ (2 * l + 1)
    have h₀ : w₃.position 0 = 0 := by simp [w₃, position, h₂₀]
    have h₁ : w₃.position 1 = 1 := by simp [w₃, position, Equiv.swap_apply_def, h₂₃]
    obtain ⟨r, ⟨m⟩⟩ := exists_move_lift_lift (L' := L) w₃ h₀ h₁
    obtain ⟨n⟩ := SwapMove.nonempty_of_position_eq
      (p := SwapWord.comp (pairCross a b (pairList a b P₂)) w₃) (q := w₂) (by
        funext k
        match k with
        | 0 => simp [w₃, position]
        | 1 => simp [w₃, position, Equiv.swap_apply_def]
        | 2 => simp [w₃, position, Equiv.swap_apply_def]
        | 3 => simp [w₃, position, Equiv.swap_apply_def]
        | k + 4 => simp [w₃, position, Equiv.swap_apply_def])
    exact .inr ⟨P₂, g', r, ⟨.trans (.whiskerLeft _ (.trans (.whiskerLeft _ m.symm) n))
      (regauge g' w)⟩⟩

end SwapWord

end Canon.SymmetricMonoidalBicategoryData

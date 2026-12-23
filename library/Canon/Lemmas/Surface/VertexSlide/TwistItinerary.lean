/-
Twists along a loop edge: the pieces of a piece after the twist.
-/
import Canon.Lemmas.Surface.VertexSlide.TwistStates

/-!
# Twisting around a loop edge: the pieces of a piece

In the setting of `Canon/Lemmas/Surface/VertexSlide/TwistStates.lean` — a loop edge, the side
`a` of the face `h`, the corners `q, σ q, …, σ^(m-1) q` between its two ends, and corner
numbers `x` with no arc around the corner `a` of `h` — a closed curve of the old system is a
periodic sequence of states, each joined to the next by a piece.  The twist replaces every
piece by a chain of pieces of the new system: the piece itself and, when it starts or ends on
the loop, the `m + 1` pieces of one turn around the closed curve along the loop.  Put end to
end, these chains are the sequences of states of the closed curves of the new system
(`Canon/Lemmas/Surface/VertexSlide/ChainTrack.lean`).

## Main definitions

* `Surface.twistLength x m h a P`: the number of pieces which the piece at the state `P`
  becomes.
* `Surface.twistChain side σ x q m h a P`: their states.

## Main results

* `Surface.IsTwistRun.isItineraryStep_twistChain`: the pieces of a piece are pieces of the new
  numbers, and they end where the piece ends.
* `Surface.IsTwistRun.eq_of_twistChain_eq`: the states of the pieces of different pieces are
  different.
-/

noncomputable section

namespace Surface

open IdealRealization

variable {F E : Type*}

open Classical in
/-- The number of pieces of the new numbers which the piece of the old numbers at the state `P`
becomes under the twist: `m + 2` for a piece which starts on the loop, or ends on it after an
arc around the corner `a + 1` of `h`, and one for the others. -/
def twistLength (x : F → Fin 3 → ℕ) (m : ℕ) (h : F) (a : Fin 3) (P : F × Fin 3 × ℕ) : ℕ :=
  if (P.1, P.2.1) = (h, a) ∨ ((P.1, P.2.1) = (h, a + 1) ∧ P.2.2 < x h (a + 1)) then m + 2 else 1

open Classical in
/-- The states of the pieces of the new numbers which the piece of the old numbers at the state
`P` becomes under the twist: the state of the new numbers at the same point and, for a piece
which starts or ends on the loop, the states of its turn around the closed curve. -/
def twistChain (side : F → Fin 3 → E) (σ : Equiv.Perm (F × Fin 3)) (x : F → Fin 3 → ℕ)
    (q : F × Fin 3) (m : ℕ) (h : F) (a : Fin 3) (P : F × Fin 3 × ℕ) (l : ℕ) : F × Fin 3 × ℕ :=
  if l = 0 then twistState σ x q m h a P
  else if (P.1, P.2.1) = (h, a) then
    stateRev side (fun f k => twistNumbers σ x q m h a f k + twistNumbers σ x q m h a f (k + 1))
      (((σ ^ (m + 1 - l)) q).1, ((σ ^ (m + 1 - l)) q).2, x h (a + 1) - 1 - P.2.2)
  else (((σ ^ (l - 1)) q).1, ((σ ^ (l - 1)) q).2, P.2.2)

section Chain

variable {side : F → Fin 3 → E} {σ : Equiv.Perm (F × Fin 3)} {x : F → Fin 3 → ℕ}
  {q : F × Fin 3} {m : ℕ} {h : F} {a : Fin 3}

/-- Every piece becomes at least one piece. -/
theorem twistLength_pos (P : F × Fin 3 × ℕ) : 0 < twistLength x m h a P := by
  rw [twistLength]
  split_ifs <;> omega

/-- A piece which starts on the loop becomes `m + 2` pieces. -/
theorem twistLength_left (r : ℕ) : twistLength x m h a (h, a, r) = m + 2 :=
  if_pos (Or.inl rfl)

/-- A piece which ends on the loop after an arc around the corner `a + 1` of `h` becomes
`m + 2` pieces. -/
theorem twistLength_right {r : ℕ} (hr : r < x h (a + 1)) :
    twistLength x m h a (h, a + 1, r) = m + 2 :=
  if_pos (Or.inr ⟨rfl, hr⟩)

/-- A piece which does not meet the loop stays one piece. -/
theorem twistLength_of_ne {P : F × Fin 3 × ℕ} (hP : (P.1, P.2.1) ≠ (h, a))
    (hP' : (P.1, P.2.1) = (h, a + 1) → x h (a + 1) ≤ P.2.2) : twistLength x m h a P = 1 :=
  if_neg fun h1 => h1.elim hP fun h2 => absurd h2.2 (not_lt.2 (hP' h2.1))

/-- The first state of the pieces of a piece. -/
theorem twistChain_zero (P : F × Fin 3 × ℕ) :
    twistChain side σ x q m h a P 0 = twistState σ x q m h a P :=
  if_pos rfl

/-- The states of the turn of a piece which starts on the loop. -/
theorem twistChain_left_succ (r i : ℕ) :
    twistChain side σ x q m h a (h, a, r) (i + 1) = stateRev side
      (fun f k => twistNumbers σ x q m h a f k + twistNumbers σ x q m h a f (k + 1))
      (((σ ^ (m - i)) q).1, ((σ ^ (m - i)) q).2, x h (a + 1) - 1 - r) := by
  rw [twistChain, if_neg (Nat.succ_ne_zero i), if_pos rfl, Nat.add_sub_add_right]

/-- The states of the turn of a piece which ends on the loop. -/
theorem twistChain_right_succ (r i : ℕ) :
    twistChain side σ x q m h a (h, a + 1, r) (i + 1) = (((σ ^ i) q).1, ((σ ^ i) q).2, r) := by
  rw [twistChain, if_neg (Nat.succ_ne_zero i),
    if_neg fun h1 => ne_add_one_fin_three a (Prod.ext_iff.1 h1).2.symm, Nat.add_sub_cancel]

end Chain

variable {side : F → Fin 3 → E} (hs : SideLeTwo side) (hb : ∀ f k, ¬ IsBoundarySide side f k)
  {x : F → Fin 3 → ℕ} {q : F × Fin 3} {m : ℕ} {h : F} {a : Fin 3}
  (hx : ∀ f k, x f k + x f (k + 1) = x (partner side f k).1 (partner side f k).2 +
    x (partner side f k).1 ((partner side f k).2 + 1))
  (hrun : IsTwistRun (cornerPerm hs hb) x q m h a)

include hx hrun in
/-- **The pieces of a piece.**  The piece of the old numbers at the state `P` becomes a chain of
pieces of the new numbers, from the state of the new numbers at the same point to the state of
the new numbers at the point at which the piece ends. -/
theorem IsTwistRun.isItineraryStep_twistChain {P P' : F × Fin 3 × ℕ}
    (hPP' : IsItineraryStep side (fun f k => x f k + x f (k + 1)) P P') {l : ℕ}
    (hl : l < twistLength x m h a P) :
    IsItineraryStep side
      (fun f k => twistNumbers (cornerPerm hs hb) x q m h a f k +
        twistNumbers (cornerPerm hs hb) x q m h a f (k + 1))
      (twistChain side (cornerPerm hs hb) x q m h a P l)
      (if l + 1 < twistLength x m h a P then twistChain side (cornerPerm hs hb) x q m h a P (l + 1)
        else twistState (cornerPerm hs hb) x q m h a P') := by
  by_cases h1 : (P.1, P.2.1) = (h, a)
  · obtain ⟨f, k, r⟩ := P
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    rw [twistLength_left] at hl ⊢
    obtain ⟨A, hA0, hA2, hAs, hA1⟩ := hrun.exists_chain_of_loop hs hb hx hPP'
    have e : ∀ l' ≤ m + 1, twistChain side (cornerPerm hs hb) x q m f k (f, k, r) l' = A l' := by
      intro l' hl'
      rcases l' with _ | i
      · rw [twistChain_zero, hrun.twistState_left, hA0]
      · rw [twistChain_left_succ, hA1 i (by omega)]
    rw [e l (by omega)]
    split_ifs with h2
    · rw [e (l + 1) (by omega)]
      exact hAs l hl
    · obtain rfl : l = m + 1 := by omega
      rw [← hA2]
      exact hAs (m + 1) (by omega)
  · by_cases h2 : (P.1, P.2.1) = (h, a + 1) ∧ P.2.2 < x h (a + 1)
    · obtain ⟨f, k, r⟩ := P
      obtain ⟨h3, hr⟩ := h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
      dsimp only at hr
      rw [twistLength_right hr] at hl ⊢
      obtain ⟨A, hA0, hA2, hAs, hA1⟩ := hrun.exists_chain_to_loop hs hb hr hPP'
      have e : ∀ l' ≤ m + 1,
          twistChain side (cornerPerm hs hb) x q m f a (f, a + 1, r) l' = A l' := by
        intro l' hl'
        rcases l' with _ | i
        · rw [twistChain_zero, hrun.twistState_right, hA0]
        · rw [twistChain_right_succ, hA1 i (by omega)]
      rw [e l (by omega)]
      split_ifs with h2
      · rw [e (l + 1) (by omega)]
        exact hAs l hl
      · obtain rfl : l = m + 1 := by omega
        rw [← hA2]
        exact hAs (m + 1) (by omega)
    · have h3 : (P.1, P.2.1) = (h, a + 1) → x h (a + 1) ≤ P.2.2 :=
        fun h3 => not_lt.1 fun h4 => h2 ⟨h3, h4⟩
      rw [twistLength_of_ne h1 h3] at hl ⊢
      obtain rfl : l = 0 := by omega
      rw [twistChain_zero, if_neg (lt_irrefl 1)]
      exact hrun.isItineraryStep_twistState hs hb hPP' h1 h3

include hrun in
/-- The number of points of the new numbers on a side which starts at a corner of the run or at
the corner `a + 1` of `h`. -/
theorem IsTwistRun.twistNumbers_add_pow {i : ℕ} (hi : i ≤ m) :
    twistNumbers (cornerPerm hs hb) x q m h a ((cornerPerm hs hb ^ i) q).1
          ((cornerPerm hs hb ^ i) q).2 +
        twistNumbers (cornerPerm hs hb) x q m h a ((cornerPerm hs hb ^ i) q).1
          (((cornerPerm hs hb ^ i) q).2 + 1) =
      x ((cornerPerm hs hb ^ i) q).1 ((cornerPerm hs hb ^ i) q).2 +
        x ((cornerPerm hs hb ^ i) q).1 (((cornerPerm hs hb ^ i) q).2 + 1) + x h (a + 1) +
        twistShift (cornerPerm hs hb) x q m h a
          (partner side ((cornerPerm hs hb ^ i) q).1 ((cornerPerm hs hb ^ i) q).2) := by
  have h1 : twistShift (cornerPerm hs hb) x q m h a
      (((cornerPerm hs hb ^ i) q).1, ((cornerPerm hs hb ^ i) q).2) = x h (a + 1) :=
    twistShift_pow hi
  rw [hrun.twistNumbers_add hs hb, h1]

include hrun in
/-- The states of the turns of the pieces which start on the loop are different. -/
theorem IsTwistRun.eq_of_stateRev_pow_eq {i j r s : ℕ} (hi : i ≤ m) (hj : j ≤ m)
    (hr : r < x h (a + 1)) (hs' : s < x h (a + 1))
    (heq : stateRev side
        (fun f k => twistNumbers (cornerPerm hs hb) x q m h a f k +
          twistNumbers (cornerPerm hs hb) x q m h a f (k + 1))
        (((cornerPerm hs hb ^ i) q).1, ((cornerPerm hs hb ^ i) q).2, r) =
      stateRev side
        (fun f k => twistNumbers (cornerPerm hs hb) x q m h a f k +
          twistNumbers (cornerPerm hs hb) x q m h a f (k + 1))
        (((cornerPerm hs hb ^ j) q).1, ((cornerPerm hs hb ^ j) q).2, s)) : i = j ∧ r = s := by
  simp only [stateRev, Prod.mk.injEq] at heq
  obtain ⟨e1, e2, e3⟩ := heq
  have h1 : partner side ((cornerPerm hs hb ^ i) q).1 ((cornerPerm hs hb ^ i) q).2 =
      partner side ((cornerPerm hs hb ^ j) q).1 ((cornerPerm hs hb ^ j) q).2 := Prod.ext e1 e2
  have h2 : (cornerPerm hs hb ^ i) q = (cornerPerm hs hb ^ j) q :=
    (partner_partner hs hb _ _).symm.trans
      ((congrArg (fun p : F × Fin 3 => partner side p.1 p.2) h1).trans (partner_partner hs hb _ _))
  obtain rfl := hrun.eq_of_pow_eq hi hj h2
  have h3 := hrun.twistNumbers_add_pow hs hb hi
  exact ⟨rfl, by omega⟩

include hrun in
/-- The states of the turns of the pieces which start on the loop are not states of the turns
of the pieces which end on it. -/
theorem IsTwistRun.stateRev_pow_ne {i j r s : ℕ} (hi : i ≤ m) (hj : j ≤ m)
    (hr : r < x h (a + 1)) (hs' : s < x h (a + 1)) :
    stateRev side
        (fun f k => twistNumbers (cornerPerm hs hb) x q m h a f k +
          twistNumbers (cornerPerm hs hb) x q m h a f (k + 1))
        (((cornerPerm hs hb ^ i) q).1, ((cornerPerm hs hb ^ i) q).2, r) ≠
      (((cornerPerm hs hb ^ j) q).1, ((cornerPerm hs hb ^ j) q).2, s) := by
  intro heq
  simp only [stateRev, Prod.mk.injEq] at heq
  obtain ⟨e1, e2, e3⟩ := heq
  have h1 : partner side ((cornerPerm hs hb ^ i) q).1 ((cornerPerm hs hb ^ i) q).2 =
      (cornerPerm hs hb ^ j) q := Prod.ext e1 e2
  have h3 := hrun.twistNumbers_add_pow hs hb hi
  rw [h1, twistShift_pow hj] at h3
  omega

include hrun in
/-- The later states of the pieces of a piece: the piece starts on the loop, or ends on it
after an arc around the corner `a + 1` of `h`. -/
theorem IsTwistRun.twistChain_succ {P : F × Fin 3 × ℕ}
    (hP : P.2.2 < x P.1 P.2.1 + x P.1 (P.2.1 + 1)) {i : ℕ}
    (hi : i + 1 < twistLength x m h a P) :
    (∃ r < x h (a + 1), P = (h, a, r) ∧ i ≤ m ∧
        twistChain side (cornerPerm hs hb) x q m h a P (i + 1) = stateRev side
          (fun f k => twistNumbers (cornerPerm hs hb) x q m h a f k +
            twistNumbers (cornerPerm hs hb) x q m h a f (k + 1))
          (((cornerPerm hs hb ^ (m - i)) q).1, ((cornerPerm hs hb ^ (m - i)) q).2,
            x h (a + 1) - 1 - r)) ∨
      ∃ r < x h (a + 1), P = (h, a + 1, r) ∧ i ≤ m ∧
        twistChain side (cornerPerm hs hb) x q m h a P (i + 1) =
          (((cornerPerm hs hb ^ i) q).1, ((cornerPerm hs hb ^ i) q).2, r) := by
  obtain ⟨f, k, r⟩ := P
  by_cases h1 : (f, k) = (h, a)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    rw [twistLength_left] at hi
    have h0 := hrun.zero
    dsimp only at hP
    exact Or.inl ⟨r, by omega, rfl, by omega, twistChain_left_succ r i⟩
  · by_cases h2 : (f, k) = (h, a + 1) ∧ r < x h (a + 1)
    · obtain ⟨h3, hr⟩ := h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
      rw [twistLength_right hr] at hi
      exact Or.inr ⟨r, hr, rfl, by omega, twistChain_right_succ r i⟩
    · rw [twistLength_of_ne (P := (f, k, r)) h1 fun h3 => not_lt.1 fun h4 => h2 ⟨h3, h4⟩] at hi
      omega

include hx hrun in
/-- The states of the pieces of different pieces are different. -/
theorem IsTwistRun.eq_of_twistChain_eq {P₁ P₂ : F × Fin 3 × ℕ}
    (hP₁ : P₁.2.2 < x P₁.1 P₁.2.1 + x P₁.1 (P₁.2.1 + 1))
    (hP₂ : P₂.2.2 < x P₂.1 P₂.2.1 + x P₂.1 (P₂.2.1 + 1)) {l₁ l₂ : ℕ}
    (hl₁ : l₁ < twistLength x m h a P₁) (hl₂ : l₂ < twistLength x m h a P₂)
    (heq : twistChain side (cornerPerm hs hb) x q m h a P₁ l₁ =
      twistChain side (cornerPerm hs hb) x q m h a P₂ l₂) : P₁ = P₂ ∧ l₁ = l₂ := by
  rcases l₁ with _ | i₁ <;> rcases l₂ with _ | i₂
  · rw [twistChain_zero, twistChain_zero] at heq
    exact ⟨twistState_injective _ _ _ _ _ _ heq, rfl⟩
  · rw [twistChain_zero] at heq
    rcases hrun.twistChain_succ hs hb (side := side) hP₂ hl₂ with
      ⟨r, hr, -, hi, e⟩ | ⟨r, hr, -, hi, e⟩
    · rw [e] at heq
      exact absurd heq (hrun.twistState_ne_stateRev hs hb hx hP₁ (Nat.sub_le m i₂) (by omega))
    · rw [e] at heq
      exact absurd heq (twistState_ne_pow P₁ hi hr)
  · rw [twistChain_zero] at heq
    rcases hrun.twistChain_succ hs hb (side := side) hP₁ hl₁ with
      ⟨r, hr, -, hi, e⟩ | ⟨r, hr, -, hi, e⟩
    · rw [e] at heq
      exact absurd heq.symm
        (hrun.twistState_ne_stateRev hs hb hx hP₂ (Nat.sub_le m i₁) (by omega))
    · rw [e] at heq
      exact absurd heq.symm (twistState_ne_pow P₂ hi hr)
  · rcases hrun.twistChain_succ hs hb (side := side) hP₁ hl₁ with
      ⟨r₁, hr₁, rfl, hi₁, e₁⟩ | ⟨r₁, hr₁, rfl, hi₁, e₁⟩ <;>
    rcases hrun.twistChain_succ hs hb (side := side) hP₂ hl₂ with
      ⟨r₂, hr₂, rfl, hi₂, e₂⟩ | ⟨r₂, hr₂, rfl, hi₂, e₂⟩
    · rw [e₁, e₂] at heq
      obtain ⟨h1, h2⟩ := hrun.eq_of_stateRev_pow_eq hs hb (Nat.sub_le m i₁) (Nat.sub_le m i₂)
        (by omega) (by omega) heq
      obtain rfl : i₁ = i₂ := by omega
      obtain rfl : r₁ = r₂ := by omega
      exact ⟨rfl, rfl⟩
    · rw [e₁, e₂] at heq
      exact absurd heq (hrun.stateRev_pow_ne hs hb (Nat.sub_le m i₁) hi₂ (by omega) hr₂)
    · rw [e₁, e₂] at heq
      exact absurd heq.symm (hrun.stateRev_pow_ne hs hb (Nat.sub_le m i₂) hi₁ (by omega) hr₁)
    · rw [e₁, e₂] at heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨e1, e2, rfl⟩ := heq
      obtain rfl := hrun.eq_of_pow_eq hi₁ hi₂ (Prod.ext e1 e2)
      exact ⟨rfl, rfl⟩

end Surface

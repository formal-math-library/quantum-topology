import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Pull

/-!
# Positions under words of exchanges

A word of exchanges permutes positions. Words that permute positions alike differ by moves: each is
carried by moves to a word that first brings one chosen letter to the front and then permutes the
rest.

## Main results

* `SwapMove.position_eq`: a move does not change how positions are permuted.
* `SwapMove.nonempty_of_position_eq`: parallel words that permute positions alike differ by moves.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open Function

universe o

variable {O : Type o}

namespace SwapWord

/-- The position in the target of the letter at a position of the source. -/
def position : ∀ {L L' : List O}, SwapWord L L' → ℕ → ℕ
  | _, _, .id _ => _root_.id
  | _, _, .swap _ _ _ => Equiv.swap 0 1
  | _, _, .comp e e' => position e' ∘ position e
  | _, _, .lift _ e => fun
    | 0 => 0
    | n + 1 => position e n + 1

theorem position_bijective : ∀ {L L' : List O} (e : SwapWord L L'), Bijective e.position
  | _, _, .id _ => bijective_id
  | _, _, .swap _ _ _ => Equiv.bijective _
  | _, _, .comp e e' => (position_bijective e').comp (position_bijective e)
  | _, _, .lift _ e => by
    refine ⟨fun i j h => ?_, fun n => ?_⟩
    · match i, j with
      | 0, 0 => rfl
      | 0, j + 1 => simp [position] at h
      | i + 1, 0 => simp [position] at h
      | i + 1, j + 1 =>
        simp only [position, Nat.add_right_cancel_iff] at h
        rw [(position_bijective e).1 h]
    · match n with
      | 0 => exact ⟨0, rfl⟩
      | n + 1 =>
        obtain ⟨i, rfl⟩ := (position_bijective e).2 n
        exact ⟨i + 1, rfl⟩

/-- The position of a pick. -/
def Pick.index {x : O} : ∀ {L R : List O}, Pick x L R → ℕ
  | _, _, .head _ => 0
  | _, _, .tail _ P => P.index + 1

/-- A pick is determined by its position. -/
theorem Pick.eq_of_index_eq {x : O} : ∀ {L R R' : List O} (P : Pick x L R) (P' : Pick x L R'),
    P.index = P'.index → R = R' ∧ HEq P P'
  | _, _, _, .head _, .head _, _ => ⟨rfl, HEq.rfl⟩
  | _, _, _, .head _, .tail _ _, h => by simp [Pick.index] at h
  | _, _, _, .tail _ _, .head _, h => by simp [Pick.index] at h
  | _, _, _, .tail _ P, .tail _ P', h => by
    simp only [Pick.index, Nat.add_right_cancel_iff] at h
    obtain ⟨rfl, h⟩ := Pick.eq_of_index_eq P P' h
    obtain rfl := eq_of_heq h
    exact ⟨rfl, HEq.rfl⟩

/-- The word bringing the picked letter to the front. -/
def Pick.bring {x : O} : ∀ {L R : List O}, Pick x L R → SwapWord L (x :: R)
  | _, _, .head L => .id _
  | _, _, .tail y (L' := R) P => .comp (.lift y (Pick.bring P)) (.swap y x R)

theorem Pick.position_bring {x : O} : ∀ {L R : List O} (P : Pick x L R),
    P.bring.position P.index = 0
  | _, _, .head _ => rfl
  | _, _, .tail _ P => by simp [Pick.bring, Pick.index, position, Pick.position_bring P]

end SwapWord

/-- A move does not change how positions are permuted. -/
theorem SwapMove.position_eq : ∀ {L L' : List O} {p q : SwapWord L L'}, SwapMove p q →
    p.position = q.position
  | _, _, _, _, .involution _ _ _ => by
    funext n
    simp [SwapWord.position]
  | _, _, _, _, .slide _ _ _ => by
    funext n
    match n with
    | 0 => simp [SwapWord.position]
    | 1 => simp [SwapWord.position]
    | n + 2 => simp [SwapWord.position, Equiv.swap_apply_def]
  | _, _, _, _, .braid _ _ _ _ => by
    funext n
    match n with
    | 0 => simp [SwapWord.position, Equiv.swap_apply_def]
    | 1 => simp [SwapWord.position, Equiv.swap_apply_def]
    | 2 => simp [SwapWord.position, Equiv.swap_apply_def]
    | n + 3 => simp [SwapWord.position, Equiv.swap_apply_def]
  | _, _, _, _, .assoc _ _ _ => rfl
  | _, _, _, _, .leftUnit _ => rfl
  | _, _, _, _, .rightUnit _ => rfl
  | _, _, _, _, .liftComp _ _ _ => by
    funext n
    cases n <;> rfl
  | _, _, _, _, .liftId _ _ => by
    funext n
    cases n <;> rfl
  | _, _, _, _, .refl _ => rfl
  | _, _, _, _, .symm m => (SwapMove.position_eq m).symm
  | _, _, _, _, .trans m n => (SwapMove.position_eq m).trans (SwapMove.position_eq n)
  | _, _, _, _, .whiskerLeft _ m => congrArg (· ∘ _) (SwapMove.position_eq m)
  | _, _, _, _, .whiskerRight m _ => congrArg (_ ∘ ·) (SwapMove.position_eq m)
  | _, _, _, _, .lift _ m => by
    funext n
    cases n with
    | zero => rfl
    | succ n => exact congrArg (· + 1) (congrFun (SwapMove.position_eq m) n)

namespace SwapWord

/-- Every word is carried by moves to one that first brings the letter sent to a chosen position
to the front. -/
theorem exists_move_bring : ∀ {L L₂ : List O} (e : SwapWord L L₂) {x : O} {R₂ : List O}
    (P : Pick x L₂ R₂), ∃ (R : List O) (Q : Pick x L R) (r : SwapWord R R₂),
      Nonempty (SwapMove (.comp e P.bring) (.comp Q.bring (.lift x r)))
  | _, _, .id _, _, _, P =>
    ⟨_, P, .id _, ⟨.trans (.leftUnit _) (.trans (.symm (.rightUnit _))
      (.whiskerLeft _ (.symm (.liftId _ _))))⟩⟩
  | _, _, .comp e e', _, _, P => by
    obtain ⟨_, Q', r', ⟨m'⟩⟩ := exists_move_bring e' P
    obtain ⟨_, Q, r, ⟨m⟩⟩ := exists_move_bring e Q'
    exact ⟨_, Q, .comp r r', ⟨.trans (.assoc _ _ _) (.trans (.whiskerLeft _ m')
      (.trans (.symm (.assoc _ _ _)) (.trans (.whiskerRight m _) (.trans (.assoc _ _ _)
        (.whiskerLeft _ (.liftComp _ _ _))))))⟩⟩
  | _, _, .lift a e, _, _, .head _ =>
    ⟨_, .head _, e, ⟨.trans (.rightUnit _) (.symm (.leftUnit _))⟩⟩
  | _, _, .lift a e, x, _, .tail _ P => by
    obtain ⟨_, Q, r, ⟨m⟩⟩ := exists_move_bring e P
    exact ⟨_, .tail a Q, .lift a r, ⟨.trans (.symm (.assoc _ _ _))
      (.trans (.whiskerRight (.trans (.liftComp _ _ _) (.trans (.lift a m)
        (.symm (.liftComp _ _ _)))) _)
      (.trans (.assoc _ _ _) (.trans (.whiskerLeft _ (.symm (.slide a x r)))
        (.symm (.assoc _ _ _)))))⟩⟩
  | _, _, .swap a b L, _, _, .head _ =>
    ⟨_, .tail a (.head L), .id _, ⟨.trans (.rightUnit _)
      (.trans (.trans (.symm (.leftUnit _)) (.whiskerRight (.symm (.liftId _ _)) _))
        (.trans (.symm (.rightUnit _)) (.whiskerLeft _ (.symm (.liftId _ _)))))⟩⟩
  | _, _, .swap a b L, _, _, .tail _ (.head _) =>
    ⟨_, .head _, .id _, ⟨.trans (.whiskerLeft _ (.whiskerRight (.liftId _ _) _))
      (.trans (.whiskerLeft _ (.leftUnit _)) (.trans (.involution a b L)
        (.trans (.symm (.leftUnit _)) (.whiskerLeft _ (.symm (.liftId _ _))))))⟩⟩
  | _, _, .swap a b _, x, _, .tail _ (.tail _ (L' := R) P) =>
    ⟨_, .tail a (.tail b P), .swap a b R, ⟨.trans
      (.whiskerLeft _ (.trans (.whiskerRight (.symm (.liftComp _ _ _)) _) (.assoc _ _ _)))
      (.trans (.symm (.assoc _ _ _)) (.trans (.whiskerRight (.slide a b P.bring) _)
        (.trans (.assoc _ _ _) (.trans (.whiskerLeft _ (.braid a b x R))
          (.trans (.symm (.assoc _ _ _)) (.trans (.whiskerRight (.liftComp _ _ _) _)
            (.symm (.assoc _ _ _))))))))⟩⟩

theorem exists_move_id : ∀ {L L' : List O} (e : SwapWord L L'), L' = [] →
    ∃ h : L' = L, Nonempty (SwapMove e (h ▸ .id L'))
  | _, _, .id _, _ => ⟨rfl, ⟨.refl _⟩⟩
  | _, _, .swap _ _ _, h => nomatch h
  | _, _, .lift _ _, h => nomatch h
  | _, _, .comp e e', h => by
    obtain ⟨h', ⟨m'⟩⟩ := exists_move_id e' h
    obtain ⟨h'', ⟨m⟩⟩ := exists_move_id e (h' ▸ h)
    subst h'
    subst h''
    exact ⟨rfl, ⟨.trans (.whiskerRight m _) (.trans (.leftUnit _) m')⟩⟩

end SwapWord

/-- Parallel words that permute positions alike differ by moves. -/
theorem SwapMove.nonempty_of_position_eq : ∀ {L' L : List O} {p q : SwapWord L L'},
    p.position = q.position → Nonempty (SwapMove p q)
  | [], _, p, q, _ => by
    obtain ⟨rfl, ⟨m⟩⟩ := p.exists_move_id rfl
    obtain ⟨_, ⟨m'⟩⟩ := q.exists_move_id rfl
    exact ⟨m.trans m'.symm⟩
  | z :: T, _, p, q, h => by
    obtain ⟨R, Q, r, ⟨m⟩⟩ := SwapWord.exists_move_bring p (.head (x := z) T)
    obtain ⟨R', Q', r', ⟨m'⟩⟩ := SwapWord.exists_move_bring q (.head (x := z) T)
    have hp : p.position = (SwapWord.comp Q.bring (.lift z r)).position :=
      (SwapMove.rightUnit p).symm.trans m |>.position_eq
    have hq : q.position = (SwapWord.comp Q'.bring (.lift z r')).position :=
      (SwapMove.rightUnit q).symm.trans m' |>.position_eq
    have hi : Q.index = Q'.index := by
      apply p.position_bijective.1
      rw [congrFun hp Q.index, h, congrFun hq Q'.index]
      simp [SwapWord.position, SwapWord.Pick.position_bring]
    obtain ⟨rfl, hQ⟩ := SwapWord.Pick.eq_of_index_eq Q Q' hi
    obtain rfl := eq_of_heq hQ
    have hr : r.position = r'.position := by
      have := Q.bring.position_bijective.2.injective_comp_right
        (show (SwapWord.lift z r).position ∘ Q.bring.position =
          (SwapWord.lift z r').position ∘ Q.bring.position from hp.symm.trans (h.trans hq))
      funext n
      simpa [SwapWord.position] using congrFun this (n + 1)
    obtain ⟨n⟩ := SwapMove.nonempty_of_position_eq hr
    exact ⟨(SwapMove.rightUnit p).symm.trans (m.trans
      ((SwapMove.whiskerLeft _ (.lift z n)).trans (m'.symm.trans (.rightUnit q))))⟩

end Canon.SymmetricMonoidalBicategoryData

/-
The growth of B2 webs of single strands and crossings from matchings.
-/
import Canon.Lemmas.Skein.Spider.B2.Chords
import Canon.Lemmas.Skein.Spider.B2.LocalMoves

/-!
# Grown webs

A coloured matching is reduced by removing a chord between neighbours or by uncrossing two chords
at neighbours; undoing the reductions gives a list of cups and crossings.  Two reductions meet
again after further ones, so the list can end with any reduction of the matching and is unique up
to isotopy.

* `Skein.B2.Peel`: one reduction with its slices.
* `Skein.B2.Built`: the grown webs of a matching.
* `Skein.B2.Built.exists_iso_of_peel`: a grown web ends with any reduction.
* `Skein.B2.Built.iso`: uniqueness.
-/

namespace Skein.B2

open PlanarWebSignature Strand

/-- One reduction of a coloured matching at the position `k`, with the slices that undo it. -/
inductive Peel (w : List Strand) (f : ℕ → ℕ) (k : ℕ) : List Strand → (ℕ → ℕ) → Slices → Prop
  /-- A chord between neighbours. -/
  | cup {c : Strand} : f k = k + 1 → w[k]? = some c →
      Peel w f k (delWord k w) (del k f) [(k, .cup c)]
  /-- Two chords that cross at neighbours. -/
  | cross : Crosses f k (k + 1) → Peel w f k w (conjFlip k f) (crossOp k)

/-- The grown webs of a coloured matching. -/
inductive Built : List Strand → (ℕ → ℕ) → Slices → Prop
  /-- The empty web. -/
  | nil : Built [] id []
  /-- A reduction undone. -/
  | step {w w₁ : List Strand} {f f₁ : ℕ → ℕ} {k : ℕ} {q l : Slices} :
      Good w f → Peel w f k w₁ f₁ q → Built w₁ f₁ l → Built w f (l ++ q)

/-- A list on a part of a word. -/
theorem runs_part {u v a a' : List Strand} {o : Slices} {k : ℕ}
    (h : run (S := extendedSignature) a o = some a') (hk : u.length = k) :
    run (S := extendedSignature) (u ++ a ++ v) (shift k o) = some (u ++ a' ++ v) :=
  hk ▸ runs_shift h u v

/-- A crossing on two single strands. -/
theorem runs_crossOp :
    run (S := extendedSignature) [single, single] (crossOp 0) = some [single, single] := by decide

/-- A merge of two single strands. -/
theorem runs_mergeOp :
    run (S := extendedSignature) [single, single] (mergeOp 0) = some [double] := by decide

/-- A cup. -/
theorem runs_cup (c : Strand) :
    run (S := extendedSignature) [] [(0, .cup c)] = some [c, c] := by cases c <;> decide

namespace Peel

variable {w w₁ : List Strand} {f f₁ : ℕ → ℕ} {k : ℕ} {q : Slices}

/-- The reduced matching is one. -/
theorem good (h : Peel w f k w₁ f₁ q) (hg : Good w f) : Good w₁ f₁ := by
  cases h with
  | cup hk _ => exact hg.del hk
  | cross hc => exact hg.conjFlip hc

/-- The two letters of a reduction. -/
theorem exists_pair (h : Peel w f k w₁ f₁ q) (hg : Good w f) :
    ∃ u v : List Strand, ∃ a : List Strand, ∃ c q₀, u.length = k ∧ w = u ++ [c, c] ++ v ∧
      w₁ = u ++ a ++ v ∧ run (S := extendedSignature) a q₀ = some [c, c] ∧ q = shift k q₀ ∧
      ((a = [] ∧ q₀ = [(0, .cup c)]) ∨ (a = [c, c] ∧ c = single ∧ q₀ = crossOp 0)) := by
  cases h with
  | @cup c hk hc =>
    have hn := hg.succ_lt hk
    have hc' : w[k + 1]? = some c := hk ▸ hg.getElem?_apply hc
    exact ⟨w.take k, w.drop (k + 2), [], c, _, by simp; omega, eq_take_append_pair hc hc',
      by simp [delWord], runs_cup c, by simp [shift], .inl ⟨rfl, rfl⟩⟩
  | cross hc =>
    have hn := (hg.matching.lt_of_crosses hc).2
    obtain ⟨hs, hs'⟩ := hg.single_of_crosses hc
    exact ⟨w.take k, w.drop (k + 2), [single, single], single, _, by simp; omega,
      eq_take_append_pair hs hs', eq_take_append_pair hs hs', runs_crossOp,
      by simp [shift_joinOp], .inr ⟨rfl, rfl, rfl⟩⟩

/-- The slices of a reduction fit. -/
theorem runs_eq (h : Peel w f k w₁ f₁ q) (hg : Good w f) :
    run (S := extendedSignature) w₁ q = some w := by
  obtain ⟨u, v, a, c, q₀, hu, rfl, rfl, hr, rfl, -⟩ := h.exists_pair hg
  exact runs_part hr hu

end Peel

/-- A grown web belongs to a coloured matching. -/
theorem Built.good {w : List Strand} {f : ℕ → ℕ} {l : Slices} (h : Built w f l) : Good w f := by
  cases h with
  | nil => exact good_nil
  | step hg _ _ => exact hg

/-- A grown web ends at its word. -/
theorem Built.runs_eq {w : List Strand} {f : ℕ → ℕ} {l : Slices} (h : Built w f l) :
    run (S := extendedSignature) [] l = some w := by
  induction h with
  | nil => rfl
  | step hg hp _ ih => rw [runs_append (S := extendedSignature), ih]; exact hp.runs_eq hg

/-- Two reductions meet after further ones. -/
def Joins (A B : List Strand) (f g : ℕ → ℕ) (q r : Slices) : Prop :=
  ∃ w₀ f₀ i j q₀ r₀, Peel A f i w₀ f₀ q₀ ∧ Peel B g j w₀ f₀ r₀ ∧
    SliceIso (S := extendedSignature) w₀ (q₀ ++ q) (r₀ ++ r) ∧ (q₀ ++ q).length = (r₀ ++ r).length

/-- Meeting is symmetric. -/
theorem Joins.symm {A B : List Strand} {f g : ℕ → ℕ} {q r : Slices} (h : Joins A B f g q r) :
    Joins B A g f r q := by
  obtain ⟨w₀, f₀, i, j, q₀, r₀, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨w₀, f₀, j, i, r₀, q₀, h₂, h₁, h₃.symm, h₄.symm⟩

variable {w : List Strand} {f : ℕ → ℕ}

/-- A word is cut at two pairs of letters. -/
theorem exists_cut {i j : ℕ} {c d : Strand} (hij : i + 2 ≤ j) (hc : w[i]? = some c)
    (hc' : w[i + 1]? = some c) (hd : w[j]? = some d) (hd' : w[j + 1]? = some d) :
    ∃ u m v : List Strand, u.length = i ∧ i + 2 + m.length = j ∧
      w = u ++ [c, c] ++ m ++ [d, d] ++ v := by
  obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.1 hd'
  refine ⟨w.take i, (w.take j).drop (i + 2), w.drop (j + 2), by simp; omega, by simp; omega, ?_⟩
  have h₁ : (w.take j)[i]? = some c := by rwa [List.getElem?_take_of_lt (by omega)]
  have h₂ : (w.take j)[i + 1]? = some c := by rwa [List.getElem?_take_of_lt (by omega)]
  conv_lhs => rw [eq_take_append_pair hd hd', eq_take_append_pair h₁ h₂, List.take_take,
    Nat.min_eq_left (by omega)]

/-- Two distant pairs of letters: the words without either and without both. -/
theorem delWord_cut (u m v : List Strand) (c d : Strand) :
    delWord u.length (u ++ [c, c] ++ m ++ [d, d] ++ v) = u ++ m ++ [d, d] ++ v ∧
      delWord (u.length + 2 + m.length) (u ++ [c, c] ++ m ++ [d, d] ++ v) = u ++ [c, c] ++ m ++ v ∧
      delWord (u.length + m.length) (u ++ m ++ [d, d] ++ v) = u ++ m ++ v ∧
      delWord u.length (u ++ [c, c] ++ m ++ v) = u ++ m ++ v :=
  ⟨by simpa using delWord_append u (m ++ [d, d] ++ v) c c,
    by simpa [Nat.add_assoc, Nat.add_comm 2] using delWord_append (u ++ [c, c] ++ m) v d d,
    by simpa using delWord_append (u ++ m) v d d,
    by simpa using delWord_append u (m ++ v) c c⟩

/-- Distant reductions meet. -/
theorem Peel.join_apart {i j : ℕ} {A B : List Strand} {fA fB : ℕ → ℕ} {q r : Slices}
    (hg : Good w f) (hA : Peel w f i A fA q) (hB : Peel w f j B fB r) (hij : i + 2 ≤ j)
    (hne : ¬(f i = j ∧ f (i + 1) = j + 1)) : Joins A B fA fB q r := by
  have hm := hg.matching
  cases hA with
  | @cup c hk hc =>
    have hn := hg.succ_lt hk
    have hc₁ : w[i + 1]? = some c := hk ▸ hg.getElem?_apply hc
    cases hB with
    | @cup d hk' hd =>
      obtain ⟨u, m, v, rfl, hj, rfl⟩ := exists_cut hij hc hc₁ hd (hk' ▸ hg.getElem?_apply hd)
      subst hj
      obtain ⟨e₁, e₂, e₃, e₄⟩ := delWord_cut u m v c d
      rw [e₁, e₂]
      have l₁ : lift u.length (u.length + m.length) = u.length + 2 + m.length := by
        unfold lift; split_ifs <;> omega
      have l₂ : lift u.length (u.length + m.length + 1) = u.length + 2 + m.length + 1 := by
        unfold lift; split_ifs <;> omega
      have l₃ : lift (u.length + 2 + m.length) u.length = u.length := by
        unfold lift; split_ifs <;> omega
      have e : del (u.length + m.length) (del u.length f) =
          del u.length (del (u.length + 2 + m.length) f) := by
        funext x
        simp only [del]
        rw [show lift (u.length + 2 + m.length) (lift u.length x) =
          lift u.length (lift (u.length + m.length) x) by unfold lift; split_ifs <;> omega]
        generalize f (lift u.length (lift (u.length + m.length) x)) = y
        unfold sink; split_ifs <;> omega
      refine ⟨u ++ m ++ v, del (u.length + m.length) (del u.length f), u.length + m.length,
        u.length, [(u.length + m.length, .cup d)], [(u.length, .cup c)], ?_, ?_, ?_, rfl⟩
      · conv in u ++ m ++ v => rw [← e₃]
        refine Peel.cup ?_ ?_
        · rw [del, l₁, hk', ← l₂, sink_lift]
        · rw [← e₁, getElem?_delWord (by simp), l₁, hd]
      · conv in u ++ m ++ v => rw [← e₄]
        rw [e]
        refine Peel.cup ?_ ?_
        · rw [del, l₃, hk, sink, if_pos (by omega)]
        · rw [← e₂, getElem?_delWord (by simp; omega), l₃, hc]
      · simpa [shift, Nat.add_assoc] using
          (SliceIso.exchange_apart u m v (runs_cup c) (runs_cup d)).symm
    | cross hc' =>
      obtain ⟨hd, hd'⟩ := hg.single_of_crosses hc'
      obtain ⟨u, m, v, rfl, hj, rfl⟩ := exists_cut hij hc hc₁ hd hd'
      subst hj
      obtain ⟨e₁, -, -, -⟩ := delWord_cut u m v c single
      rw [e₁]
      have l₁ : lift u.length (u.length + m.length) = u.length + 2 + m.length := by
        unfold lift; split_ifs <;> omega
      have l₂ : lift u.length (u.length + m.length + 1) = u.length + 2 + m.length + 1 := by
        unfold lift; split_ifs <;> omega
      have e : conjFlip (u.length + m.length) (del u.length f) =
          del u.length (conjFlip (u.length + 2 + m.length) f) := by
        funext x
        simp only [del, conjFlip]
        rw [show flip (u.length + 2 + m.length) (lift u.length x) =
          lift u.length (flip (u.length + m.length) x) by unfold flip lift; split_ifs <;> omega]
        have h₁ := hm.apply_lift_ne hk (flip (u.length + m.length) x)
        revert h₁
        generalize f (lift u.length (flip (u.length + m.length) x)) = y
        intro h₁
        unfold sink flip; split_ifs <;> omega
      refine ⟨u ++ m ++ [single, single] ++ v, conjFlip (u.length + m.length) (del u.length f),
        u.length + m.length, u.length, crossOp (u.length + m.length), [(u.length, .cup c)],
        Peel.cross ((hm.crosses_del hk _ _).2 (by rw [l₁, l₂]; exact hc')), ?_, ?_, rfl⟩
      · rw [e]
        conv in u ++ m ++ [single, single] ++ v => rw [← e₁]
        refine Peel.cup ?_ hc
        simp only [conjFlip]
        rw [show flip (u.length + 2 + m.length) u.length = u.length by
          unfold flip; split_ifs <;> omega, hk]
        unfold flip; split_ifs <;> omega
      · simpa [shift, joinOp, Nat.add_assoc] using
          (SliceIso.exchange_apart u m v (runs_cup c) runs_crossOp).symm
  | cross hc =>
    obtain ⟨hs, hs'⟩ := hg.single_of_crosses hc
    have hn := (hm.lt_of_crosses hc).2
    cases hB with
    | @cup d hk' hd =>
      obtain ⟨u, m, v, rfl, hj, rfl⟩ := exists_cut hij hs hs' hd (hk' ▸ hg.getElem?_apply hd)
      subst hj
      obtain ⟨-, e₂, -, -⟩ := delWord_cut u m v single d
      rw [e₂]
      have e : del (u.length + 2 + m.length) (conjFlip u.length f) =
          conjFlip u.length (del (u.length + 2 + m.length) f) := by
        funext x
        simp only [del, conjFlip]
        rw [show flip u.length (lift (u.length + 2 + m.length) x) =
          lift (u.length + 2 + m.length) (flip u.length x) by
            unfold flip lift; split_ifs <;> omega]
        have h₁ := hm.apply_lift_ne hk' (flip u.length x)
        revert h₁
        generalize f (lift (u.length + 2 + m.length) (flip u.length x)) = y
        intro h₁
        unfold sink flip; split_ifs <;> omega
      refine ⟨u ++ [single, single] ++ m ++ v,
        del (u.length + 2 + m.length) (conjFlip u.length f), u.length + 2 + m.length, u.length,
        [(u.length + 2 + m.length, .cup d)], crossOp u.length, ?_, ?_, ?_, rfl⟩
      · conv in u ++ [single, single] ++ m ++ v => rw [← e₂]
        refine Peel.cup ?_ hd
        simp only [conjFlip]
        rw [show flip u.length (u.length + 2 + m.length) = u.length + 2 + m.length by
          unfold flip; split_ifs <;> omega, hk']
        unfold flip; split_ifs <;> omega
      · rw [e]
        refine Peel.cross ((hm.crosses_del hk' u.length (u.length + 1)).2 ?_)
        rw [lift, if_pos (by omega), lift, if_pos (by omega)]
        exact hc
      · simpa [shift, joinOp, Nat.add_assoc] using
          (SliceIso.exchange_apart u m v runs_crossOp (runs_cup d)).symm
    | cross hc' =>
      obtain ⟨hd, hd'⟩ := hg.single_of_crosses hc'
      obtain ⟨u, m, v, rfl, hj, rfl⟩ := exists_cut hij hs hs' hd hd'
      subst hj
      generalize hp : u.length + 2 + m.length = p at *
      have hno : ¬((f u.length = p ∧ f (u.length + 1) = p + 1) ∨
          (f u.length = p + 1 ∧ f (u.length + 1) = p)) := by
        rintro (h | ⟨a, b⟩)
        · exact hne h
        · simp only [Crosses, Inside, a, b] at hc
          omega
      have e : conjFlip p (conjFlip u.length f) = conjFlip u.length (conjFlip p f) := by
        funext x
        simp only [conjFlip]
        rw [show flip p (flip u.length x) = flip u.length (flip p x) by
            unfold flip; split_ifs <;> omega]
        generalize f (flip u.length (flip p x)) = y
        unfold flip; split_ifs <;> omega
      have h₁ : Crosses (conjFlip u.length f) p (p + 1) := by
        have h := crosses_conjFlip (f := f) (k := u.length) (x := p) (y := p + 1) ?_ ?_
        · rwa [show flip u.length p = p by unfold flip; split_ifs <;> omega,
            show flip u.length (p + 1) = p + 1 by unfold flip; split_ifs <;> omega,
            iff_true_intro hc', iff_true] at h
        all_goals
          rintro ⟨a | a, b | b⟩ <;> try omega
          refine hno ?_
          have ha := congrArg f a
          have hb := congrArg f b
          rw [hm.invol] at ha hb
          omega
      have h₂ : Crosses (conjFlip p f) u.length (u.length + 1) := by
        have h := crosses_conjFlip (f := f) (k := p) (x := u.length) (y := u.length + 1) ?_ ?_
        · rwa [show flip p u.length = u.length by unfold flip; split_ifs <;> omega,
            show flip p (u.length + 1) = u.length + 1 by unfold flip; split_ifs <;> omega,
            iff_true_intro hc, iff_true] at h
        all_goals
          rintro ⟨a | a, b | b⟩ <;> omega
      refine ⟨u ++ [single, single] ++ m ++ [single, single] ++ v,
        conjFlip p (conjFlip u.length f), p, u.length, crossOp p, crossOp u.length,
        Peel.cross h₁, e ▸ Peel.cross h₂, ?_, rfl⟩
      subst hp
      simpa [shift, joinOp, Nat.add_assoc] using
        (SliceIso.exchange_apart u m v runs_crossOp runs_crossOp).symm

/-- Reductions at neighbours are two crossings of the chord around them. -/
theorem Peel.join_succ {i : ℕ} {A B : List Strand} {fA fB : ℕ → ℕ} {q r : Slices}
    (hg : Good w f) (hA : Peel w f i A fA q) (hB : Peel w f (i + 1) B fB r) :
    Joins A B fA fB q r := by
  have hm := hg.matching
  cases hA with
  | cup hk _ =>
    cases hB with
    | cup hk' _ => have := hm.invol i; rw [hk, hk'] at this; omega
    | cross hc => exact absurd hc (hm.not_crosses_short hk _).2.1
  | cross hc =>
    cases hB with
    | cup hk' _ => exact absurd hc (hm.not_crosses_short hk' _).2.2.1
    | cross hc' =>
      obtain ⟨hs, hs₁⟩ := hg.single_of_crosses hc
      obtain ⟨-, hs₂⟩ := hg.single_of_crosses hc'
      have hk := hg.eq_of_crosses_crosses hc hc'
      have hk₂ : f (i + 2) = i := by rw [← hk, hm.invol]
      have hA₁ : conjFlip i f (i + 1) = i + 2 := by
        simp only [conjFlip, flip, Nat.succ_ne_self, reduceIte, hk]
        split_ifs <;> omega
      have hB₁ : conjFlip (i + 1) f i = i + 1 := by
        simp only [conjFlip, flip, show i ≠ i + 1 by omega, show i ≠ i + 1 + 1 by omega,
          reduceIte, hk]
        split_ifs <;> omega
      have hn : i + 2 < w.length := (List.getElem?_eq_some_iff.1 hs₂).1
      obtain ⟨u, v, rfl, rfl⟩ :
          ∃ u v, u.length = i ∧ w = u ++ [single, single, single] ++ v := by
        refine ⟨w.take i, w.drop (i + 3), by simp; omega, ?_⟩
        conv_lhs => rw [eq_take_append_pair hs₁ hs₂, List.take_add_one, hs]
        simp
      have ew : delWord (u.length + 1) (u ++ [single, single, single] ++ v) =
          u ++ [single] ++ v := by
        simpa using delWord_append (u ++ [single]) v single single
      have ew' : delWord u.length (u ++ [single, single, single] ++ v) = u ++ [single] ++ v := by
        simpa using delWord_append u ([single] ++ v) single single
      have hf : del (u.length + 1) (conjFlip u.length f) =
          del u.length (conjFlip (u.length + 1) f) := by
        funext x
        simp only [del, conjFlip]
        rw [show flip (u.length + 1) (lift u.length x) =
          flip u.length (lift (u.length + 1) x) by unfold flip lift; split_ifs <;> omega]
        have hne : f (flip u.length (lift (u.length + 1) x)) ≠ u.length ∧
            f (flip u.length (lift (u.length + 1) x)) ≠ u.length + 2 := by
          constructor <;> intro e
          · have := hm.injective (e.trans hk₂.symm)
            revert this; unfold flip lift; split_ifs <;> omega
          · have := hm.injective (e.trans hk.symm)
            revert this; unfold flip lift; split_ifs <;> omega
        revert hne
        generalize f (flip u.length (lift (u.length + 1) x)) = y
        intro hne
        unfold flip sink; split_ifs <;> omega
      refine ⟨u ++ [single] ++ v, del (u.length + 1) (conjFlip u.length f), u.length + 1,
        u.length, [(u.length + 1, .cup single)], [(u.length, .cup single)], ?_, ?_, ?_, rfl⟩
      · rw [← ew]
        exact Peel.cup hA₁ hs₁
      · rw [← ew', hf]
        exact Peel.cup hB₁ hs
      · simpa [shift, joinOp, Nat.add_assoc] using cup_cross.shift u v

/-- Further reductions between two crossings of one pair of chords, unless these are nested cups. -/
theorem Good.exists_between (hg : Good w f) {i j : ℕ} (hc : Crosses f i (i + 1))
    (hi : f i = j) (hi' : f (i + 1) = j + 1) (hij : i + 3 ≤ j) :
    ∃ k, i + 2 ≤ k ∧ k + 2 ≤ j ∧ (f k = k + 1 ∨ Crosses f k (k + 1)) := by
  have hm := hg.matching
  rcases hg.exists_step_inside (i := i) (by omega) with ⟨k, h₁, h₂, h₃⟩ | hall
  · refine ⟨k, ?_, by omega, h₃⟩
    by_contra hk
    obtain rfl : k = i + 1 := by omega
    rcases h₃ with e | e
    · omega
    · have := hg.eq_of_crosses_crosses hc e
      omega
  · have hx := hall (i + 2) (by omega) (by omega)
    obtain ⟨-, hn⟩ := hm.lt_of_crosses hx
    have hno := hg.threeFree i (i + 1) (i + 2) (by omega) (by omega) hn hc
    have := hm.invol (i + 2)
    have := hm.ne _ hn
    have : f (i + 2) ≠ i := fun e => by
      have := congrArg f e
      rw [hm.invol, hi] at this
      omega
    have : f (i + 2) ≠ i + 1 := fun e => by
      have := congrArg f e
      rw [hm.invol, hi'] at this
      omega
    have : f (i + 2) ≠ j := fun e => by have := hm.injective (e.trans hi.symm); omega
    have : f (i + 2) ≠ j + 1 := fun e => by have := hm.injective (e.trans hi'.symm); omega
    simp only [Crosses, Inside, hi, hi'] at hx hno hc
    omega

/-- Two reductions are one, meet, or uncross one pair of chords at both ends. -/
theorem Peel.join {i j : ℕ} {A B : List Strand} {fA fB : ℕ → ℕ} {q r : Slices}
    (hg : Good w f) (hA : Peel w f i A fA q) (hB : Peel w f j B fB r) (hij : i ≤ j) :
    (A = B ∧ fA = fB ∧ q = r) ∨ Joins A B fA fB q r ∨
      (i + 2 ≤ j ∧ f i = j ∧ f (i + 1) = j + 1) := by
  have hm := hg.matching
  rcases (show i = j ∨ j = i + 1 ∨ i + 2 ≤ j by omega) with rfl | rfl | h
  · refine .inl ?_
    cases hA with
    | cup hk hc =>
      cases hB with
      | cup _ hc' => exact ⟨rfl, rfl, by rw [Option.some.inj (hc.symm.trans hc')]⟩
      | cross hc' => exact absurd hc' ((hm.not_crosses_short hk _).1)
    | cross hc =>
      cases hB with
      | cup hk _ => exact absurd hc ((hm.not_crosses_short hk _).1)
      | cross => exact ⟨rfl, rfl, rfl⟩
  · exact .inr (.inl (hA.join_succ hg hB))
  · by_cases hne : f i = j ∧ f (i + 1) = j + 1
    · exact .inr (.inr ⟨h, hne⟩)
    · exact .inr (.inl (hA.join_apart hg hB h hne))

/-- A reduction exists at every step. -/
theorem Good.exists_peel (hg : Good w f) {k : ℕ} (h : f k = k + 1 ∨ Crosses f k (k + 1)) :
    ∃ w₁ f₁ q, Peel w f k w₁ f₁ q := by
  rcases h with hk | hc
  · have hn := hg.succ_lt hk
    exact ⟨_, _, _, Peel.cup hk (List.getElem?_eq_getElem (by omega : k < w.length))⟩
  · exact ⟨_, _, _, Peel.cross hc⟩

/-- Meeting directly, through a third reduction, or over two nested cups. -/
def JoinsTwin (w : List Strand) (f : ℕ → ℕ) (A : List Strand) (g : ℕ → ℕ) (q r : Slices) :
    Prop :=
  (∃ C h k p, Peel w f k C h p ∧ Joins A C g h q p ∧ Joins C A h g p r) ∨
    ∃ w₁ g₁ a w₂ g₂ b q₁ q₂, Peel A g a w₁ g₁ q₁ ∧ Peel w₁ g₁ b w₂ g₂ q₂ ∧
      SliceIso (S := extendedSignature) w₂ (q₂ ++ q₁ ++ q) (q₂ ++ q₁ ++ r)

/-- Two crossings of one pair of chords uncross to the same nested chords and meet. -/
theorem Peel.join_twin {i j : ℕ} {A B : List Strand} {fA fB : ℕ → ℕ} {q r : Slices}
    (hg : Good w f) (hA : Peel w f i A fA q) (hB : Peel w f j B fB r) (hij : i + 2 ≤ j)
    (hi : f i = j) (hi' : f (i + 1) = j + 1) :
    A = B ∧ fA = fB ∧ q.length = r.length ∧ JoinsTwin w f A fA q r := by
  have hm := hg.matching
  cases hA with
  | cup hk _ => omega
  | cross hc =>
    cases hB with
    | cup hk _ => have := hm.invol i; rw [hi, hk] at this; omega
    | cross hc' =>
      have e : conjFlip i f = conjFlip j f := by
        funext x
        have hj : f j = i := by rw [← hi, hm.invol]
        have hj' : f (j + 1) = i + 1 := by rw [← hi', hm.invol]
        by_cases h₁ : x = i ∨ x = i + 1 ∨ x = j ∨ x = j + 1
        · rcases h₁ with rfl | rfl | rfl | rfl <;>
            simp (disch := omega) [conjFlip, flip_of_ne, hi, hi', hj, hj']
        · have hx : f x ≠ i ∧ f x ≠ i + 1 ∧ f x ≠ j ∧ f x ≠ j + 1 := by
            refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
            · have := hm.injective (e.trans hj.symm); omega
            · have := hm.injective (e.trans hj'.symm); omega
            · have := hm.injective (e.trans hi.symm); omega
            · have := hm.injective (e.trans hi'.symm); omega
          rw [conjFlip, conjFlip, flip_of_ne (k := i) (x := x) (by omega) (by omega),
            flip_of_ne hx.1 hx.2.1, flip_of_ne (k := j) (x := x) (by omega) (by omega),
            flip_of_ne hx.2.2.1 hx.2.2.2]
      refine ⟨rfl, e, rfl, ?_⟩
      by_cases hj : i + 3 ≤ j
      · obtain ⟨k, h₁, h₂, h₃⟩ := hg.exists_between hc hi hi' hj
        obtain ⟨C, h, p, hp⟩ := hg.exists_peel h₃
        refine .inl ⟨C, h, k, p, hp, (Peel.cross hc).join_apart hg hp h₁ (by omega), ?_⟩
        rw [e]
        refine hp.join_apart hg (Peel.cross hc') h₂ fun hk => ?_
        have := hm.invol k
        have := hm.invol i
        rw [hk.1] at *
        rw [hi] at *
        omega
      · obtain rfl : j = i + 2 := by omega
        obtain ⟨hs, hs₁⟩ := hg.single_of_crosses hc
        obtain ⟨hs₂, hs₃⟩ := hg.single_of_crosses hc'
        obtain ⟨u, m, v, hu, hl, hw⟩ := exists_cut (by omega) hs hs₁ hs₂ hs₃
        obtain rfl : m = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hu
        rw [List.append_nil] at hw
        subst hw
        have hA₁ : conjFlip u.length f (u.length + 1) = u.length + 2 := by
          simp (disch := omega) [conjFlip, flip_of_ne, hi]
        have hA₀ : conjFlip u.length f u.length = u.length + 3 := by
          simp (disch := omega) [conjFlip, flip_of_ne, hi']
        have e₁ : delWord (u.length + 1) (u ++ [single, single] ++ [single, single] ++ v) =
            u ++ [single, single] ++ v := by
          simpa using delWord_append (u ++ [single]) ([single] ++ v) single single
        refine .inr ⟨_, _, u.length + 1, _, _, u.length, _, _, Peel.cup hA₁ hs₁,
          Peel.cup (c := single) ?_ (by rw [e₁]; simp), ?_⟩
        · rw [del, lift, if_pos (by omega), hA₀, sink, if_neg (by omega)]
          omega
        · rw [e₁, show delWord u.length (u ++ [single, single] ++ v) = u ++ v from
            delWord_append u v single single]
          simpa [shift, joinOp, Nat.add_assoc] using cup_cup_cross.shift u v

/-- Meeting is symmetric. -/
theorem JoinsTwin.symm {A : List Strand} {g : ℕ → ℕ} {q r : Slices}
    (h : JoinsTwin w f A g q r) : JoinsTwin w f A g r q := by
  rcases h with ⟨C, h, k, p, hp, j₁, j₂⟩ | ⟨w₁, g₁, a, w₂, g₂, b, q₁, q₂, p₁, p₂, e⟩
  · exact .inl ⟨C, h, k, p, hp, j₂.symm, j₁.symm⟩
  · exact .inr ⟨w₁, g₁, a, w₂, g₂, b, q₁, q₂, p₁, p₂, e.symm⟩

/-- The slices of a reduction are not empty. -/
theorem Peel.length_pos {k : ℕ} {w₁ : List Strand} {f₁ : ℕ → ℕ} {q : Slices}
    (h : Peel w f k w₁ f₁ q) : 0 < q.length := by
  cases h <;> simp [joinOp]

/-- A grown web ends with any reduction of its matching. -/
theorem Built.exists_iso_of_peel {l : Slices} {k : ℕ} {w₁ : List Strand} {f₁ : ℕ → ℕ}
    {q : Slices} (h : Built w f l) (hp : Peel w f k w₁ f₁ q) :
    ∃ l₁, Built w₁ f₁ l₁ ∧ SliceIso [] l (l₁ ++ q) ∧ l.length = l₁.length + q.length := by
  induction hn : l.length using Nat.strong_induction_on generalizing w f l k w₁ f₁ q with
  | _ n ih =>
    cases h with
    | nil =>
      cases hp with
      | cup hk hc => simp at hc
      | cross hc => exact absurd (good_nil.matching.lt_of_crosses hc).1 (Nat.not_lt_zero _)
    | @step _ wA _ fA kA qA lA hg hA hl =>
      simp only [List.length_append] at hn
      -- A meeting moves the last reduction.
      have key : ∀ {C D fC fD qC qD lC}, Built C fC lC → lC.length + qC.length = n →
          0 < qC.length → Good D fD → Joins C D fC fD qC qD →
          ∃ lD, Built D fD lD ∧ SliceIso [] (lC ++ qC) (lD ++ qD) ∧
            lD.length + qD.length = n := by
        rintro C D fC fD qC qD lC hC hnC hpos hD ⟨w₀, f₀, i, j, q₀, r₀, h₁, h₂, h₃, h₄⟩
        obtain ⟨l₀, g₀, e₀, n₀⟩ := ih lC.length (by omega) hC h₁ rfl
        refine ⟨l₀ ++ r₀, .step hD h₂ g₀, ?_, ?_⟩
        · simpa using (e₀.append_right qC).trans (by simpa using h₃.append_left g₀.runs_eq)
        · simp only [List.length_append] at h₄ ⊢
          omega
      suffices main : ∃ l₁, Built w₁ f₁ l₁ ∧ SliceIso [] (lA ++ qA) (l₁ ++ q) ∧
          l₁.length + q.length = n by
        obtain ⟨l₁, a, b, c⟩ := main
        exact ⟨l₁, a, b, by omega⟩
      have hgA := hA.good hg
      have hgp := hp.good hg
      -- Crossings of one pair of chords are exchanged.
      have twin : ∀ {qC qD}, qA.length = qC.length → qA.length = qD.length →
          JoinsTwin w f wA fA qC qD →
          ∃ l₁, Built wA fA l₁ ∧ SliceIso [] (lA ++ qC) (l₁ ++ qD) ∧
            l₁.length + qD.length = n := by
        rintro qC qD hC hD (⟨C, h, c, qc, hc, j₁, j₂⟩ |
          ⟨w₁, g₁, a, w₂, g₂, b, q₁, q₂, p₁, p₂, e⟩)
        · have := hA.length_pos
          obtain ⟨lC, b₁, i₁, n₁⟩ := key hl (by omega) (by omega) (hc.good hg) j₁
          obtain ⟨l₁, b₂, i₂, n₂⟩ := key b₁ n₁ hc.length_pos hgA j₂
          exact ⟨l₁, b₂, i₁.trans i₂, n₂⟩
        · obtain ⟨l₂, b₂, i₂, n₂⟩ := ih lA.length (by have := hA.length_pos; omega) hl p₁ rfl
          obtain ⟨l₃, b₃, i₃, n₃⟩ :=
            ih l₂.length (by have := hA.length_pos; omega) b₂ p₂ rfl
          have hi : SliceIso [] lA (l₃ ++ (q₂ ++ q₁)) := by
            simpa using i₂.trans (i₃.append_right q₁)
          refine ⟨lA, hl, ?_, by omega⟩
          have he := e.append_left b₃.runs_eq
          simp only [← List.append_assoc] at he hi
          exact ((hi.append_right qC).trans he).trans (hi.append_right qD).symm
      rcases Nat.le_total kA k with hle | hle
      · rcases hA.join hg hp hle with ⟨rfl, rfl, rfl⟩ | hj | ⟨h₁, h₂, h₃⟩
        · exact ⟨lA, hl, .refl _ _, hn⟩
        · exact key hl hn hA.length_pos hgp hj
        · obtain ⟨rfl, rfl, hlen, hT⟩ := hA.join_twin hg hp h₁ h₂ h₃
          exact twin rfl hlen hT
      · rcases hp.join hg hA hle with ⟨rfl, rfl, rfl⟩ | hj | ⟨h₁, h₂, h₃⟩
        · exact ⟨lA, hl, .refl _ _, hn⟩
        · exact key hl hn hA.length_pos hgp hj.symm
        · obtain ⟨rfl, rfl, hlen, hT⟩ := hp.join_twin hg hA h₁ h₂ h₃
          exact twin rfl hlen.symm hT.symm

/-- The grown web of a matching is unique up to isotopy. -/
theorem Built.iso {l l' : Slices} (h : Built w f l) (h' : Built w f l') : SliceIso [] l l' := by
  induction h' generalizing l with
  | nil =>
    generalize hw : ([] : List Strand) = w₀ at h
    cases h with
    | nil => exact .refl _ _
    | step hg hp _ =>
      subst hw
      obtain ⟨u, v, a, c, q₀, -, e, -⟩ := hp.exists_pair hg
      simp at e
  | step hg hp hl ih =>
    obtain ⟨l₁, g₁, e, -⟩ := h.exists_iso_of_peel hp
    exact e.trans ((ih g₁).append_right _)

end Skein.B2

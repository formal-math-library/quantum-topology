import Canon.Other.Proofs.Lemmas.Complexity.Program.CodedList

/-!
# Positions in lists by programs

## Main results

* `Canon.Complexity.IsPolyTimeFun.idxOf`: the place of a computed value in a computed list.
-/

namespace Canon.Complexity.IsPolyTimeFun

variable {α β : Type} [BitCoded α] [BitCoded β]

/-- The place of a computed value in a computed list, its length if there is none. -/
theorem idxOf [BEq β] [LawfulBEq β] [DecidableEq β] {l : α → List β} {b : α → β}
    (hl : IsPolyTimeFun l)
    (hb : IsPolyTimeFun b) : IsPolyTimeFun fun a => (l a).idxOf (b a) := by
  have key : ∀ (x : β) (m : List β) (s : Bool × ℕ),
      m.foldl (fun s y => bif s.1 || decide (y = x) then (true, s.2) else (false, s.2 + 1)) s =
        if s.1 then (true, s.2) else (decide (x ∈ m), s.2 + m.idxOf x) := by
    intro x m
    induction m with
    | nil => intro s; obtain ⟨t, n⟩ := s; cases t <;> simp
    | cons y m ih =>
      intro s
      obtain ⟨t, n⟩ := s
      rw [List.foldl_cons, ih]
      cases t
      · rcases eq_or_ne y x with rfl | h
        · simp
        · simp [h, Ne.symm h, Nat.add_assoc, Nat.add_comm 1]
      · simp
  obtain ⟨c, hc⟩ := hl.exists_length_le
  refine ((foldl (F := fun a (s : Bool × ℕ) y =>
    bif s.1 || decide (y = b a) then (true, s.2) else (false, s.2 + 1)) hl (const (false, 0))
    ((id.snd.fst.fst.or (id.snd.snd.beq (hb.comp id.fst))).bite
      ((const true).pair id.snd.fst.snd) ((const false).pair id.snd.fst.snd.succ))
    (c + 3) fun a i => ?_).snd).congr fun a => by simp [key]
  rw [key, if_neg (by simp), length_code_prod, code_bool, length_code_nat]
  have h₁ := List.idxOf_le_length (l := (l a).take i) (a := b a)
  have h₂ := (List.length_take_le' i (l a)).trans ((length_le_code_list _).trans (hc a))
  simp only [List.length_singleton, Polynomial.eval_add, Polynomial.eval_ofNat]
  omega

end Canon.Complexity.IsPolyTimeFun

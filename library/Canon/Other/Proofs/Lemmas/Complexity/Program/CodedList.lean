import Canon.Other.Proofs.Lemmas.Complexity.Program.Range
import Canon.Other.Proofs.Lemmas.Complexity.Program.UnaryRange

/-!
# Lists for the standard codes

The elementary functions on lists, and folds whose partial values stay polynomially long, are
polynomial-time functions for the standard codes.

## Main results

* `Canon.Complexity.IsPolyTimeFun.foldl`, `map`, `all`, `any`, `flatMap`, `listRange`, `getElem?`.
-/

namespace Canon.Complexity

open Function

variable {α β γ : Type} [BitCoded α] [BitCoded β] [BitCoded γ]

/-- A list has no more entries than its code has bits. -/
theorem length_le_code_list (l : List α) : l.length ≤ (code l).length :=
  length_le_length_listCode code l

/-- A list with short entries has a short code. -/
theorem length_code_list_le {l : List α} {C : ℕ} (h : ∀ a ∈ l, (code a).length ≤ C) :
    (code l).length ≤ l.length * (2 * C + 1) :=
  listCode_length_le h

/-- An entry's code is no longer than the list's. -/
theorem length_code_le_of_mem {l : List α} {a : α} (h : a ∈ l) :
    (code a).length ≤ (code l).length := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [code_cons, length_pairCode]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h
      omega

namespace IsPolyTimeFun

theorem cons {f : α → β} {g : α → List β} (hf : IsPolyTimeFun f) (hg : IsPolyTimeFun g) :
    IsPolyTimeFun fun a => f a :: g a :=
  ProgramComputableOn.cons hf hg

theorem reverse {f : α → List β} (hf : IsPolyTimeFun f) :
    IsPolyTimeFun fun a => (f a).reverse :=
  ProgramComputableOn.reverse hf

theorem append {f g : α → List β} (hf : IsPolyTimeFun f) (hg : IsPolyTimeFun g) :
    IsPolyTimeFun fun a => f a ++ g a :=
  ProgramComputableOn.append hf hg

theorem tail {f : α → List β} (hf : IsPolyTimeFun f) : IsPolyTimeFun fun a => (f a).tail :=
  comp (g := List.tail) (of_code programComputable_pairSnd fun l => by
    cases l <;> simp [code_nil, code_cons, pairSnd]) hf

theorem head? {f : α → List β} (hf : IsPolyTimeFun f) : IsPolyTimeFun fun a => (f a).head? := by
  refine comp (g := List.head?) (of_code
    ((ProgramComputable.id.pair (.const [])).ite
      ((ProgramComputable.cons true).comp programComputable_pairFst) (.const [])) fun l => ?_) hf
  cases l with
  | nil => rfl
  | cons b l =>
    rw [code_cons, headD_pairCode_nil (pairCode_ne_nil _ _), if_pos rfl]
    simp [code_some]

/-- A map whose function may use the argument. -/
theorem map {l : α → List β} {g : α → β → γ} (hl : IsPolyTimeFun l)
    (hg : IsPolyTimeFun fun p : α × β => g p.1 p.2) :
    IsPolyTimeFun fun a => (l a).map (g a) :=
  ProgramComputableOn.map hl hg

/-- A fold whose partial values stay polynomially long. -/
theorem foldl {l : α → List β} {z : α → γ} {F : α → γ → β → γ} (hl : IsPolyTimeFun l)
    (hz : IsPolyTimeFun z) (hF : IsPolyTimeFun fun p : α × γ × β => F p.1 p.2.1 p.2.2)
    (B : Polynomial ℕ)
    (hB : ∀ a i, (code (((l a).take i).foldl (F a) (z a))).length ≤ B.eval (code a).length) :
    IsPolyTimeFun fun a => (l a).foldl (F a) (z a) :=
  ProgramComputableOn.foldl hl hz hF B hB

theorem all {l : α → List β} {p : α → β → Bool} (hl : IsPolyTimeFun l)
    (hp : IsPolyTimeFun fun q : α × β => p q.1 q.2) :
    IsPolyTimeFun fun a => (l a).all (p a) := by
  refine (foldl (F := fun a t b => t && p a b) hl (const true)
    (id.snd.fst.and (hp.comp (id.fst.pair id.snd.snd))) 1 fun a i => by simp [code_bool]).congr
    fun a => ?_
  induction l a using List.reverseRecOn with
  | nil => rfl
  | append_singleton m b ih => simp [ih]

theorem any {l : α → List β} {p : α → β → Bool} (hl : IsPolyTimeFun l)
    (hp : IsPolyTimeFun fun q : α × β => p q.1 q.2) :
    IsPolyTimeFun fun a => (l a).any (p a) :=
  ((hl.all hp.not).not).congr fun a => by rw [← List.any_eq_not_all_not]

theorem flatMap {l : α → List β} {g : α → β → List γ} (hl : IsPolyTimeFun l)
    (hg : IsPolyTimeFun fun p : α × β => g p.1 p.2) :
    IsPolyTimeFun fun a => (l a).flatMap (g a) :=
  ProgramComputableOn.flatMap hl hg

theorem listLength {f : α → List β} (hf : IsPolyTimeFun f) :
    IsPolyTimeFun fun a => (f a).length := by
  obtain ⟨c, hc⟩ := hf.exists_length_le
  refine (foldl (F := fun _ n _ => n + 1) hf (const 0) id.snd.fst.succ c fun a i => ?_).congr
    fun a => by simp
  simpa [code_nat] using (Nat.min_le_right i (f a).length).trans
    ((length_le_code_list _).trans (hc a))

/-- The list of the numbers below a number. -/
theorem listRange {f : α → ℕ} (hf : IsPolyTimeFun f) :
    IsPolyTimeFun fun a => List.range (f a) :=
  ProgramComputableOn.unaryRange hf

/-- The entry at a computed index, if there is one. -/
theorem getElem? {f : α → List β} {i : α → ℕ} (hf : IsPolyTimeFun f) (hi : IsPolyTimeFun i) :
    IsPolyTimeFun fun a => (f a)[i a]? := by
  obtain ⟨c, hc⟩ := hf.exists_length_le
  have e : ∀ (m : List β) n, List.tail^[n] m = m.drop n := fun m n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', ih, List.tail_drop]
  refine ((iterateFrom (id (α := List β)).tail hf hi c fun a n _ => ?_).head?).congr
    fun a => by simp [e]
  rw [e]
  exact (length_listCode_drop_le (code (α := β)) (f a) n).trans (hc a)

end IsPolyTimeFun

end Canon.Complexity

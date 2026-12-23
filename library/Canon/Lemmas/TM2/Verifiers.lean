import Canon.Lemmas.TM2.Run

/-!
# Four small stack machines with an input stack and an output stack

The machines have two stacks: the input stack `false`, over an alphabet `A`, and the output
stack `true`, over `Bool`.

* `Complexity.TM2.fold δ q₀ out` is a finite automaton: it pops its input letter by letter,
  letting the letters act on a finite set of states, and outputs an answer read off the state
  reached.

* `Complexity.TM2.rejectAll A` halts at once, in a state other than the initial one: it has no
  valid output on any word.
* `Complexity.TM2.acceptEmpty A` pops one letter and halts: it outputs `true` on the empty word
  and halts without a valid output on every other word.
* `Complexity.TM2.scanLeft A B`, on words over `A ⊕ B`, pops letters as long as they come from
  `A`; it outputs `true` when the word is exhausted and halts without a valid output at the first
  letter from `B`.

They serve as verifiers in tests of complexity classes: their runs are computed exactly.
-/

namespace Complexity.TM2

open Turing StateTransition

/-- A configuration without label has no successor. -/
theorem step_eq_none_of_label (tm : FinTM2) (c : tm.Cfg) (h : c.l = none) : tm.step c = none := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => rfl
  | some l => cases h

/-- The alphabets of a machine with an input stack (`false`) over `A` and an output stack
(`true`) over `Bool`. -/
abbrev ioAlphabet (A : Type) : Bool → Type
  | false => A
  | true => Bool

/-- The stacks of such a machine: `i` on the input stack and `o` on the output stack. -/
def ioStacks {A : Type} (i : List A) (o : List Bool) : ∀ k, List (ioAlphabet A k)
  | false => i
  | true => o

/-- The input stack of `ioStacks i o` is `i`. -/
@[simp] theorem ioStacks_false {A : Type} (i : List A) (o : List Bool) :
    ioStacks i o false = i := rfl

/-- The output stack of `ioStacks i o` is `o`. -/
@[simp] theorem ioStacks_true {A : Type} (i : List A) (o : List Bool) :
    ioStacks i o true = o := rfl

/-- Replacing the input stack of `ioStacks i o`. -/
@[simp] theorem update_ioStacks_false {A : Type} (i i' : List A) (o : List Bool) :
    Function.update (ioStacks i o) false i' = ioStacks i' o := by
  funext k; cases k <;> rfl

/-- Replacing the output stack of `ioStacks i o`. -/
@[simp] theorem update_ioStacks_true {A : Type} (i : List A) (o o' : List Bool) :
    Function.update (ioStacks i o) true o' = ioStacks i o' := by
  funext k; cases k <;> rfl

section RejectAll

variable {A : Type}

/-- The program of `rejectAll`: change the state and halt. -/
def rejectAllProg : Unit → TM2.Stmt (ioAlphabet A) Unit Bool := fun _ =>
  TM2.Stmt.load (fun _ => true) TM2.Stmt.halt

/-- `rejectAllProg` halts after one step in the state `true`, with its stacks untouched. -/
theorem rejectAllProg_step (w : List A) :
    TM2.step (rejectAllProg (A := A)) ⟨some (), false, ioStacks w []⟩ =
      some ⟨none, true, ioStacks w []⟩ := by
  simp [TM2.step, TM2.stepAux, rejectAllProg]

/-- The machine that halts at once in a state other than the initial one: it has no valid output
on any word. -/
abbrev rejectAll (A : Type) [Fintype A] : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := ioAlphabet A
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  Γk₀Fin := ‹Fintype A›
  m := rejectAllProg

variable [Fintype A]

/-- The initial configuration of `rejectAll`. -/
theorem rejectAll_initList (w : List A) :
    initList (rejectAll A) w = ⟨some (), false, ioStacks w []⟩ := by
  unfold initList
  congr 1
  funext k
  cases k
  · exact FinTM2.initList_stk_k₀ (rejectAll A) w
  · exact FinTM2.initList_stk_of_ne (rejectAll A) w (k := true) (by simp)

/-- On every word `rejectAll` reaches a configuration without label in one step. -/
theorem rejectAll_halts (w : List A) :
    ∃ c : (rejectAll A).Cfg, c.l = none ∧
      StepsTo (rejectAll A).step 1 (initList (rejectAll A) w) c := by
  rw [rejectAll_initList]
  exact ⟨_, rfl, StepsTo.single (rejectAllProg_step w)⟩

/-- `rejectAll` never reaches a configuration that carries an output. -/
theorem rejectAll_not_stepsTo (w : List A) (v : List Bool) (n : ℕ) :
    ¬ StepsTo (rejectAll A).step n (initList (rejectAll A) w) (haltList (rejectAll A) v) := by
  intro h
  have h1 : StepsTo (rejectAll A).step 1 (initList (rejectAll A) w)
      ⟨none, true, ioStacks w []⟩ := by
    rw [rejectAll_initList]
    exact StepsTo.single (rejectAllProg_step w)
  have h2 := (h.halt_unique (FinTM2.step_haltList _ _) h1 rfl).2
  exact Bool.false_ne_true (congrArg TM2.Cfg.var h2)

/-- `rejectAll`, bundled with its alphabets. -/
abbrev rejectAllAux (A : Type) [Fintype A] : TM2ComputableAux A Bool :=
  ⟨rejectAll A, Equiv.refl A, Equiv.refl Bool⟩

end RejectAll

section AcceptEmpty

variable {A : Type}

/-- The program of `acceptEmpty`: pop one letter; if there was none, push `true`; halt. -/
def acceptEmptyProg : Unit → TM2.Stmt (ioAlphabet A) Unit Bool := fun _ =>
  TM2.Stmt.pop false (fun _ o => o.isSome)
    (TM2.Stmt.branch (fun s => s) TM2.Stmt.halt
      (TM2.Stmt.push true (fun _ => true) TM2.Stmt.halt))

/-- On the empty word, `acceptEmptyProg` halts after one step with output `true`. -/
theorem acceptEmptyProg_step_nil :
    TM2.step (acceptEmptyProg (A := A)) ⟨some (), false, ioStacks [] []⟩ =
      some ⟨none, false, ioStacks [] [true]⟩ := by
  simp [TM2.step, TM2.stepAux, acceptEmptyProg]

/-- On a non-empty word, `acceptEmptyProg` halts after one step in the state `true`. -/
theorem acceptEmptyProg_step_cons (a : A) (w : List A) :
    TM2.step (acceptEmptyProg (A := A)) ⟨some (), false, ioStacks (a :: w) []⟩ =
      some ⟨none, true, ioStacks w []⟩ := by
  simp [TM2.step, TM2.stepAux, acceptEmptyProg]

/-- The machine that pops one letter and halts: on the empty word it outputs `true`; on any
other word it halts in a state other than the initial one, hence without a valid output. -/
abbrev acceptEmpty (A : Type) [Fintype A] : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := ioAlphabet A
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  Γk₀Fin := ‹Fintype A›
  m := acceptEmptyProg

variable [Fintype A]

/-- The initial configuration of `acceptEmpty`. -/
theorem acceptEmpty_initList (w : List A) :
    initList (acceptEmpty A) w = ⟨some (), false, ioStacks w []⟩ := by
  unfold initList
  congr 1
  funext k
  cases k
  · exact FinTM2.initList_stk_k₀ (acceptEmpty A) w
  · exact FinTM2.initList_stk_of_ne (acceptEmpty A) w (k := true) (by simp)

/-- The halting configurations of `acceptEmpty`. -/
theorem acceptEmpty_haltList (v : List Bool) :
    haltList (acceptEmpty A) v = ⟨none, false, ioStacks [] v⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k
  · exact FinTM2.haltList_stk_of_ne (acceptEmpty A) v (k := false) (by simp)
  · exact FinTM2.haltList_stk_k₁ (acceptEmpty A) v

/-- On the empty word `acceptEmpty` outputs `true` in one step. -/
theorem acceptEmpty_stepsTo_nil :
    StepsTo (acceptEmpty A).step 1 (initList (acceptEmpty A) [])
      (haltList (acceptEmpty A) [true]) := by
  rw [acceptEmpty_initList, acceptEmpty_haltList]
  exact StepsTo.single acceptEmptyProg_step_nil

/-- On every word `acceptEmpty` reaches a configuration without label in one step. -/
theorem acceptEmpty_halts (w : List A) :
    ∃ c : (acceptEmpty A).Cfg, c.l = none ∧
      StepsTo (acceptEmpty A).step 1 (initList (acceptEmpty A) w) c := by
  rw [acceptEmpty_initList]
  cases w with
  | nil => exact ⟨_, rfl, StepsTo.single acceptEmptyProg_step_nil⟩
  | cons a w => exact ⟨_, rfl, StepsTo.single (acceptEmptyProg_step_cons a w)⟩

/-- `acceptEmpty` outputs `true`, after any number of steps, only on the empty word. -/
theorem acceptEmpty_stepsTo_iff (w : List A) (n : ℕ) :
    StepsTo (acceptEmpty A).step n (initList (acceptEmpty A) w)
      (haltList (acceptEmpty A) [true]) ↔ w = [] ∧ n = 1 := by
  constructor
  · intro h
    cases w with
    | nil =>
      exact ⟨rfl, (h.halt_unique (FinTM2.step_haltList _ _) acceptEmpty_stepsTo_nil
        (FinTM2.step_haltList _ _)).1⟩
    | cons a w =>
      exfalso
      have h1 : StepsTo (acceptEmpty A).step 1 (initList (acceptEmpty A) (a :: w))
          ⟨none, true, ioStacks w []⟩ := by
        rw [acceptEmpty_initList]
        exact StepsTo.single (acceptEmptyProg_step_cons a w)
      have h2 := (h.halt_unique (FinTM2.step_haltList _ _) h1 rfl).2
      rw [acceptEmpty_haltList] at h2
      exact Bool.false_ne_true (congrArg TM2.Cfg.var h2)
  · rintro ⟨rfl, rfl⟩
    exact acceptEmpty_stepsTo_nil

/-- `acceptEmpty`, bundled with its alphabets. -/
abbrev acceptEmptyAux (A : Type) [Fintype A] : TM2ComputableAux A Bool :=
  ⟨acceptEmpty A, Equiv.refl A, Equiv.refl Bool⟩

end AcceptEmpty

section ScanLeft

variable {A B : Type}

/-- The program of `scanLeft`: pop a letter; if there was none, push `true` and halt; if it came
from `A`, repeat; if it came from `B`, halt. The state records the kind of the last letter. -/
def scanLeftProg : Unit → TM2.Stmt (ioAlphabet (A ⊕ B)) Unit (Option Bool) := fun _ =>
  TM2.Stmt.pop false
    (fun _ o => match o with
      | none => none
      | some (Sum.inl _) => some false
      | some (Sum.inr _) => some true)
    (TM2.Stmt.branch (fun s => s.isNone) (TM2.Stmt.push true (fun _ => true) TM2.Stmt.halt)
      (TM2.Stmt.branch (fun s => s == some false) (TM2.Stmt.goto fun _ => ()) TM2.Stmt.halt))

/-- On the empty stack, `scanLeftProg` outputs `true` and halts in the initial state. -/
theorem scanLeftProg_step_nil (s : Option Bool) :
    TM2.step (scanLeftProg (A := A) (B := B)) ⟨some (), s, ioStacks [] []⟩ =
      some ⟨none, none, ioStacks [] [true]⟩ := by
  simp [TM2.step, TM2.stepAux, scanLeftProg]

/-- `scanLeftProg` pops a letter from `A` and goes on. -/
theorem scanLeftProg_step_inl (s : Option Bool) (a : A) (r : List (A ⊕ B)) :
    TM2.step (scanLeftProg (A := A) (B := B)) ⟨some (), s, ioStacks (Sum.inl a :: r) []⟩ =
      some ⟨some (), some false, ioStacks r []⟩ := by
  simp [TM2.step, TM2.stepAux, scanLeftProg]

/-- `scanLeftProg` pops a letter from `B` and halts in the state `some true`. -/
theorem scanLeftProg_step_inr (s : Option Bool) (b : B) (r : List (A ⊕ B)) :
    TM2.step (scanLeftProg (A := A) (B := B)) ⟨some (), s, ioStacks (Sum.inr b :: r) []⟩ =
      some ⟨none, some true, ioStacks r []⟩ := by
  simp [TM2.step, TM2.stepAux, scanLeftProg]

/-- `scanLeftProg` pops a block of letters from `A`, one per step. -/
theorem scanLeftProg_loop (x : List A) (r : List (A ⊕ B)) (s : Option Bool) :
    ∃ s', StepsTo (TM2.step (scanLeftProg (A := A) (B := B))) x.length
      ⟨some (), s, ioStacks (x.map Sum.inl ++ r) []⟩ ⟨some (), s', ioStacks r []⟩ := by
  induction x generalizing s with
  | nil => exact ⟨s, StepsTo.refl _ _⟩
  | cons a x ih =>
    obtain ⟨s', h⟩ := ih (some false)
    exact ⟨s', StepsTo.head (scanLeftProg_step_inl s a _) h⟩

/-- The machine on words over `A ⊕ B` that pops letters as long as they come from `A`: it
outputs `true` when the word is exhausted, and halts in a state other than the initial one,
hence without a valid output, at the first letter from `B`. -/
abbrev scanLeft (A B : Type) [Fintype A] [Fintype B] : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := ioAlphabet (A ⊕ B)
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype (A ⊕ B))
  m := scanLeftProg

variable [Fintype A] [Fintype B]

/-- The initial configuration of `scanLeft`. -/
theorem scanLeft_initList (w : List (A ⊕ B)) :
    initList (scanLeft A B) w = ⟨some (), none, ioStacks w []⟩ := by
  unfold initList
  congr 1
  funext k
  cases k
  · exact FinTM2.initList_stk_k₀ (scanLeft A B) w
  · exact FinTM2.initList_stk_of_ne (scanLeft A B) w (k := true) (by simp)

/-- The halting configurations of `scanLeft`. -/
theorem scanLeft_haltList (v : List Bool) :
    haltList (scanLeft A B) v = ⟨none, none, ioStacks [] v⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k
  · exact FinTM2.haltList_stk_of_ne (scanLeft A B) v (k := false) (by simp)
  · exact FinTM2.haltList_stk_k₁ (scanLeft A B) v

/-- On a word of letters from `A`, `scanLeft` outputs `true` after one step per letter and one
more. -/
theorem scanLeft_stepsTo (x : List A) :
    StepsTo (scanLeft A B).step (x.length + 1) (initList (scanLeft A B) (x.map Sum.inl))
      (haltList (scanLeft A B) [true]) := by
  rw [scanLeft_initList, scanLeft_haltList]
  obtain ⟨s', h⟩ := scanLeftProg_loop (B := B) x [] none
  rw [List.append_nil] at h
  exact h.trans (StepsTo.single (scanLeftProg_step_nil s'))

/-- On a block of letters from `A` followed by letters from `B`, `scanLeft` reaches a
configuration without label after at most one step per letter of the block and one more. -/
theorem scanLeft_halts (x : List A) (c : List B) :
    ∃ n, n ≤ x.length + 1 ∧ ∃ cfg : (scanLeft A B).Cfg, cfg.l = none ∧
      StepsTo (scanLeft A B).step n
        (initList (scanLeft A B) (x.map Sum.inl ++ c.map Sum.inr)) cfg := by
  rw [scanLeft_initList]
  obtain ⟨s', h⟩ := scanLeftProg_loop x (c.map (Sum.inr (α := A))) none
  cases c with
  | nil =>
    exact ⟨_, le_rfl, _, rfl, h.trans (StepsTo.single (scanLeftProg_step_nil s'))⟩
  | cons b c =>
    exact ⟨_, le_rfl, _, rfl, h.trans (StepsTo.single (scanLeftProg_step_inr s' b _))⟩

/-- `scanLeft`, bundled with its alphabets. -/
abbrev scanLeftAux (A B : Type) [Fintype A] [Fintype B] : TM2ComputableAux (A ⊕ B) Bool :=
  ⟨scanLeft A B, Equiv.refl (A ⊕ B), Equiv.refl Bool⟩

end ScanLeft

section Fold

variable {A Q : Type}

/-- The program of `fold`: pop a letter; if there was one, let it act on the first component of
the state and repeat; if there was none, write the answer read off that component and halt in
the initial state. -/
def foldProg (δ : Q → A → Q) (q₀ : Q) (out : Q → Bool) :
    Unit → TM2.Stmt (ioAlphabet A) Unit (Q × Bool) := fun _ =>
  TM2.Stmt.pop false (fun s o => (o.elim s.1 (δ s.1), o.isSome))
    (TM2.Stmt.branch (fun s => s.2) (TM2.Stmt.goto fun _ => ())
      (TM2.Stmt.push true (fun s => out s.1) (TM2.Stmt.load (fun _ => (q₀, false)) TM2.Stmt.halt)))

/-- `foldProg` pops a letter and lets it act on the state. -/
theorem foldProg_step_cons (δ : Q → A → Q) (q₀ : Q) (out : Q → Bool) (q : Q) (f : Bool) (a : A)
    (w : List A) :
    TM2.step (foldProg δ q₀ out) ⟨some (), (q, f), ioStacks (a :: w) []⟩ =
      some ⟨some (), (δ q a, true), ioStacks w []⟩ := by
  simp [TM2.step, TM2.stepAux, foldProg]

/-- On the empty stack, `foldProg` writes its answer and halts in the initial state. -/
theorem foldProg_step_nil (δ : Q → A → Q) (q₀ : Q) (out : Q → Bool) (q : Q) (f : Bool) :
    TM2.step (foldProg δ q₀ out) ⟨some (), (q, f), ioStacks ([] : List A) []⟩ =
      some ⟨none, (q₀, false), ioStacks [] [out q]⟩ := by
  simp [TM2.step, TM2.stepAux, foldProg]

/-- Started in the state `q`, `foldProg` halts after one step per letter and one more, with the
answer read off the state `w.foldl δ q`. -/
theorem foldProg_run (δ : Q → A → Q) (q₀ : Q) (out : Q → Bool) (w : List A) : ∀ (q : Q) (f : Bool),
    StepsTo (TM2.step (foldProg δ q₀ out)) (w.length + 1) ⟨some (), (q, f), ioStacks w []⟩
      ⟨none, (q₀, false), ioStacks [] [out (w.foldl δ q)]⟩ := by
  induction w with
  | nil =>
    intro q f
    simpa using StepsTo.single (foldProg_step_nil δ q₀ out q f)
  | cons a w ih =>
    intro q f
    exact StepsTo.head (foldProg_step_cons δ q₀ out q f a w) (ih (δ q a) true)

/-- The machine that lets the letters of its input act one after the other on a finite set `Q`
of states, starting from `q₀`, and outputs the answer `out q` for the state `q` reached: a
finite automaton. -/
abbrev fold [Fintype A] [Fintype Q] (δ : Q → A → Q) (q₀ : Q) (out : Q → Bool) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := ioAlphabet A
  Λ := Unit
  main := ()
  σ := Q × Bool
  initialState := (q₀, false)
  Γk₀Fin := ‹Fintype A›
  m := foldProg δ q₀ out

variable [Fintype A] [Fintype Q] (δ : Q → A → Q) (q₀ : Q) (out : Q → Bool)

/-- The initial configuration of `fold`. -/
theorem fold_initList (w : List A) :
    initList (fold δ q₀ out) w = ⟨some (), (q₀, false), ioStacks w []⟩ := by
  unfold initList
  congr 1
  funext k
  cases k
  · exact FinTM2.initList_stk_k₀ (fold δ q₀ out) w
  · exact FinTM2.initList_stk_of_ne (fold δ q₀ out) w (k := true) (by simp)

/-- The halting configurations of `fold`. -/
theorem fold_haltList (v : List Bool) :
    haltList (fold δ q₀ out) v = ⟨none, (q₀, false), ioStacks [] v⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k
  · exact FinTM2.haltList_stk_of_ne (fold δ q₀ out) v (k := false) (by simp)
  · exact FinTM2.haltList_stk_k₁ (fold δ q₀ out) v

/-- On a word `w`, `fold` outputs the answer for the state `w.foldl δ q₀`, after one step per
letter and one more. -/
theorem fold_stepsTo (w : List A) :
    StepsTo (fold δ q₀ out).step (w.length + 1) (initList (fold δ q₀ out) w)
      (haltList (fold δ q₀ out) [out (w.foldl δ q₀)]) := by
  rw [fold_initList, fold_haltList]
  exact foldProg_run δ q₀ out w q₀ false

/-- `fold`, bundled with its alphabets. -/
abbrev foldAux : TM2ComputableAux A Bool :=
  ⟨fold δ q₀ out, Equiv.refl A, Equiv.refl Bool⟩

end Fold

end Complexity.TM2

import Canon.Lemmas.TM2.Verifiers

/-!
# A stack machine that tests the first letter of its input

`Complexity.TM2.headTest f` has an input stack over an alphabet `A` and an output stack over
`Bool`, as the machines of `Canon.Lemmas.TM2.Verifiers`. It pops its input letter by letter,
remembers the bit `f o` computed from the first pop (`o` is the first letter, or `none` on the
empty word), and writes that bit when the input is exhausted. Its run is computed exactly: one
step for each letter and one more.

With `f o = o.getD false` on the alphabet `Bool` it outputs the first letter of its input, and
`false` on the empty word.
-/

namespace Complexity.TM2

open Turing StateTransition

section HeadTest

variable {A : Type}

/-- The program of `headTest f`: pop a letter; at the first pop, store the bit `f o` of the
optional letter `o` found; if there was a letter, repeat; if there was none, write the stored bit
and halt in the initial state. The state holds the stored bit, whether a pop has been made, and
whether the last pop found a letter. -/
def headTestProg (f : Option A → Bool) :
    Unit → TM2.Stmt (ioAlphabet A) Unit (Bool × Bool × Bool) := fun _ =>
  TM2.Stmt.pop false (fun s o => (bif s.2.1 then s.1 else f o, true, o.isSome))
    (TM2.Stmt.branch (fun s => s.2.2) (TM2.Stmt.goto fun _ => ())
      (TM2.Stmt.push true (fun s => s.1)
        (TM2.Stmt.load (fun _ => (false, false, false)) TM2.Stmt.halt)))

/-- `headTestProg` pops a letter; the first time, it stores the bit of that letter. -/
theorem headTestProg_step_cons (f : Option A → Bool) (r seen more : Bool) (a : A) (w : List A) :
    TM2.step (headTestProg f) ⟨some (), (r, seen, more), ioStacks (a :: w) []⟩ =
      some ⟨some (), (bif seen then r else f (some a), true, true), ioStacks w []⟩ := by
  simp [TM2.step, TM2.stepAux, headTestProg]

/-- On the empty stack, `headTestProg` writes the stored bit, or the bit of the missing letter if
no pop has been made, and halts in the initial state. -/
theorem headTestProg_step_nil (f : Option A → Bool) (r seen more : Bool) :
    TM2.step (headTestProg f) ⟨some (), (r, seen, more), ioStacks ([] : List A) []⟩ =
      some ⟨none, (false, false, false), ioStacks [] [bif seen then r else f none]⟩ := by
  simp [TM2.step, TM2.stepAux, headTestProg]

/-- Once a bit is stored, `headTestProg` erases the rest of the word and writes the bit: one step
per letter and one more. -/
theorem headTestProg_run_seen (f : Option A → Bool) (r : Bool) (w : List A) : ∀ more : Bool,
    StepsTo (TM2.step (headTestProg f)) (w.length + 1) ⟨some (), (r, true, more), ioStacks w []⟩
      ⟨none, (false, false, false), ioStacks [] [r]⟩ := by
  induction w with
  | nil =>
    intro more
    have h := StepsTo.single (headTestProg_step_nil f r true more)
    simpa using h
  | cons a w ih =>
    intro more
    have h := StepsTo.head (headTestProg_step_cons f r true more a w) (ih true)
    simpa using h

/-- From its initial state, `headTestProg f` halts after one step per letter and one more, with
the bit `f w.head?` as output. -/
theorem headTestProg_run (f : Option A → Bool) (w : List A) :
    StepsTo (TM2.step (headTestProg f)) (w.length + 1)
      ⟨some (), (false, false, false), ioStacks w []⟩
      ⟨none, (false, false, false), ioStacks [] [f w.head?]⟩ := by
  cases w with
  | nil =>
    have h := StepsTo.single (headTestProg_step_nil f false false false)
    simpa using h
  | cons a w =>
    have h := StepsTo.head (headTestProg_step_cons f false false false a w)
      (headTestProg_run_seen f (f (some a)) w true)
    simpa using h

/-- The machine that outputs the bit `f o`, where `o` is the first letter of its input, or `none`
when the input is empty; it erases its input. -/
abbrev headTest {A : Type} [Fintype A] (f : Option A → Bool) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := ioAlphabet A
  Λ := Unit
  main := ()
  σ := Bool × Bool × Bool
  initialState := (false, false, false)
  Γk₀Fin := ‹Fintype A›
  m := headTestProg f

variable [Fintype A]

/-- The initial configuration of `headTest f`. -/
theorem headTest_initList (f : Option A → Bool) (w : List A) :
    initList (headTest f) w = ⟨some (), (false, false, false), ioStacks w []⟩ := by
  unfold initList
  congr 1
  funext k
  cases k
  · exact FinTM2.initList_stk_k₀ (headTest f) w
  · exact FinTM2.initList_stk_of_ne (headTest f) w (k := true) (by simp)

/-- The halting configurations of `headTest f`. -/
theorem headTest_haltList (f : Option A → Bool) (v : List Bool) :
    haltList (headTest f) v = ⟨none, (false, false, false), ioStacks [] v⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k
  · exact FinTM2.haltList_stk_of_ne (headTest f) v (k := false) (by simp)
  · exact FinTM2.haltList_stk_k₁ (headTest f) v

/-- On a word `w`, `headTest f` outputs the bit `f w.head?` after one step per letter and one
more. -/
theorem headTest_stepsTo (f : Option A → Bool) (w : List A) :
    StepsTo (headTest f).step (w.length + 1) (initList (headTest f) w)
      (haltList (headTest f) [f w.head?]) := by
  rw [headTest_initList, headTest_haltList]
  exact headTestProg_run f w

/-- `headTest f`, bundled with its alphabets. -/
abbrev headTestAux {A : Type} [Fintype A] (f : Option A → Bool) : TM2ComputableAux A Bool :=
  ⟨headTest f, Equiv.refl A, Equiv.refl Bool⟩

/-- `headTest f` outputs the bit `f w.head?` on the word `w` within `w.length + 1` steps. -/
theorem headTestAux_outputsInTime (f : Option A → Bool) (w : List A) :
    Nonempty (TM2OutputsInTime (headTestAux f).tm (w.map (headTestAux f).inputAlphabet.invFun)
      (some ([f w.head?].map (headTestAux f).outputAlphabet.invFun)) (w.length + 1)) := by
  have e₀ : w.map (headTestAux f).inputAlphabet.invFun = w := List.map_id w
  have e₁ : [f w.head?].map (headTestAux f).outputAlphabet.invFun = [f w.head?] := List.map_id _
  rw [e₀, e₁]
  exact FinTM2.nonempty_outputsInTime_iff.2 ⟨w.length + 1, le_rfl, headTest_stepsTo f w⟩

end HeadTest

end Complexity.TM2

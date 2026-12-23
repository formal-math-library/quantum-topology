import Canon.Lemmas.Complexity.PolyFun.Basic

/-!
# Stack machines that translate their input letter by letter

A *transducer* has finitely many states; on each letter of its input it changes its state and
writes a word, both depending on the state and the letter, and when the input is exhausted it
writes a last word, depending on the state. `Turing.FinTM2.transMachine init step out` is the
stack machine that does this with one step for each letter and one more. As every word is
written on top of the output stack, the words written appear on the output stack in the
opposite order: `Turing.FinTM2.transRun` is that output.

## Main declarations

* `Turing.TM2.Stmt.switch`, `Turing.TM2.stepAux_switch`: a statement chosen by the state.
* `Turing.FinTM2.transRun`: the output of a transducer.
* `Turing.FinTM2.transMachine`, `Turing.FinTM2.transMachine_stepsTo`: the machine and its run.
* `Complexity.polyFun_transRun`: the output of a transducer is computed in linear time.
-/

namespace Turing.TM2

variable {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*} [DecidableEq σ]

/-- The statement `f s` chosen by the state `s`, for the states of a list: a cascade of tests,
one for each state of the list. For a state outside the list the machine halts. -/
def Stmt.switch (f : σ → Stmt Γ Λ σ) : List σ → Stmt Γ Λ σ
  | [] => Stmt.halt
  | x :: L => Stmt.branch (fun s => decide (s = x)) (f x) (Stmt.switch f L)

/-- In a state `s` of the list, `switch f L` is executed as `f s`. -/
theorem stepAux_switch (f : σ → Stmt Γ Λ σ) {L : List σ} {s : σ} (hs : s ∈ L)
    (S : ∀ k, List (Γ k)) : stepAux (Stmt.switch f L) s S = stepAux (f s) s S := by
  induction L with
  | nil => cases hs
  | cons x L ih =>
    by_cases e : s = x
    · subst e
      simp [Stmt.switch, stepAux]
    · have hs' : s ∈ L := by
        rcases List.mem_cons.1 hs with h | h
        · exact absurd h e
        · exact h
      simp [Stmt.switch, stepAux, e, ih hs']

end Turing.TM2

namespace Turing.FinTM2

open StateTransition TM2

variable {A B Q : Type} [Fintype A] [DecidableEq A] [Fintype Q] [DecidableEq Q]
  (init : Q) (step : Q → A → Q × List B) (out : Q → List B)

/-- The output stack of a transducer that reads the word `w` from the state `q`, above the
content `acc`: for each letter `a` in turn the word `(step q a).2` is put on top and the state
becomes `(step q a).1`; at the end the word `out q` is put on top. -/
def transRun : Q → List A → List B → List B
  | q, [], acc => out q ++ acc
  | q, a :: w, acc => transRun (step q a).1 w ((step q a).2 ++ acc)

/-- The statement of `transMachine` after a pop, chosen by the state and the letter popped. -/
def transBody (s : Q × Option A) : TM2.Stmt (fun b : Bool => cond b B A) Unit (Q × Option A) :=
  match s.2 with
  | none => Stmt.pushWord true (out s.1) (Stmt.load (fun _ => (init, none)) Stmt.halt)
  | some a =>
    Stmt.pushWord true (step s.1 a).2
      (Stmt.load (fun _ => ((step s.1 a).1, none)) (Stmt.goto fun _ => ()))

/-- The one statement of `transMachine`: pop a letter and go on as `transBody` says. -/
noncomputable def transStmt : TM2.Stmt (fun b : Bool => cond b B A) Unit (Q × Option A) :=
  Stmt.pop false (fun s o => (s.1, o))
    (Stmt.switch (transBody init step out) (Finset.univ : Finset (Q × Option A)).toList)

/-- The machine of the transducer with initial state `init`, transitions `step` and last words
`out`: an input stack over `A`, an output stack over `B`, and a state that holds the state of
the transducer and the letter just popped. -/
noncomputable def transMachine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun b => cond b B A
  Λ := Unit
  main := ()
  σ := Q × Option A
  initialState := (init, none)
  Γk₀Fin := (inferInstance : Fintype A)
  m := fun _ => transStmt init step out

/-- The configuration of `transMachine` in its loop: the transducer in the state `q`, the word
`l` left on the input stack and the word `o` on the output stack. -/
def transCfg (q : Q) (l : List A) (o : List B) : (transMachine init step out).Cfg :=
  ⟨some (), (q, none), fun k => match k with
    | false => l
    | true => o⟩

/-- The initial configuration of `transMachine` is the loop configuration on the input. -/
theorem transMachine_initList (l : List A) :
    initList (transMachine init step out) l = transCfg init step out init l [] := by
  unfold initList transCfg
  congr 1
  funext k
  cases k <;> rfl

/-- The halting configuration of `transMachine` with output `o`, stack by stack. -/
theorem transMachine_haltList (o : List B) :
    haltList (transMachine init step out) o = ⟨none, (init, none), fun k => match k with
      | false => []
      | true => o⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

/-- With a letter on the input stack, `transMachine` pops it, writes the word of the
transition and takes the new state. -/
theorem transMachine_step_cons (q : Q) (a : A) (l : List A) (o : List B) :
    (transMachine init step out).step (transCfg init step out q (a :: l) o) =
      some (transCfg init step out (step q a).1 l ((step q a).2 ++ o)) := by
  refine congrArg some ?_
  change TM2.stepAux (transStmt init step out) _ _ = _
  simp only [transStmt, TM2.stepAux]
  rw [stepAux_switch _ (Finset.mem_toList.2 (Finset.mem_univ _))]
  simp only [transBody, List.head?_cons]
  erw [stepAux_pushWord]
  simp only [TM2.stepAux, transCfg]
  congr 1
  funext k
  cases k <;> rfl

/-- With an empty input stack, `transMachine` writes the last word and halts. -/
theorem transMachine_step_nil (q : Q) (o : List B) :
    (transMachine init step out).step (transCfg init step out q [] o) =
      some (haltList (transMachine init step out) (out q ++ o)) := by
  rw [transMachine_haltList]
  refine congrArg some ?_
  change TM2.stepAux (transStmt init step out) _ _ = _
  simp only [transStmt, TM2.stepAux]
  rw [stepAux_switch _ (Finset.mem_toList.2 (Finset.mem_univ _))]
  simp only [transBody, List.head?_nil]
  erw [stepAux_pushWord]
  simp only [TM2.stepAux]
  congr 1
  funext k
  cases k <;> rfl

/-- From its loop in the state `q`, with `l` on the input stack and `o` on the output stack,
`transMachine` halts after exactly `l.length + 1` steps with output `transRun q l o`. -/
theorem transMachine_stepsTo_of_cfg (q : Q) (l : List A) (o : List B) :
    StepsTo (transMachine init step out).step (l.length + 1) (transCfg init step out q l o)
      (haltList (transMachine init step out) (transRun step out q l o)) := by
  induction l generalizing q o with
  | nil => exact StepsTo.single (transMachine_step_nil init step out q o)
  | cons a l ih =>
    exact StepsTo.head (transMachine_step_cons init step out q a l o) (ih _ _)

/-- On the input `l`, `transMachine` halts after exactly `l.length + 1` steps with output
`transRun init l []`. -/
theorem transMachine_stepsTo (l : List A) :
    StepsTo (transMachine init step out).step (l.length + 1)
      (initList (transMachine init step out) l)
      (haltList (transMachine init step out) (transRun step out init l [])) := by
  rw [transMachine_initList]
  exact transMachine_stepsTo_of_cfg init step out init l []

/-- `transMachine` with its input and output alphabets, which are `A` and `B` themselves. -/
noncomputable def transAux : TM2ComputableAux A B where
  tm := transMachine init step out
  inputAlphabet := Equiv.refl A
  outputAlphabet := Equiv.refl B

/-- In terms of the alphabets `A` and `B`: on the input `l`, the machine `transAux` outputs
`transRun init l []` within `l.length + 1` steps. -/
theorem transAux_outputsInTime (l : List A) :
    Nonempty (TM2OutputsInTime (transAux init step out).tm
      (l.map (transAux init step out).inputAlphabet.invFun)
      (some ((transRun step out init l []).map (transAux init step out).outputAlphabet.invFun))
      (l.length + 1)) := by
  have h : Nonempty (TM2OutputsInTime (transMachine init step out) l
      (some (transRun step out init l [])) (l.length + 1)) :=
    ⟨⟨⟨l.length + 1, transMachine_stepsTo init step out l⟩, le_rfl⟩⟩
  have e₁ : l.map (transAux init step out).inputAlphabet.invFun = l := List.map_id l
  have e₂ : (transRun step out init l []).map (transAux init step out).outputAlphabet.invFun =
      transRun step out init l [] := List.map_id _
  rw [e₁, e₂]
  exact h

end Turing.FinTM2

namespace Complexity

open Turing

/-- The output of a transducer with finitely many states is computed in linear time. -/
theorem polyFun_transRun {A B Q : Type} [Fintype A] [DecidableEq A] [Fintype Q] [DecidableEq Q]
    (init : Q) (step : Q → A → Q × List B) (out : Q → List B) :
    PolyFun fun w : List A => FinTM2.transRun step out init w [] :=
  polyFun_iff.2 ⟨FinTM2.transAux init step out, Polynomial.X + 1, fun w => by
    have h := FinTM2.transAux_outputsInTime init step out w
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact h⟩

end Complexity

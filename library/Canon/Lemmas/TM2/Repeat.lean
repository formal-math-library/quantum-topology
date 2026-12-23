import Canon.Lemmas.TM2.Const

/-!
# A stack machine that writes a word once for each letter of its input

`Turing.FinTM2.repeatComputer αΓ w` pops its input letter by letter and writes the fixed word `w`
on its output stack for each letter. On an input of length `n` it halts after exactly `n + 1`
steps with `n` copies of `w` on its output stack.

## Main declarations

* `Turing.FinTM2.repeatComputer`, `Turing.FinTM2.repeatAux`: the machine, bare and with its
  alphabets.
* `Turing.FinTM2.repeatComputer_stepsTo`, `Turing.FinTM2.repeatAux_outputsInTime`: its run.
-/

namespace Turing.FinTM2

open StateTransition TM2

/-- The machine with an input stack over `αΓ` and an output stack over `βΓ` that pops its input
letter by letter and writes the fixed word `w` for each letter. Its state remembers whether the
last pop found a letter. -/
def repeatComputer (αΓ : Type) [Fintype αΓ] {βΓ : Type} (w : List βΓ) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun b => cond b βΓ αΓ
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  Γk₀Fin := (inferInstance : Fintype αΓ)
  m := fun _ => Stmt.pop false (fun _ o => o.isSome)
    (Stmt.branch id (Stmt.pushWord true w (Stmt.goto fun _ => ())) Stmt.halt)

variable {αΓ : Type} [Fintype αΓ] {βΓ : Type} (w : List βΓ)

/-- The configuration of `repeatComputer` in its loop, with state `b`, the word `l` left on the
input stack and the word `o` on the output stack. -/
def repeatCfg (b : Bool) (l : List αΓ) (o : List βΓ) : (repeatComputer αΓ w).Cfg :=
  ⟨some (), b, fun k => match k with
    | false => l
    | true => o⟩

/-- The initial configuration of `repeatComputer` is the loop configuration on the input. -/
theorem repeatComputer_initList (l : List αΓ) :
    initList (repeatComputer αΓ w) l = repeatCfg w false l [] := by
  unfold initList repeatCfg
  congr 1
  funext k
  cases k <;> rfl

/-- The halting configuration of `repeatComputer` with output `o`, stack by stack. -/
theorem repeatComputer_haltList (o : List βΓ) :
    haltList (repeatComputer αΓ w) o = ⟨none, false, fun k => match k with
      | false => []
      | true => o⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

/-- With a letter on the input stack, `repeatComputer` pops it, writes `w` and stays in its
loop. -/
theorem repeatComputer_step_cons (b : Bool) (x : αΓ) (l : List αΓ) (o : List βΓ) :
    (repeatComputer αΓ w).step (repeatCfg w b (x :: l) o) = some (repeatCfg w true l (w ++ o)) := by
  simp only [FinTM2.step, repeatCfg, TM2.step, repeatComputer, TM2.stepAux]
  simp
  erw [stepAux_pushWord]
  simp only [stepAux]
  congr 2
  funext k
  cases k
  · rfl
  · rfl

/-- With an empty input stack, `repeatComputer` halts. -/
theorem repeatComputer_step_nil (b : Bool) (o : List βΓ) :
    (repeatComputer αΓ w).step (repeatCfg w b [] o) = some (haltList (repeatComputer αΓ w) o) := by
  rw [repeatComputer_haltList]
  simp only [FinTM2.step, repeatCfg, TM2.step, repeatComputer, TM2.stepAux]
  simp
  congr 2
  funext k
  cases k <;> rfl

/-- From its loop with `l` on the input stack and `o` on the output stack, `repeatComputer` halts
after exactly `l.length + 1` steps, with one copy of `w` for each letter of `l` written above
`o`. -/
theorem repeatComputer_stepsTo_of_cfg (b : Bool) (l : List αΓ) (o : List βΓ) :
    StepsTo (repeatComputer αΓ w).step (l.length + 1) (repeatCfg w b l o)
      (haltList (repeatComputer αΓ w) ((List.replicate l.length w).flatten ++ o)) := by
  induction l generalizing b o with
  | nil => exact StepsTo.single (repeatComputer_step_nil w b o)
  | cons x l ih =>
    have h := ih true (w ++ o)
    rw [← List.append_assoc] at h
    rw [List.length_cons, List.replicate_succ', List.flatten_append, List.flatten_singleton]
    exact StepsTo.head (repeatComputer_step_cons w b x l o) h

/-- On the input `l`, `repeatComputer` halts after exactly `l.length + 1` steps with
`l.length` copies of `w` on its output stack. -/
theorem repeatComputer_stepsTo (l : List αΓ) :
    StepsTo (repeatComputer αΓ w).step (l.length + 1) (initList (repeatComputer αΓ w) l)
      (haltList (repeatComputer αΓ w) (List.replicate l.length w).flatten) := by
  rw [repeatComputer_initList]
  have h := repeatComputer_stepsTo_of_cfg w false l []
  rwa [List.append_nil] at h

/-- `repeatComputer` with its input and output alphabets, which are `αΓ` and `βΓ` themselves. -/
def repeatAux (αΓ : Type) [Fintype αΓ] {βΓ : Type} (w : List βΓ) : TM2ComputableAux αΓ βΓ where
  tm := repeatComputer αΓ w
  inputAlphabet := Equiv.refl αΓ
  outputAlphabet := Equiv.refl βΓ

/-- In terms of the alphabets `αΓ` and `βΓ`: on the input `l`, the machine `repeatAux αΓ w`
outputs `l.length` copies of `w` within `l.length + 1` steps. -/
theorem repeatAux_outputsInTime (l : List αΓ) :
    Nonempty (TM2OutputsInTime (repeatAux αΓ w).tm (l.map (repeatAux αΓ w).inputAlphabet.invFun)
      (some ((List.replicate l.length w).flatten.map (repeatAux αΓ w).outputAlphabet.invFun))
      (l.length + 1)) := by
  have h : Nonempty (TM2OutputsInTime (repeatComputer αΓ w) l
      (some (List.replicate l.length w).flatten) (l.length + 1)) :=
    ⟨⟨⟨l.length + 1, repeatComputer_stepsTo w l⟩, le_rfl⟩⟩
  have e₁ : l.map (repeatAux αΓ w).inputAlphabet.invFun = l := List.map_id l
  have e₂ : (List.replicate l.length w).flatten.map (repeatAux αΓ w).outputAlphabet.invFun =
      (List.replicate l.length w).flatten := List.map_id _
  rw [e₁, e₂]
  exact h

end Turing.FinTM2

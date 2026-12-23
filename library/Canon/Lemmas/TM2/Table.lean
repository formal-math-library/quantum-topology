import Canon.Lemmas.TM2.Const

/-!
# Stack machines given by a table

A *table* over stacks `K`, one alphabet `A` and labels `Λ` says, for every label `ℓ`, which
stack is popped at `ℓ` and, for every outcome of the pop (a letter, or nothing when the stack is
empty), which words are then pushed on which stacks and at which label the machine goes on, if
it does not halt. Every step of the machine of a table is one such pop followed by pushes, so
that the runs of the machine are the iterates of a function `Complexity.TM2.Table.next` on pairs
of a label and the contents of the stacks; no statement of a machine has to be unfolded to
follow them.

## Main declarations

* `Complexity.TM2.Table`, `Complexity.TM2.Table.next`: tables and their step function.
* `Complexity.TM2.Table.prog`, `Complexity.TM2.Table.prog_step`, `Complexity.TM2.Table.machine`:
  the program and the machine of a table, and a step of the program in terms of `next`.
* `Complexity.TM2.Table.Runs`: a run of a given number of steps between two labels, in terms of
  the contents of the stacks.
* `Complexity.TM2.Table.aux`, `Complexity.TM2.Table.aux_outputsInTime`: the machine with its
  alphabets, and its output from a run that starts at the main label on the input and ends
  halted with the output.
-/

namespace Complexity.TM2

open Turing StateTransition TM2

/-- A table over stacks `K`, the alphabet `A` and labels `Λ`: at the label `ℓ` the stack
`stack ℓ` is popped and, when `o` is the letter found (`none` for an empty stack), the words
`(act ℓ o).1` are pushed in turn, each on its stack with its first letter on top, and the
machine goes on at the label `(act ℓ o).2`, or halts when this is `none`. -/
structure Table (K A Λ : Type) where
  /-- The stack that is popped at a label. -/
  stack : Λ → K
  /-- The words to push and the next label, for each outcome of the pop. -/
  act : Λ → Option A → List (K × List A) × Option Λ

section

variable {K A Λ : Type} [DecidableEq K]

/-- Push the words of a list in turn, each on its stack with its first letter on top. -/
def pushAll : List (K × List A) → (K → List A) → K → List A
  | [], S => S
  | w :: ws, S => pushAll ws (Function.update S w.1 (w.2 ++ S w.1))

/-- One step of a table: the label after the step, if any, and the contents of the stacks. -/
def Table.next (T : Table K A Λ) (ℓ : Λ) (S : K → List A) : Option Λ × (K → List A) :=
  ((T.act ℓ (S (T.stack ℓ)).head?).2,
    pushAll (T.act ℓ (S (T.stack ℓ)).head?).1
      (Function.update S (T.stack ℓ) (S (T.stack ℓ)).tail))

/-- The statement that pushes the words of a list in turn and continues with `q`. -/
def pushStmt : List (K × List A) → Stmt (fun _ : K => A) Λ (Option A) →
    Stmt (fun _ : K => A) Λ (Option A)
  | [], q => q
  | w :: ws, q => Stmt.pushWord (Γ := fun _ : K => A) w.1 w.2 (pushStmt ws q)

/-- Executing `pushStmt ws q` pushes the words `ws` and continues with `q`. -/
theorem stepAux_pushStmt (ws : List (K × List A)) (q : Stmt (fun _ : K => A) Λ (Option A))
    (v : Option A) (S : K → List A) :
    stepAux (pushStmt ws q) v S = stepAux q v (pushAll ws S) := by
  induction ws generalizing S with
  | nil => rfl
  | cons w ws ih =>
    rw [pushStmt, stepAux_pushWord, ih]
    rfl

variable [DecidableEq A]

/-- The statement that continues with `f o` when the register holds `o`, for `o` in a list. -/
def caseStmt (f : Option A → Stmt (fun _ : K => A) Λ (Option A)) :
    List (Option A) → Stmt (fun _ : K => A) Λ (Option A)
  | [] => Stmt.halt
  | o :: L => Stmt.branch (fun s => decide (s = o)) (f o) (caseStmt f L)

/-- Executing `caseStmt f L` with the register at a member `s` of `L` executes `f s`. -/
theorem stepAux_caseStmt (f : Option A → Stmt (fun _ : K => A) Λ (Option A))
    {L : List (Option A)} {s : Option A} (hs : s ∈ L) (S : K → List A) :
    stepAux (caseStmt f L) s S = stepAux (f s) s S := by
  induction L with
  | nil => cases hs
  | cons o L ih =>
    by_cases e : s = o
    · subst e
      simp [caseStmt, stepAux]
    · have hs' : s ∈ L := by
        rcases List.mem_cons.1 hs with rfl | h'
        · exact absurd rfl e
        · exact h'
      simp [caseStmt, stepAux, e, ih hs']

/-- The program of a table: at the label `ℓ`, pop the stack of `ℓ` into the register, and
according to the register push the words of the table, empty the register and go to the next
label or halt. -/
noncomputable def Table.prog [Fintype A] (T : Table K A Λ) :
    Λ → Stmt (fun _ : K => A) Λ (Option A) :=
  fun ℓ => Stmt.pop (T.stack ℓ) (fun _ o => o)
    (caseStmt (fun o => pushStmt (T.act ℓ o).1 (Stmt.load (fun _ => none)
      (match (T.act ℓ o).2 with
        | some ℓ' => Stmt.goto fun _ => ℓ'
        | none => Stmt.halt))) Finset.univ.toList)

variable [Fintype K] [Fintype A] [Fintype Λ]

/-- The machine of a table, with input stack `k₀`, output stack `k₁` and main label `main`. All
its stacks are over `A`; its state is a register for the letter popped last, which is empty
whenever a statement begins or ends. -/
noncomputable def Table.machine (T : Table K A Λ) (k₀ k₁ : K) (main : Λ) : FinTM2 where
  K := K
  k₀ := k₀
  k₁ := k₁
  Γ := fun _ => A
  Λ := Λ
  main := main
  σ := Option A
  initialState := none
  m := T.prog

variable (T : Table K A Λ) (k₀ k₁ : K) (main : Λ)

/-- The configuration of the machine of a table at a label (or halted, for `none`), with an
empty register and given contents of the stacks. -/
def Table.cfg (l : Option Λ) (S : K → List A) : Cfg (fun _ : K => A) Λ (Option A) :=
  ⟨l, none, S⟩

omit [Fintype K] [Fintype Λ] in
/-- A step of the program of a table is a step of the table. -/
theorem Table.prog_step (ℓ : Λ) (S : K → List A) :
    TM2.step T.prog (Table.cfg (some ℓ) S) =
      some (Table.cfg (T.next ℓ S).1 (T.next ℓ S).2) := by
  change some (stepAux (T.prog ℓ) none S) = _
  congr 1
  change stepAux (caseStmt _ Finset.univ.toList) (S (T.stack ℓ)).head?
    (Function.update S (T.stack ℓ) (S (T.stack ℓ)).tail) = _
  rw [stepAux_caseStmt _ (Finset.mem_toList.2 (Finset.mem_univ _)), stepAux_pushStmt]
  unfold Table.cfg Table.next
  cases h : (T.act ℓ (S (T.stack ℓ)).head?).2 <;> simp [stepAux]

/-- `T.Runs n l S l' S'`: the machine of the table `T` goes in exactly `n` steps from the label
`l` with the stacks `S` to the label `l'` with the stacks `S'`, the register being empty at both
ends; `none` stands for the halted machine. -/
def Table.Runs (n : ℕ) (l : Option Λ) (S : K → List A) (l' : Option Λ) (S' : K → List A) :
    Prop :=
  StepsTo (TM2.step T.prog) n (Table.cfg l S) (Table.cfg l' S')

variable {T}

omit [Fintype K] [Fintype Λ] in
/-- No step: the machine stays where it is. -/
theorem Table.Runs.refl (l : Option Λ) (S : K → List A) : T.Runs 0 l S l S :=
  StepsTo.refl _ _

omit [Fintype K] [Fintype Λ] in
/-- Runs compose, and their lengths add. -/
theorem Table.Runs.trans {m n : ℕ} {l l' l'' : Option Λ} {S S' S'' : K → List A}
    (h : T.Runs m l S l' S') (h' : T.Runs n l' S' l'' S'') : T.Runs (m + n) l S l'' S'' :=
  StepsTo.trans h h'

omit [Fintype K] [Fintype Λ] in
/-- A step of the table is a run of length one. -/
theorem Table.Runs.single {ℓ : Λ} {S : K → List A} {l' : Option Λ} {S' : K → List A}
    (h : T.next ℓ S = (l', S')) : T.Runs 1 (some ℓ) S l' S' := by
  refine StepsTo.single ?_
  rw [Table.prog_step, h]

omit [Fintype K] [Fintype Λ] in
/-- A step of the table followed by a run is a run. -/
theorem Table.Runs.head {n : ℕ} {ℓ : Λ} {S : K → List A} {l' l'' : Option Λ}
    {S' S'' : K → List A} (h : T.next ℓ S = (l', S')) (h' : T.Runs n l' S' l'' S'') :
    T.Runs (n + 1) (some ℓ) S l'' S'' := by
  have := (Table.Runs.single h).trans h'
  rwa [Nat.add_comm] at this

variable (T)

/-- The initial configuration of the machine of a table: at the main label, with the input on
the input stack. -/
theorem Table.machine_initList (w : List A) :
    initList (T.machine k₀ k₁ main) w =
      Table.cfg (some main) fun k => if k = k₀ then w else [] := by
  unfold initList Table.cfg
  congr 1

/-- The halting configuration of the machine of a table: halted, with the output on the output
stack. -/
theorem Table.machine_haltList (v : List A) :
    haltList (T.machine k₀ k₁ main) v =
      Table.cfg none fun k => if k = k₁ then v else [] := by
  unfold haltList Table.cfg
  congr 1

/-- The machine of a table with its alphabets, which are both `A`. -/
noncomputable def Table.aux : TM2ComputableAux A A where
  tm := T.machine k₀ k₁ main
  inputAlphabet := Equiv.refl A
  outputAlphabet := Equiv.refl A

/-- A run of at most `t` steps of the machine of a table, from its main label with the word `w`
on the input stack and all other stacks empty, to the halted machine with the word `v` on the
output stack and all other stacks empty, shows that the machine outputs `v` on `w` within `t`
steps. -/
theorem Table.aux_outputsInTime {w v : List A} {n t : ℕ} (hn : n ≤ t)
    (h : T.Runs n (some main) (fun k => if k = k₀ then w else []) none
      fun k => if k = k₁ then v else []) :
    Nonempty (TM2OutputsInTime (T.aux k₀ k₁ main).tm
      (w.map (T.aux k₀ k₁ main).inputAlphabet.invFun)
      (some (v.map (T.aux k₀ k₁ main).outputAlphabet.invFun)) t) := by
  have e₁ : w.map (T.aux k₀ k₁ main).inputAlphabet.invFun = w := List.map_id w
  have e₂ : v.map (T.aux k₀ k₁ main).outputAlphabet.invFun = v := List.map_id v
  rw [e₁, e₂]
  refine FinTM2.nonempty_outputsInTime_iff.2 ⟨n, hn, ?_⟩
  have e₃ := T.machine_initList k₀ k₁ main w
  have e₄ := T.machine_haltList k₀ k₁ main v
  change StepsTo (TM2.step T.prog) n (initList (T.machine k₀ k₁ main) w)
    (haltList (T.machine k₀ k₁ main) v)
  rw [e₃, e₄]
  exact h

end

end Complexity.TM2

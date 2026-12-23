import Canon.Lemmas.TM2.Run
import Canon.Lemmas.TM2.Verifiers

/-!
# A stack machine that checks a satisfying assignment

A formula in conjunctive normal form is given as a list of clauses, and a clause as the list
that tells, for the variables `0, 1, 2, …` in turn, how the variable occurs in the clause: as
itself (`some true`), negated (`some false`) or not at all (`none`). The code of a formula
(`Complexity.TM2.cnfCode`) writes the clauses one after the other, each followed by an end mark.

`Complexity.TM2.cnfChecker` is started on the code of a formula, marked `Sum.inl`, followed by
certificate bits marked `Sum.inr`. It accepts, by the output `[true]`, exactly when the
certificate is no longer than the code and, read backwards as the list of the truth values of
the variables `0, 1, 2, …` (a missing value counting as false), makes every clause true; in
every case it halts after at most `5 * N + 6` steps, `N` the length of the code.
-/

namespace Complexity.TM2

open Turing StateTransition

/-- The letters in which a formula is written: `some e` for the entry `e` of a clause, `none`
for the end of a clause. -/
abbrev CnfLetter : Type := Option (Option Bool)

/-- The code of a formula in conjunctive normal form: its clauses one after the other, each
followed by an end mark. -/
def cnfCode (φ : List (List (Option Bool))) : List CnfLetter :=
  φ.flatMap fun r => r.map some ++ [none]

/-- The code of the formula without clauses is empty. -/
@[simp] theorem cnfCode_nil : cnfCode [] = [] := rfl

/-- The code of a formula begins with its first clause and an end mark. -/
theorem cnfCode_cons (r : List (Option Bool)) (φ : List (List (Option Bool))) :
    cnfCode (r :: φ) = r.map some ++ none :: cnfCode φ := by
  simp [cnfCode]

/-- A clause is shorter than the code of a formula that contains it. -/
theorem length_lt_length_cnfCode {r : List (Option Bool)} :
    ∀ {φ : List (List (Option Bool))}, r ∈ φ → r.length < (cnfCode φ).length
  | [], h => by simp at h
  | r' :: φ, h => by
    rw [cnfCode_cons, List.length_append, List.length_map, List.length_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := length_lt_length_cnfCode h
      omega

/-- Whether the clause `r` is true when the variables `0, 1, 2, …` have the values listed in `a`,
a missing value counting as false: some variable occurs in the clause with the sign of its
value. -/
def rowHolds : List Bool → List (Option Bool) → Bool
  | _, [] => false
  | a, e :: r => (e == some (a.head?.getD false)) || rowHolds a.tail r

/-- A clause is true under a list of values exactly when one of its entries is the value of its
variable. -/
theorem rowHolds_iff : ∀ (a : List Bool) (r : List (Option Bool)),
    rowHolds a r = true ↔ ∃ i : ℕ, r[i]? = some (some (a[i]?.getD false))
  | a, [] => by simp [rowHolds]
  | a, e :: r => by
    rw [rowHolds, Bool.or_eq_true, rowHolds_iff a.tail r]
    constructor
    · rintro (h | ⟨i, hi⟩)
      · refine ⟨0, ?_⟩
        have h' : e = some (a.head?.getD false) := by simpa using h
        rw [List.getElem?_cons_zero, h']
        cases a <;> rfl
      · refine ⟨i + 1, ?_⟩
        rw [List.getElem?_cons_succ, hi]
        cases a <;> simp
    · rintro ⟨i, hi⟩
      cases i with
      | zero =>
        left
        rw [List.getElem?_cons_zero] at hi
        have h' : e = some (a[0]?.getD false) := Option.some.inj hi
        rw [h']
        cases a <;> simp
      | succ i =>
        right
        refine ⟨i, ?_⟩
        rw [List.getElem?_cons_succ] at hi
        rw [hi]
        cases a <;> simp

/-- The six stacks of the checker: input, output, the formula backwards, the formula, the values
of the variables still to be read, and the values already read. -/
inductive CnfStack
  | inp
  | out
  | rev
  | frm
  | asg
  | sav
  deriving DecidableEq

instance : Fintype CnfStack :=
  ⟨{.inp, .out, .rev, .frm, .asg, .sav}, fun k => by cases k <;> decide⟩

/-- The six labels of the checker. -/
inductive CnfLabel
  | load
  | back
  | chk
  | row
  | rst
  | clr
  deriving DecidableEq

instance : Fintype CnfLabel :=
  ⟨{.load, .back, .chk, .row, .rst, .clr}, fun k => by cases k <;> decide⟩

/-- The alphabets of the checker: marked letters on the input stack, letters of the formula on
the two formula stacks, bits elsewhere. -/
abbrev cnfAlphabet : CnfStack → Type
  | .inp => CnfLetter ⊕ Bool
  | .out => Bool
  | .rev => CnfLetter
  | .frm => CnfLetter
  | .asg => Bool
  | .sav => Bool

/-- The states of the checker: a register for a letter that was popped, a register for a bit
that was popped, and a flag that says whether the clause being read is already true. -/
abbrev CnfState : Type := Option CnfLetter × Option Bool × Bool

/-- The stacks of the checker, as a record of six words. -/
def cnfStacks (i : List (CnfLetter ⊕ Bool)) (o : List Bool) (rv fr : List CnfLetter)
    (a s : List Bool) : ∀ k, List (cnfAlphabet k)
  | .inp => i
  | .out => o
  | .rev => rv
  | .frm => fr
  | .asg => a
  | .sav => s

section Stacks

variable (i i' : List (CnfLetter ⊕ Bool)) (o : List Bool) (rv fr l' : List CnfLetter)
  (a s l : List Bool)

/-- The input stack of the record. -/
@[simp] theorem cnfStacks_inp : cnfStacks i o rv fr a s .inp = i := rfl

/-- The output stack of the record. -/
@[simp] theorem cnfStacks_out : cnfStacks i o rv fr a s .out = o := rfl

/-- The stack of the formula written backwards. -/
@[simp] theorem cnfStacks_rev : cnfStacks i o rv fr a s .rev = rv := rfl

/-- The stack of the formula. -/
@[simp] theorem cnfStacks_frm : cnfStacks i o rv fr a s .frm = fr := rfl

/-- The stack of the values still to be read. -/
@[simp] theorem cnfStacks_asg : cnfStacks i o rv fr a s .asg = a := rfl

/-- The stack of the values already read. -/
@[simp] theorem cnfStacks_sav : cnfStacks i o rv fr a s .sav = s := rfl

/-- Replacing the input stack of the record. -/
@[simp] theorem update_cnfStacks_inp :
    Function.update (cnfStacks i o rv fr a s) .inp i' = cnfStacks i' o rv fr a s := by
  funext k; cases k <;> rfl

/-- Replacing the output stack of the record. -/
@[simp] theorem update_cnfStacks_out :
    Function.update (cnfStacks i o rv fr a s) .out l = cnfStacks i l rv fr a s := by
  funext k; cases k <;> rfl

/-- Replacing the stack of the formula written backwards. -/
@[simp] theorem update_cnfStacks_rev :
    Function.update (cnfStacks i o rv fr a s) .rev l' = cnfStacks i o l' fr a s := by
  funext k; cases k <;> rfl

/-- Replacing the stack of the formula. -/
@[simp] theorem update_cnfStacks_frm :
    Function.update (cnfStacks i o rv fr a s) .frm l' = cnfStacks i o rv l' a s := by
  funext k; cases k <;> rfl

/-- Replacing the stack of the values still to be read. -/
@[simp] theorem update_cnfStacks_asg :
    Function.update (cnfStacks i o rv fr a s) .asg l = cnfStacks i o rv fr l s := by
  funext k; cases k <;> rfl

/-- Replacing the stack of the values already read. -/
@[simp] theorem update_cnfStacks_sav :
    Function.update (cnfStacks i o rv fr a s) .sav l = cnfStacks i o rv fr a l := by
  funext k; cases k <;> rfl

end Stacks

/-- The statement by which the checker refuses: it halts with the flag set, which the initial
state does not have. -/
def cnfReject : TM2.Stmt cnfAlphabet CnfLabel CnfState :=
  TM2.Stmt.load (fun _ => (none, none, true)) TM2.Stmt.halt

/-- The program of the checker. On the input stack it expects the code of a formula, marked
`Sum.inl`, followed by certificate bits marked `Sum.inr`.

* `load`: move the letters of the formula to the stack `rev`, which then holds it backwards.
* `back`: move the letters on to the stack `frm`, which then holds the formula; with each letter
  moved, move one certificate bit, if there is one left, to the stack `asg`.
* `chk`: refuse if certificate bits are left.
* `row`: read the next letter of the formula. For an entry of a clause, take the next value from
  `asg`, a missing value counting as false, put it on `sav`, and set the flag if the entry is
  this value. At the end of a clause refuse if the flag is not set, and else restore the values
  by `rst`. At the end of the formula pass to `clr`.
* `rst`: move the values read back from `sav` to `asg`, and clear the flag.
* `clr`: erase the values and accept. -/
def cnfProg : CnfLabel → TM2.Stmt cnfAlphabet CnfLabel CnfState
  | .load =>
    TM2.Stmt.peek .inp (fun _ o => (o.bind Sum.getLeft?, none, false))
      (TM2.Stmt.branch (fun s => s.1.isSome)
        (TM2.Stmt.pop .inp (fun s _ => s)
          (TM2.Stmt.push .rev (fun s => s.1.getD none) (TM2.Stmt.goto fun _ => .load)))
        (TM2.Stmt.goto fun _ => .back))
  | .back =>
    TM2.Stmt.pop .rev (fun _ o => (o, none, false))
      (TM2.Stmt.branch (fun s => s.1.isSome)
        (TM2.Stmt.push .frm (fun s => s.1.getD none)
          (TM2.Stmt.pop .inp (fun s o => (s.1, o.bind Sum.getRight?, false))
            (TM2.Stmt.branch (fun s => s.2.1.isSome)
              (TM2.Stmt.push .asg (fun s => s.2.1.getD false) (TM2.Stmt.goto fun _ => .back))
              (TM2.Stmt.goto fun _ => .back))))
        (TM2.Stmt.goto fun _ => .chk))
  | .chk =>
    TM2.Stmt.pop .inp (fun _ o => (none, none, o.isSome))
      (TM2.Stmt.branch (fun s => s.2.2) cnfReject (TM2.Stmt.goto fun _ => .row))
  | .row =>
    TM2.Stmt.pop .frm (fun s o => (o, none, s.2.2))
      (TM2.Stmt.branch (fun s => s.1.isSome)
        (TM2.Stmt.branch (fun s => (s.1.getD none).isSome)
          (TM2.Stmt.pop .asg
            (fun s o => (s.1, o, s.2.2 || ((s.1.getD none).getD none == some (o.getD false))))
            (TM2.Stmt.branch (fun s => s.2.1.isSome)
              (TM2.Stmt.push .sav (fun s => s.2.1.getD false) (TM2.Stmt.goto fun _ => .row))
              (TM2.Stmt.goto fun _ => .row)))
          (TM2.Stmt.branch (fun s => s.2.2) (TM2.Stmt.goto fun _ => .rst) cnfReject))
        (TM2.Stmt.goto fun _ => .clr))
  | .rst =>
    TM2.Stmt.pop .sav (fun _ o => (none, o, false))
      (TM2.Stmt.branch (fun s => s.2.1.isSome)
        (TM2.Stmt.push .asg (fun s => s.2.1.getD false) (TM2.Stmt.goto fun _ => .rst))
        (TM2.Stmt.goto fun _ => .row))
  | .clr =>
    TM2.Stmt.pop .asg (fun _ o => (none, o, false))
      (TM2.Stmt.branch (fun s => s.2.1.isSome)
        (TM2.Stmt.goto fun _ => .clr)
        (TM2.Stmt.push .out (fun _ => true)
          (TM2.Stmt.load (fun _ => (none, none, false)) TM2.Stmt.halt)))

section Steps

variable (st : CnfState) (i : List (CnfLetter ⊕ Bool)) (rv fr : List CnfLetter)
  (a s : List Bool)

/-- `load` moves a letter of the formula to the stack `rev`. -/
theorem cnfProg_load_inl (g : CnfLetter) :
    TM2.step cnfProg ⟨some .load, st, cnfStacks (Sum.inl g :: i) [] rv fr a s⟩ =
      some ⟨some .load, (some g, none, false), cnfStacks i [] (g :: rv) fr a s⟩ := by
  simp [TM2.step, TM2.stepAux, cnfProg]

/-- `load` passes to `back` at the first certificate bit. -/
theorem cnfProg_load_inr (b : Bool) :
    TM2.step cnfProg ⟨some .load, st, cnfStacks (Sum.inr b :: i) [] rv fr a s⟩ =
      some ⟨some .back, (none, none, false), cnfStacks (Sum.inr b :: i) [] rv fr a s⟩ := by
  simp [TM2.step, TM2.stepAux, cnfProg]

/-- `load` passes to `back` at the end of the input. -/
theorem cnfProg_load_nil :
    TM2.step cnfProg ⟨some .load, st, cnfStacks [] [] rv fr a s⟩ =
      some ⟨some .back, (none, none, false), cnfStacks [] [] rv fr a s⟩ := by
  simp [TM2.step, TM2.stepAux, cnfProg]

/-- `back` moves a letter of the formula and a certificate bit. -/
theorem cnfProg_back_cons_inr (g : CnfLetter) (b : Bool) :
    TM2.step cnfProg ⟨some .back, st, cnfStacks (Sum.inr b :: i) [] (g :: rv) fr a s⟩ =
      some ⟨some .back, (some g, some b, false), cnfStacks i [] rv (g :: fr) (b :: a) s⟩ := by
  simp [TM2.step, TM2.stepAux, cnfProg]

/-- `back` moves a letter of the formula when the certificate is exhausted. -/
theorem cnfProg_back_cons_nil (g : CnfLetter) :
    TM2.step cnfProg ⟨some .back, st, cnfStacks [] [] (g :: rv) fr a s⟩ =
      some ⟨some .back, (some g, none, false), cnfStacks [] [] rv (g :: fr) a s⟩ := by
  simp [TM2.step, TM2.stepAux, cnfProg]

/-- `back` passes to `chk` when the formula is moved. -/
theorem cnfProg_back_nil :
    TM2.step cnfProg ⟨some .back, st, cnfStacks i [] [] fr a s⟩ =
      some ⟨some .chk, (none, none, false), cnfStacks i [] [] fr a s⟩ := by
  simp [TM2.step, TM2.stepAux, cnfProg]

/-- `chk` refuses a certificate bit that is left. -/
theorem cnfProg_chk_cons (y : CnfLetter ⊕ Bool) :
    TM2.step cnfProg ⟨some .chk, st, cnfStacks (y :: i) [] rv fr a s⟩ =
      some ⟨none, (none, none, true), cnfStacks i [] rv fr a s⟩ := by
  simp [TM2.step, TM2.stepAux, cnfProg, cnfReject]

/-- `chk` passes to `row` when the input is exhausted. -/
theorem cnfProg_chk_nil :
    TM2.step cnfProg ⟨some .chk, st, cnfStacks [] [] rv fr a s⟩ =
      some ⟨some .row, (none, none, false), cnfStacks [] [] rv fr a s⟩ := by
  simp [TM2.step, TM2.stepAux, cnfProg]

/-- `row` compares an entry of a clause with the next value. -/
theorem cnfProg_row_entry_cons (e : Option Bool) (b : Bool) :
    TM2.step cnfProg ⟨some .row, st, cnfStacks i [] rv (some e :: fr) (b :: a) s⟩ =
      some ⟨some .row, (some (some e), some b, st.2.2 || (e == some b)),
        cnfStacks i [] rv fr a (b :: s)⟩ := by
  simp [TM2.step, TM2.stepAux, cnfProg]

/-- `row` compares an entry of a clause with the value false when no value is left. -/
theorem cnfProg_row_entry_nil (e : Option Bool) :
    TM2.step cnfProg ⟨some .row, st, cnfStacks i [] rv (some e :: fr) [] s⟩ =
      some ⟨some .row, (some (some e), none, st.2.2 || (e == some false)),
        cnfStacks i [] rv fr [] s⟩ := by
  simp [TM2.step, TM2.stepAux, cnfProg]

/-- `row` passes to `rst` at the end of a clause that is true. -/
theorem cnfProg_row_sep_true (x : Option CnfLetter) (y : Option Bool) :
    TM2.step cnfProg ⟨some .row, (x, y, true), cnfStacks i [] rv (none :: fr) a s⟩ =
      some ⟨some .rst, (some none, none, true), cnfStacks i [] rv fr a s⟩ := by
  simp [TM2.step, TM2.stepAux, cnfProg]

/-- `row` refuses at the end of a clause that is not true. -/
theorem cnfProg_row_sep_false (x : Option CnfLetter) (y : Option Bool) :
    TM2.step cnfProg ⟨some .row, (x, y, false), cnfStacks i [] rv (none :: fr) a s⟩ =
      some ⟨none, (none, none, true), cnfStacks i [] rv fr a s⟩ := by
  simp [TM2.step, TM2.stepAux, cnfProg, cnfReject]

/-- `row` passes to `clr` at the end of the formula. -/
theorem cnfProg_row_nil :
    TM2.step cnfProg ⟨some .row, st, cnfStacks i [] rv [] a s⟩ =
      some ⟨some .clr, (none, none, st.2.2), cnfStacks i [] rv [] a s⟩ := by
  simp [TM2.step, TM2.stepAux, cnfProg]

/-- `rst` moves a value back. -/
theorem cnfProg_rst_cons (b : Bool) :
    TM2.step cnfProg ⟨some .rst, st, cnfStacks i [] rv fr a (b :: s)⟩ =
      some ⟨some .rst, (none, some b, false), cnfStacks i [] rv fr (b :: a) s⟩ := by
  simp [TM2.step, TM2.stepAux, cnfProg]

/-- `rst` passes to `row`, the flag cleared, when all values are moved back. -/
theorem cnfProg_rst_nil :
    TM2.step cnfProg ⟨some .rst, st, cnfStacks i [] rv fr a []⟩ =
      some ⟨some .row, (none, none, false), cnfStacks i [] rv fr a []⟩ := by
  simp [TM2.step, TM2.stepAux, cnfProg]

/-- `clr` erases a value. -/
theorem cnfProg_clr_cons (b : Bool) :
    TM2.step cnfProg ⟨some .clr, st, cnfStacks i [] rv fr (b :: a) s⟩ =
      some ⟨some .clr, (none, some b, false), cnfStacks i [] rv fr a s⟩ := by
  simp [TM2.step, TM2.stepAux, cnfProg]

/-- `clr` accepts when the values are erased. -/
theorem cnfProg_clr_nil :
    TM2.step cnfProg ⟨some .clr, st, cnfStacks i [] rv fr [] s⟩ =
      some ⟨none, (none, none, false), cnfStacks i [true] rv fr [] s⟩ := by
  simp [TM2.step, TM2.stepAux, cnfProg]

end Steps

section Loops

variable (i : List (CnfLetter ⊕ Bool)) (rv fr : List CnfLetter) (a s : List Bool)

/-- `load` moves a block of letters of the formula to the stack `rev`, one per step. -/
theorem cnfProg_load_loop (x : List CnfLetter) : ∀ (st : CnfState) (rv : List CnfLetter),
    ∃ st', StepsTo (TM2.step cnfProg) x.length
      ⟨some .load, st, cnfStacks (x.map Sum.inl ++ i) [] rv fr a s⟩
      ⟨some .load, st', cnfStacks i [] (x.reverse ++ rv) fr a s⟩ := by
  induction x with
  | nil => exact fun st rv => ⟨st, StepsTo.refl _ _⟩
  | cons g x ih =>
    intro st rv
    obtain ⟨st', h⟩ := ih (some g, none, false) (g :: rv)
    refine ⟨st', ?_⟩
    have h' := StepsTo.head (cnfProg_load_inl st (x.map Sum.inl ++ i) rv fr a s g) h
    simpa using h'

/-- `load` passes to `back` when only certificate bits are left. -/
theorem cnfProg_load_end (st : CnfState) (w : List Bool) :
    TM2.step cnfProg ⟨some .load, st, cnfStacks (w.map Sum.inr) [] rv fr a s⟩ =
      some ⟨some .back, (none, none, false), cnfStacks (w.map Sum.inr) [] rv fr a s⟩ := by
  cases w with
  | nil => exact cnfProg_load_nil st rv fr a s
  | cons y w => exact cnfProg_load_inr st _ rv fr a s y

/-- `back` moves the letters of the formula from `rev` to `frm`, one per step, and with each of
them one certificate bit, as long as there is one, to `asg`. -/
theorem cnfProg_back_loop : ∀ (y : List CnfLetter) (w : List Bool) (st : CnfState)
    (fr : List CnfLetter) (a : List Bool),
    ∃ st', StepsTo (TM2.step cnfProg) y.length
      ⟨some .back, st, cnfStacks (w.map Sum.inr) [] y fr a s⟩
      ⟨some .back, st', cnfStacks ((w.drop y.length).map Sum.inr) [] [] (y.reverse ++ fr)
        ((w.take y.length).reverse ++ a) s⟩
  | [], w, st, fr, a => ⟨st, by simpa using StepsTo.refl _ _⟩
  | g :: y, [], st, fr, a => by
    obtain ⟨st', h⟩ := cnfProg_back_loop y [] (some g, none, false) (g :: fr) a
    refine ⟨st', ?_⟩
    have h' := StepsTo.head (cnfProg_back_cons_nil st y fr a s g) h
    simpa using h'
  | g :: y, b :: w, st, fr, a => by
    obtain ⟨st', h⟩ := cnfProg_back_loop y w (some g, some b, false) (g :: fr) (b :: a)
    refine ⟨st', ?_⟩
    have h' := StepsTo.head (cnfProg_back_cons_inr st (w.map Sum.inr) y fr a s g b) h
    simpa using h'

/-- `row` reads the entries of a clause, one per step: the values of its variables pass from
`asg` to `sav`, and the flag is set if one of the entries is the value of its variable. -/
theorem cnfProg_row_loop : ∀ (r : List (Option Bool)) (st : CnfState) (a s : List Bool),
    ∃ st' : CnfState, st'.2.2 = (st.2.2 || rowHolds a r) ∧
      StepsTo (TM2.step cnfProg) r.length
        ⟨some .row, st, cnfStacks i [] rv (r.map some ++ fr) a s⟩
        ⟨some .row, st', cnfStacks i [] rv fr (a.drop r.length)
          ((a.take r.length).reverse ++ s)⟩
  | [], st, a, s => ⟨st, by simp [rowHolds], by simpa using StepsTo.refl _ _⟩
  | e :: r, st, [], s => by
    obtain ⟨st', hf, h⟩ := cnfProg_row_loop r (some (some e), none, st.2.2 || (e == some false))
      [] s
    refine ⟨st', ?_, ?_⟩
    · rw [hf]
      simp [rowHolds, Bool.or_assoc]
    · have h' := StepsTo.head (cnfProg_row_entry_nil st i rv (r.map some ++ fr) s e) h
      simpa using h'
  | e :: r, st, b :: a, s => by
    obtain ⟨st', hf, h⟩ := cnfProg_row_loop r (some (some e), some b, st.2.2 || (e == some b))
      a (b :: s)
    refine ⟨st', ?_, ?_⟩
    · rw [hf]
      simp [rowHolds, Bool.or_assoc]
    · have h' := StepsTo.head (cnfProg_row_entry_cons st i rv (r.map some ++ fr) a s e b) h
      simpa using h'

/-- `rst` moves a block of values back from `sav` to `asg`, one per step. -/
theorem cnfProg_rst_loop (w : List Bool) : ∀ (st : CnfState) (a : List Bool),
    ∃ st', StepsTo (TM2.step cnfProg) w.length
      ⟨some .rst, st, cnfStacks i [] rv fr a (w ++ s)⟩
      ⟨some .rst, st', cnfStacks i [] rv fr (w.reverse ++ a) s⟩ := by
  induction w with
  | nil => exact fun st a => ⟨st, StepsTo.refl _ _⟩
  | cons d w ih =>
    intro st a
    obtain ⟨st', h⟩ := ih (none, some d, false) (d :: a)
    refine ⟨st', ?_⟩
    have h' := StepsTo.head (cnfProg_rst_cons st i rv fr a (w ++ s) d) h
    simpa using h'

/-- `clr` erases the values and accepts. -/
theorem cnfProg_clr_loop (w : List Bool) : ∀ st : CnfState,
    StepsTo (TM2.step cnfProg) (w.length + 1) ⟨some .clr, st, cnfStacks i [] rv fr w s⟩
      ⟨none, (none, none, false), cnfStacks i [true] rv fr [] s⟩ := by
  induction w with
  | nil => exact fun st => StepsTo.single (cnfProg_clr_nil st i rv fr s)
  | cons d w ih => exact fun st => StepsTo.head (cnfProg_clr_cons st i rv fr w s d) (ih _)

end Loops

section Runs

/-- The accepting configuration of the checker: no label, the initial state, the output `true`
and all other stacks empty. -/
def cnfAccept : TM2.Cfg cnfAlphabet CnfLabel CnfState :=
  ⟨none, (none, none, false), cnfStacks [] [true] [] [] [] []⟩

/-- From the configuration `c₀` the program reaches, within `B` steps, a configuration without
label, and this is the accepting configuration exactly when `P` holds. -/
def CnfHalts (B : ℕ) (c₀ : TM2.Cfg cnfAlphabet CnfLabel CnfState) (P : Prop) : Prop :=
  ∃ k ≤ B, ∃ cfg : TM2.Cfg cnfAlphabet CnfLabel CnfState, cfg.l = none ∧
    StepsTo (TM2.step cnfProg) k c₀ cfg ∧ (cfg = cnfAccept ↔ P)

/-- A run that ends by refusing. -/
theorem CnfHalts.of_reject {j : ℕ} {c₀ : TM2.Cfg cnfAlphabet CnfLabel CnfState}
    {S : ∀ k, List (cnfAlphabet k)}
    (h : StepsTo (TM2.step cnfProg) j c₀ ⟨none, (none, none, true), S⟩) :
    CnfHalts j c₀ False :=
  ⟨j, le_rfl, _, rfl, h, iff_of_false (fun e => by cases congrArg TM2.Cfg.var e) id⟩

/-- A run that ends by accepting. -/
theorem CnfHalts.of_accept {j : ℕ} {c₀ : TM2.Cfg cnfAlphabet CnfLabel CnfState}
    (h : StepsTo (TM2.step cnfProg) j c₀ cnfAccept) : CnfHalts j c₀ True :=
  ⟨j, le_rfl, _, rfl, h, iff_of_true rfl trivial⟩

/-- A run may be extended backwards. -/
theorem CnfHalts.of_stepsTo {j B : ℕ} {c₀ c₁ : TM2.Cfg cnfAlphabet CnfLabel CnfState}
    {P : Prop} (h : StepsTo (TM2.step cnfProg) j c₀ c₁) (h' : CnfHalts B c₁ P) :
    CnfHalts (j + B) c₀ P := by
  obtain ⟨k, hk, cfg, hcfg, hrun, hP⟩ := h'
  exact ⟨j + k, Nat.add_le_add_left hk j, cfg, hcfg, h.trans hrun, hP⟩

/-- The bound and the condition of a run may be replaced. -/
theorem CnfHalts.mono {B B' : ℕ} {c₀ : TM2.Cfg cnfAlphabet CnfLabel CnfState} {P P' : Prop}
    (h : CnfHalts B c₀ P) (hB : B ≤ B') (hP : P ↔ P') : CnfHalts B' c₀ P' := by
  obtain ⟨k, hk, cfg, hcfg, hrun, hP'⟩ := h
  exact ⟨k, hk.trans hB, cfg, hcfg, hrun, hP'.trans hP⟩

/-- From `row`, with the flag cleared, the formula `φ` on its stack and the values `a`: the
program halts within `2 * N + |a| + 2` steps, `N` the length of the code of `φ`, and it accepts
exactly when every clause of `φ` is true under `a`. -/
theorem cnfProg_rows_run (a : List Bool) : ∀ (φ : List (List (Option Bool))) (st : CnfState),
    st.2.2 = false →
    CnfHalts (2 * (cnfCode φ).length + a.length + 2)
      ⟨some .row, st, cnfStacks [] [] [] (cnfCode φ) a []⟩ (∀ r ∈ φ, rowHolds a r = true)
  | [], st, _ => by
    have h := (StepsTo.single (cnfProg_row_nil st [] [] a [])).trans
      (cnfProg_clr_loop [] [] [] [] a _)
    exact (CnfHalts.of_accept h).mono (by simp; omega) (by simp)
  | r :: φ, st, hst => by
    obtain ⟨⟨x, y, f⟩, hf, h₁⟩ := cnfProg_row_loop [] [] (none :: cnfCode φ) r st a []
    rw [hst, Bool.false_or] at hf
    change f = rowHolds a r at hf
    rw [← cnfCode_cons] at h₁
    rw [List.append_nil] at h₁
    cases hr : rowHolds a r with
    | false =>
      rw [hr] at hf
      subst hf
      have h₂ := h₁.trans (StepsTo.single (cnfProg_row_sep_false [] [] (cnfCode φ) _ _ x y))
      refine (CnfHalts.of_reject h₂).mono ?_ (iff_of_false id ?_)
      · rw [cnfCode_cons, List.length_append, List.length_map, List.length_cons]
        omega
      · intro hall
        have := hall r List.mem_cons_self
        rw [hr] at this
        exact Bool.false_ne_true this
    | true =>
      rw [hr] at hf
      subst hf
      obtain ⟨s₃, h₃⟩ := cnfProg_rst_loop [] [] (cnfCode φ) [] (a.take r.length).reverse
        (some none, none, true) (a.drop r.length)
      rw [List.reverse_reverse, List.take_append_drop, List.append_nil] at h₃
      have h₄ := ((h₁.trans (StepsTo.single (cnfProg_row_sep_true [] [] (cnfCode φ) _ _ x y))).trans
        h₃).trans (StepsTo.single (cnfProg_rst_nil s₃ [] [] (cnfCode φ) a))
      refine (CnfHalts.of_stepsTo h₄ (cnfProg_rows_run a φ (none, none, false) rfl)).mono ?_ ?_
      · rw [cnfCode_cons, List.length_append, List.length_map, List.length_cons,
          List.length_reverse, List.length_take]
        omega
      · constructor
        · intro hall r' hr'
          rcases List.mem_cons.1 hr' with rfl | hr'
          · exact hr
          · exact hall r' hr'
        · intro hall r' hr'
          exact hall r' (List.mem_cons_of_mem _ hr')

/-- The run of the program on the code of the formula `φ` followed by the certificate `w`: it
halts within `5 * N + 6` steps, `N` the length of the code, and it accepts exactly when `w` is
no longer than the code and every clause of `φ` is true under the values `w`, read backwards. -/
theorem cnfProg_run (φ : List (List (Option Bool))) (w : List Bool) :
    CnfHalts (5 * (cnfCode φ).length + 6)
      ⟨some .load, (none, none, false),
        cnfStacks ((cnfCode φ).map Sum.inl ++ w.map Sum.inr) [] [] [] [] []⟩
      (w.length ≤ (cnfCode φ).length ∧ ∀ r ∈ φ, rowHolds w.reverse r = true) := by
  obtain ⟨s₀, h₀⟩ := cnfProg_load_loop (w.map Sum.inr) [] [] [] (cnfCode φ) (none, none, false) []
  rw [List.append_nil] at h₀
  have h₁ := h₀.trans (StepsTo.single (cnfProg_load_end (cnfCode φ).reverse [] [] [] s₀ w))
  obtain ⟨s₂, h₂⟩ := cnfProg_back_loop [] (cnfCode φ).reverse w (none, none, false) [] []
  rw [List.reverse_reverse, List.append_nil, List.append_nil, List.length_reverse] at h₂
  have h₃ := (h₁.trans h₂).trans (StepsTo.single (cnfProg_back_nil s₂ _ (cnfCode φ) _ []))
  cases hd : w.drop (cnfCode φ).length with
  | cons y rest =>
    rw [hd] at h₃
    have h₄ := h₃.trans (StepsTo.single (cnfProg_chk_cons _ _ [] (cnfCode φ) _ [] (Sum.inr y)))
    refine (CnfHalts.of_reject h₄).mono (by omega) (iff_of_false id ?_)
    rintro ⟨hlen, -⟩
    rw [List.drop_eq_nil_of_le hlen] at hd
    cases hd
  | nil =>
    have hlen : w.length ≤ (cnfCode φ).length := List.drop_eq_nil_iff.1 hd
    rw [hd, List.take_of_length_le hlen] at h₃
    have h₄ := h₃.trans (StepsTo.single (cnfProg_chk_nil _ [] (cnfCode φ) w.reverse []))
    refine (CnfHalts.of_stepsTo h₄ (cnfProg_rows_run w.reverse φ (none, none, false) rfl)).mono
      ?_ ?_
    · rw [List.length_reverse]
      omega
    · exact ⟨fun h => ⟨hlen, h⟩, fun h => h.2⟩

end Runs

section Machine

/-- The checker of satisfying assignments: the machine with six stacks and the program
`cnfProg`. Started on the code of a formula in conjunctive normal form, marked `Sum.inl`,
followed by certificate bits marked `Sum.inr`, it outputs `true` exactly when the certificate,
read backwards, lists values of the variables under which every clause is true, and is no
longer than the code. -/
abbrev cnfChecker : FinTM2 where
  K := CnfStack
  k₀ := .inp
  k₁ := .out
  Γ := cnfAlphabet
  Λ := CnfLabel
  main := .load
  σ := CnfState
  initialState := (none, none, false)
  Γk₀Fin := inferInstanceAs (Fintype (CnfLetter ⊕ Bool))
  m := cnfProg

/-- The initial configuration of the checker. -/
theorem cnfChecker_initList (w : List (CnfLetter ⊕ Bool)) :
    initList cnfChecker w = ⟨some .load, (none, none, false), cnfStacks w [] [] [] [] []⟩ := by
  unfold initList
  congr 1
  funext k
  cases k with
  | inp => exact FinTM2.initList_stk_k₀ cnfChecker w
  | out => exact FinTM2.initList_stk_of_ne cnfChecker w (k := .out) (by decide)
  | rev => exact FinTM2.initList_stk_of_ne cnfChecker w (k := .rev) (by decide)
  | frm => exact FinTM2.initList_stk_of_ne cnfChecker w (k := .frm) (by decide)
  | asg => exact FinTM2.initList_stk_of_ne cnfChecker w (k := .asg) (by decide)
  | sav => exact FinTM2.initList_stk_of_ne cnfChecker w (k := .sav) (by decide)

/-- The halting configuration of the checker with output `true` is the accepting configuration
of its program. -/
theorem cnfChecker_haltList : haltList cnfChecker [true] = cnfAccept := by
  unfold haltList cnfAccept
  congr 1
  funext k
  cases k with
  | inp => exact FinTM2.haltList_stk_of_ne cnfChecker [true] (k := .inp) (by decide)
  | out => exact FinTM2.haltList_stk_k₁ cnfChecker [true]
  | rev => exact FinTM2.haltList_stk_of_ne cnfChecker [true] (k := .rev) (by decide)
  | frm => exact FinTM2.haltList_stk_of_ne cnfChecker [true] (k := .frm) (by decide)
  | asg => exact FinTM2.haltList_stk_of_ne cnfChecker [true] (k := .asg) (by decide)
  | sav => exact FinTM2.haltList_stk_of_ne cnfChecker [true] (k := .sav) (by decide)

/-- The run of the checker on the code of the formula `φ` followed by the certificate `w`: it
reaches a configuration without label within `5 * N + 6` steps, `N` the length of the code, and
this configuration carries the output `true` exactly when `w` is no longer than the code and
every clause of `φ` is true under the values `w`, read backwards. -/
theorem cnfChecker_run (φ : List (List (Option Bool))) (w : List Bool) :
    ∃ k ≤ 5 * (cnfCode φ).length + 6, ∃ cfg : cnfChecker.Cfg, cfg.l = none ∧
      StepsTo cnfChecker.step k
        (initList cnfChecker ((cnfCode φ).map Sum.inl ++ w.map Sum.inr)) cfg ∧
      (cfg = haltList cnfChecker [true] ↔
        w.length ≤ (cnfCode φ).length ∧ ∀ r ∈ φ, rowHolds w.reverse r = true) := by
  rw [cnfChecker_initList, cnfChecker_haltList]
  exact cnfProg_run φ w

/-- The checker of satisfying assignments, bundled with its alphabets. -/
abbrev cnfCheckerAux : TM2ComputableAux (CnfLetter ⊕ Bool) Bool :=
  ⟨cnfChecker, Equiv.refl (CnfLetter ⊕ Bool), Equiv.refl Bool⟩

end Machine

end Complexity.TM2

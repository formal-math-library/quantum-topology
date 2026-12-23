import Canon.Lemmas.TM2.Run
import Mathlib.Data.Nat.Bits

/-!
# Four small stack machines: constants, mirror image, binary successor, doubling

* `Turing.FinTM2.constComputer αΓ w` pops its input until the input stack is empty and then
  writes the fixed word `w` on its output stack. On an input of length `n` it halts after exactly
  `n + 1` steps, so every constant function is computable in polynomial (indeed linear) time.
* `Turing.FinTM2.reverseComputer a₀` moves its input letter by letter to its output stack: it
  outputs the mirror image of a word of length `n` after exactly `n + 1` steps.
* `Turing.FinTM2.succComputer` adds one to a binary numeral, written from the least significant
  bit, within `2 * n + 2` steps; it works in place, on one stack that is both its input stack and
  its output stack, and counts the carried letters on a second stack.
* `Turing.FinTM2.doubleComputer A` writes `2 ^ n` letters on an input of `n` letters: a machine
  that halts on every input but not within polynomial time.

## Main declarations

* `Turing.TM2.Stmt.pushWord`: a statement that pushes a whole word.
* `Turing.FinTM2.constComputer`, `Turing.FinTM2.constAux`: the machine, bare and with its
  alphabets; `Turing.FinTM2.constComputer_stepsTo`: its run.
* `Turing.FinTM2.reverseComputer`, `Turing.FinTM2.reverseAux`,
  `Turing.FinTM2.reverseAux_outputsInTime`.
* `Turing.FinTM2.succBits`, `Turing.FinTM2.bits_succ`: the successor on lists of binary digits.
* `Turing.FinTM2.succComputer`, `Turing.FinTM2.succAux`, `Turing.FinTM2.succAux_outputsInTime`.
* `Turing.FinTM2.doubleComputer`, `Turing.FinTM2.doubleAux`, `Turing.FinTM2.doubleAux_outputs`.
-/

namespace Turing.TM2

variable {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}

/-- The statement that pushes the word `w` onto the stack `k`, last letter first, so that the
first letter of `w` ends on top, and then continues with `q`. -/
def Stmt.pushWord (k : K) : List (Γ k) → Stmt Γ Λ σ → Stmt Γ Λ σ
  | [], q => q
  | x :: xs, q => Stmt.pushWord k xs (Stmt.push k (fun _ => x) q)

/-- Executing `pushWord k w q` puts `w` on top of the stack `k` and continues with `q`. -/
theorem stepAux_pushWord (k : K) (w : List (Γ k)) (q : Stmt Γ Λ σ) (v : σ)
    (S : ∀ k, List (Γ k)) :
    stepAux (Stmt.pushWord k w q) v S = stepAux q v (Function.update S k (w ++ S k)) := by
  induction w generalizing q S with
  | nil => simp [Stmt.pushWord]
  | cons x xs ih => simp [Stmt.pushWord, ih]

end Turing.TM2

namespace Turing.FinTM2

open StateTransition TM2

/-- The machine with an input stack over `αΓ` and an output stack over `βΓ` that pops its input
until it is exhausted and then writes the fixed word `w`. Its state remembers whether the last
pop found a letter. -/
def constComputer (αΓ : Type) [Fintype αΓ] {βΓ : Type} (w : List βΓ) : FinTM2 where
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
    (Stmt.branch id (Stmt.goto fun _ => ()) (Stmt.pushWord true w Stmt.halt))

variable {αΓ : Type} [Fintype αΓ] {βΓ : Type} (w : List βΓ)

/-- The configuration of `constComputer` in its erasing loop, with state `b` and the word `l`
left on the input stack. -/
def constCfg (b : Bool) (l : List αΓ) : (constComputer αΓ w).Cfg :=
  ⟨some (), b, fun k => match k with
    | false => l
    | true => []⟩

/-- The initial configuration of `constComputer` is the loop configuration on the input. -/
theorem constComputer_initList (l : List αΓ) :
    initList (constComputer αΓ w) l = constCfg w false l := by
  unfold initList constCfg
  congr 1
  funext k
  cases k <;> rfl

/-- The halting configuration of `constComputer` with output `w`, stack by stack. -/
theorem constComputer_haltList :
    haltList (constComputer αΓ w) w = ⟨none, false, fun k => match k with
      | false => []
      | true => w⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

/-- With a letter on the input stack, `constComputer` pops it and stays in its loop. -/
theorem constComputer_step_cons (b : Bool) (x : αΓ) (l : List αΓ) :
    (constComputer αΓ w).step (constCfg w b (x :: l)) = some (constCfg w true l) := by
  simp only [FinTM2.step, constCfg, TM2.step, constComputer, TM2.stepAux]
  simp
  congr 2
  funext k
  cases k <;> rfl

/-- With an empty input stack, `constComputer` writes `w` and halts. -/
theorem constComputer_step_nil (b : Bool) :
    (constComputer αΓ w).step (constCfg w b []) = some (haltList (constComputer αΓ w) w) := by
  rw [constComputer_haltList]
  simp only [FinTM2.step, constCfg, TM2.step, constComputer, TM2.stepAux]
  simp
  erw [stepAux_pushWord]
  simp only [stepAux]
  congr 2
  funext k
  cases k
  · rfl
  · exact List.append_nil w

/-- From its loop with `l` on the input stack, `constComputer` halts with output `w` after
exactly `l.length + 1` steps. -/
theorem constComputer_stepsTo_of_cfg (b : Bool) (l : List αΓ) :
    StepsTo (constComputer αΓ w).step (l.length + 1) (constCfg w b l)
      (haltList (constComputer αΓ w) w) := by
  induction l generalizing b with
  | nil => exact StepsTo.single (constComputer_step_nil w b)
  | cons x l ih => exact StepsTo.head (constComputer_step_cons w b x l) (ih true)

/-- On the input `l`, `constComputer` halts with output `w` after exactly `l.length + 1` steps. -/
theorem constComputer_stepsTo (l : List αΓ) :
    StepsTo (constComputer αΓ w).step (l.length + 1) (initList (constComputer αΓ w) l)
      (haltList (constComputer αΓ w) w) := by
  rw [constComputer_initList]
  exact constComputer_stepsTo_of_cfg w false l

/-- On the input `l`, `constComputer` outputs `w` within `l.length + 1` steps. -/
def constComputerOutputsInTime (l : List αΓ) :
    TM2OutputsInTime (constComputer αΓ w) l (some w) (l.length + 1) :=
  ⟨⟨l.length + 1, constComputer_stepsTo w l⟩, le_rfl⟩

/-- `constComputer` with its input and output alphabets, which are `αΓ` and `βΓ` themselves. -/
def constAux (αΓ : Type) [Fintype αΓ] {βΓ : Type} (w : List βΓ) : TM2ComputableAux αΓ βΓ where
  tm := constComputer αΓ w
  inputAlphabet := Equiv.refl αΓ
  outputAlphabet := Equiv.refl βΓ

/-- In terms of the alphabets `αΓ` and `βΓ`: on the input `l`, the machine `constAux αΓ w`
outputs `w` within `l.length + 1` steps. -/
theorem constAux_outputsInTime (l : List αΓ) :
    Nonempty (TM2OutputsInTime (constAux αΓ w).tm (l.map (constAux αΓ w).inputAlphabet.invFun)
      (some (w.map (constAux αΓ w).outputAlphabet.invFun)) (l.length + 1)) := by
  have h : Nonempty (TM2OutputsInTime (constComputer αΓ w) l (some w) (l.length + 1)) :=
    ⟨constComputerOutputsInTime w l⟩
  have e₁ : l.map (constAux αΓ w).inputAlphabet.invFun = l := List.map_id l
  have e₂ : w.map (constAux αΓ w).outputAlphabet.invFun = w := List.map_id w
  rw [e₁, e₂]
  exact h

end Turing.FinTM2

namespace Turing.FinTM2

open StateTransition TM2

section Reverse

variable {A : Type}

/-- The two stacks of a machine with an input stack `false` and an output stack `true` over the
same alphabet: `i` on the input stack and `o` on the output stack. -/
def pairStk (i o : List A) : Bool → List A
  | false => i
  | true => o

/-- The input stack of `pairStk i o`. -/
@[simp] theorem pairStk_false (i o : List A) : pairStk i o false = i := rfl

/-- The output stack of `pairStk i o`. -/
@[simp] theorem pairStk_true (i o : List A) : pairStk i o true = o := rfl

/-- Replacing the input stack. -/
@[simp] theorem update_pairStk_false (i i' o : List A) :
    Function.update (pairStk i o) false i' = pairStk i' o := by
  funext k; cases k <;> rfl

/-- Replacing the output stack. -/
@[simp] theorem update_pairStk_true (i o o' : List A) :
    Function.update (pairStk i o) true o' = pairStk i o' := by
  funext k; cases k <;> rfl

/-- The machine that moves its input, letter by letter, to its output stack: it outputs the
mirror image of its input. Its state holds the letter that is being moved; the letter `a₀` is
never written. -/
abbrev reverseComputer [Fintype A] (a₀ : A) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun _ => A
  Λ := Unit
  main := ()
  σ := Option A
  initialState := none
  Γk₀Fin := (inferInstance : Fintype A)
  m := fun _ => Stmt.pop false (fun _ o => o)
    (Stmt.branch Option.isSome (Stmt.push true (fun s => s.getD a₀) (Stmt.goto fun _ => ()))
      Stmt.halt)

variable [Fintype A] (a₀ : A)

/-- The initial configuration of `reverseComputer`. -/
theorem reverseComputer_initList (w : List A) :
    initList (reverseComputer a₀) w = ⟨some (), none, pairStk w []⟩ := by
  unfold initList
  congr 1
  funext k
  cases k <;> rfl

/-- The halting configurations of `reverseComputer`. -/
theorem reverseComputer_haltList (v : List A) :
    haltList (reverseComputer a₀) v = ⟨none, none, pairStk [] v⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

/-- With a letter on the input stack, `reverseComputer` moves it to the output stack. -/
theorem reverseComputer_step_cons (s : Option A) (a : A) (i o : List A) :
    (reverseComputer a₀).step ⟨some (), s, pairStk (a :: i) o⟩ =
      some ⟨some (), some a, pairStk i (a :: o)⟩ := by
  simp [FinTM2.step, TM2.step, TM2.stepAux]
  rfl

/-- With an empty input stack, `reverseComputer` halts. -/
theorem reverseComputer_step_nil (s : Option A) (o : List A) :
    (reverseComputer a₀).step ⟨some (), s, pairStk [] o⟩ =
      some (haltList (reverseComputer a₀) o) := by
  rw [reverseComputer_haltList]
  simp [FinTM2.step, TM2.step, TM2.stepAux]
  rfl

/-- From its loop with `i` on the input stack and `o` on the output stack, `reverseComputer`
halts with output `i.reverse ++ o` after exactly `i.length + 1` steps. -/
theorem reverseComputer_stepsTo_of_cfg (s : Option A) (i o : List A) :
    StepsTo (reverseComputer a₀).step (i.length + 1) ⟨some (), s, pairStk i o⟩
      (haltList (reverseComputer a₀) (i.reverse ++ o)) := by
  induction i generalizing s o with
  | nil => exact StepsTo.single (reverseComputer_step_nil a₀ s o)
  | cons a i ih =>
    rw [List.reverse_cons, List.append_assoc]
    exact StepsTo.head (reverseComputer_step_cons a₀ s a i o) (ih (some a) (a :: o))

/-- On the input `w`, `reverseComputer` halts with output `w.reverse` after exactly
`w.length + 1` steps. -/
theorem reverseComputer_stepsTo (w : List A) :
    StepsTo (reverseComputer a₀).step (w.length + 1) (initList (reverseComputer a₀) w)
      (haltList (reverseComputer a₀) w.reverse) := by
  rw [reverseComputer_initList]
  have h := reverseComputer_stepsTo_of_cfg a₀ none w []
  rwa [List.append_nil] at h

/-- `reverseComputer` with its input and output alphabets, which are both `A`. -/
def reverseAux (a₀ : A) : TM2ComputableAux A A where
  tm := reverseComputer a₀
  inputAlphabet := Equiv.refl A
  outputAlphabet := Equiv.refl A

/-- In terms of the alphabets: on the input `w`, the machine `reverseAux a₀` outputs `w.reverse`
within `w.length + 1` steps. -/
theorem reverseAux_outputsInTime (w : List A) :
    Nonempty (TM2OutputsInTime (reverseAux a₀).tm (w.map (reverseAux a₀).inputAlphabet.invFun)
      (some (w.reverse.map (reverseAux a₀).outputAlphabet.invFun)) (w.length + 1)) := by
  have e₁ : w.map (reverseAux a₀).inputAlphabet.invFun = w := List.map_id w
  have e₂ : w.reverse.map (reverseAux a₀).outputAlphabet.invFun = w.reverse := List.map_id _
  rw [e₁, e₂]
  exact nonempty_outputsInTime_iff.2 ⟨_, le_rfl, reverseComputer_stepsTo a₀ w⟩

end Reverse

section Succ

/-- The successor on binary numerals written from the least significant bit: leading letters
`true` become `false`, and the first letter `false`, or the end of the word, becomes `true`. -/
def succBits : List Bool → List Bool
  | [] => [true]
  | false :: l => true :: l
  | true :: l => false :: succBits l

/-- `succBits` is the successor on the binary digits of a natural number. -/
theorem bits_succ (n : ℕ) : (n + 1).bits = succBits n.bits := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    · obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
      · have hm : m ≠ 0 := by omega
        rw [Nat.bit1_bits, Nat.bit0_bits m hm]
        rfl
      · have e : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
        rw [e, Nat.bit0_bits (m + 1) (by omega), Nat.bit1_bits, ih m (by omega)]
        rfl

/-- The machine that adds one to a binary numeral in place: its input stack is its output
stack. At the label `false` it pops letters `true`, counting them on a second stack, until it
meets a letter `false` or the end of the word, where it pushes `true`. At the label `true` it
pushes one letter `false` for every counted letter. -/
abbrev succComputer : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := false
  Γ := fun _ => Bool
  Λ := Bool
  main := false
  σ := Option Bool
  initialState := none
  Γk₀Fin := (inferInstance : Fintype Bool)
  m := fun l => match l with
    | false => Stmt.pop false (fun _ o => o)
        (Stmt.branch (fun s => s == some true)
          (Stmt.push true (fun _ => true) (Stmt.goto fun _ => false))
          (Stmt.push false (fun _ => true) (Stmt.goto fun _ => true)))
    | true => Stmt.pop true (fun _ o => o)
        (Stmt.branch Option.isSome
          (Stmt.push false (fun _ => false) (Stmt.goto fun _ => true))
          Stmt.halt)

/-- The initial configuration of `succComputer`. -/
theorem succComputer_initList (w : List Bool) :
    initList succComputer w = ⟨some false, none, pairStk w []⟩ := by
  unfold initList
  congr 1
  funext k
  cases k <;> rfl

/-- The halting configurations of `succComputer`. -/
theorem succComputer_haltList (v : List Bool) :
    haltList succComputer v = ⟨none, none, pairStk v []⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

/-- First loop, a letter `true`: it is popped and counted. -/
theorem succComputer_step_true (s : Option Bool) (l c : List Bool) :
    succComputer.step ⟨some false, s, pairStk (true :: l) c⟩ =
      some ⟨some false, some true, pairStk l (true :: c)⟩ := by
  simp [FinTM2.step, TM2.step, TM2.stepAux]
  rfl

/-- First loop, a letter `false`: it becomes `true`, and the second loop starts. -/
theorem succComputer_step_false (s : Option Bool) (l c : List Bool) :
    succComputer.step ⟨some false, s, pairStk (false :: l) c⟩ =
      some ⟨some true, some false, pairStk (true :: l) c⟩ := by
  simp [FinTM2.step, TM2.step, TM2.stepAux]
  rfl

/-- First loop, the end of the word: a letter `true` is written, and the second loop starts. -/
theorem succComputer_step_nil (s : Option Bool) (c : List Bool) :
    succComputer.step ⟨some false, s, pairStk [] c⟩ =
      some ⟨some true, none, pairStk [true] c⟩ := by
  simp [FinTM2.step, TM2.step, TM2.stepAux]
  rfl

/-- Second loop, a counted letter: a letter `false` is written. -/
theorem succComputer_step_restore (s : Option Bool) (b : Bool) (l c : List Bool) :
    succComputer.step ⟨some true, s, pairStk l (b :: c)⟩ =
      some ⟨some true, some b, pairStk (false :: l) c⟩ := by
  simp [FinTM2.step, TM2.step, TM2.stepAux]
  rfl

/-- Second loop, nothing counted is left: the machine halts. -/
theorem succComputer_step_done (s : Option Bool) (l : List Bool) :
    succComputer.step ⟨some true, s, pairStk l []⟩ = some (haltList succComputer l) := by
  rw [succComputer_haltList]
  simp [FinTM2.step, TM2.step, TM2.stepAux]
  rfl

/-- The second loop writes one letter `false` for every counted letter and halts. -/
theorem succComputer_stepsTo_restore (s : Option Bool) (l c : List Bool) :
    StepsTo succComputer.step (c.length + 1) ⟨some true, s, pairStk l c⟩
      (haltList succComputer (List.replicate c.length false ++ l)) := by
  induction c generalizing s l with
  | nil => exact StepsTo.single (succComputer_step_done s l)
  | cons b c ih =>
    have h := ih (some b) (false :: l)
    have e : List.replicate (b :: c).length false ++ l =
        List.replicate c.length false ++ false :: l := by
      rw [List.length_cons, List.replicate_succ', List.append_assoc]
      rfl
    rw [e]
    exact StepsTo.head (succComputer_step_restore s b l c) h

/-- From its first loop with `l` on the main stack and `c` counted letters, `succComputer` halts
within `2 * l.length + c.length + 2` steps with `c.length` letters `false` followed by
`succBits l`. -/
theorem succComputer_stepsTo_of_cfg (s : Option Bool) (l c : List Bool) :
    ∃ n, n ≤ 2 * l.length + c.length + 2 ∧
      StepsTo succComputer.step n ⟨some false, s, pairStk l c⟩
        (haltList succComputer (List.replicate c.length false ++ succBits l)) := by
  induction l generalizing s c with
  | nil =>
    exact ⟨1 + (c.length + 1), by simp; omega,
      (StepsTo.single (succComputer_step_nil s c)).trans
        (succComputer_stepsTo_restore none [true] c)⟩
  | cons b l ih =>
    cases b
    · exact ⟨1 + (c.length + 1), by simp; omega,
        (StepsTo.single (succComputer_step_false s l c)).trans
          (succComputer_stepsTo_restore (some false) (true :: l) c)⟩
    · obtain ⟨n, hn, h⟩ := ih (some true) (true :: c)
      refine ⟨n + 1, by simp at hn ⊢; omega, ?_⟩
      have e : List.replicate c.length false ++ succBits (true :: l) =
          List.replicate (true :: c).length false ++ succBits l := by
        rw [List.length_cons, List.replicate_succ', List.append_assoc]
        rfl
      rw [e]
      exact StepsTo.head (succComputer_step_true s l c) h

/-- `succComputer` with its alphabets. -/
def succAux : TM2ComputableAux Bool Bool where
  tm := succComputer
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool

/-- In terms of the alphabets: on the word `l`, the machine `succAux` outputs `succBits l`
within `2 * l.length + 2` steps. -/
theorem succAux_outputsInTime (l : List Bool) :
    Nonempty (TM2OutputsInTime succAux.tm (l.map succAux.inputAlphabet.invFun)
      (some ((succBits l).map succAux.outputAlphabet.invFun)) (2 * l.length + 2)) := by
  have e₁ : l.map succAux.inputAlphabet.invFun = l := List.map_id l
  have e₂ : (succBits l).map succAux.outputAlphabet.invFun = succBits l := List.map_id _
  rw [e₁, e₂]
  obtain ⟨n, hn, h⟩ := succComputer_stepsTo_of_cfg none l []
  rw [← succComputer_initList, List.length_nil, List.replicate_zero, List.nil_append] at h
  exact nonempty_outputsInTime_iff.2 ⟨n, by simpa using hn, h⟩

end Succ

section Double

/-- The alphabets of `doubleComputer`: the input stack `none` over `A`, the output stack
`some true` and the work stack `some false` over `Bool`. -/
abbrev doubleΓ (A : Type) : Option Bool → Type
  | none => A
  | some _ => Bool

variable {A : Type}

/-- The stacks of `doubleComputer`: `i` on the input stack, `o` on the output stack and `t` on
the work stack. -/
def doubleStk (i : List A) (o t : List Bool) : ∀ k, List (doubleΓ A k)
  | none => i
  | some true => o
  | some false => t

/-- The input stack of `doubleStk i o t`. -/
@[simp] theorem doubleStk_none (i : List A) (o t : List Bool) : doubleStk i o t none = i := rfl

/-- The output stack of `doubleStk i o t`. -/
@[simp] theorem doubleStk_true (i : List A) (o t : List Bool) :
    doubleStk i o t (some true) = o := rfl

/-- The work stack of `doubleStk i o t`. -/
@[simp] theorem doubleStk_false (i : List A) (o t : List Bool) :
    doubleStk i o t (some false) = t := rfl

/-- Replacing the input stack. -/
@[simp] theorem update_doubleStk_none (i i' : List A) (o t : List Bool) :
    Function.update (doubleStk i o t) none i' = doubleStk i' o t := by
  funext k; rcases k with _ | _ | _ <;> rfl

/-- Replacing the output stack. -/
@[simp] theorem update_doubleStk_true (i : List A) (o o' t : List Bool) :
    Function.update (doubleStk i o t) (some true) o' = doubleStk i o' t := by
  funext k; rcases k with _ | _ | _ <;> rfl

/-- Replacing the work stack. -/
@[simp] theorem update_doubleStk_false (i : List A) (o t t' : List Bool) :
    Function.update (doubleStk i o t) (some false) t' = doubleStk i o t' := by
  funext k; rcases k with _ | _ | _ <;> rfl

/-- The machine that writes `2 ^ n` letters `true` on an input of `n` letters. Its output stack
holds one letter less than a power of two. For each input letter (label `none`) it moves the
output stack to the work stack, two letters for one and one more at the end (label
`some false`), and moves the work stack back (label `some true`); when the input is exhausted it
adds the missing letter. Its state records whether the last pop found a letter. -/
abbrev doubleComputer (A : Type) [Fintype A] : FinTM2 where
  K := Option Bool
  k₀ := none
  k₁ := some true
  Γ := doubleΓ A
  Λ := Option Bool
  main := none
  σ := Bool
  initialState := false
  Γk₀Fin := (inferInstance : Fintype A)
  m := fun l => match l with
    | none => Stmt.pop none (fun _ o => o.isSome)
        (Stmt.branch id (Stmt.goto fun _ => some false)
          (Stmt.push (some true) (fun _ => true) Stmt.halt))
    | some false => Stmt.pop (some true) (fun _ o => o.isSome)
        (Stmt.branch id
          (Stmt.push (some false) (fun _ => true)
            (Stmt.push (some false) (fun _ => true) (Stmt.goto fun _ => some false)))
          (Stmt.push (some false) (fun _ => true) (Stmt.goto fun _ => some true)))
    | some true => Stmt.pop (some false) (fun _ o => o.isSome)
        (Stmt.branch id (Stmt.push (some true) (fun _ => true) (Stmt.goto fun _ => some true))
          (Stmt.goto fun _ => none))

variable [Fintype A]

/-- The initial configuration of `doubleComputer`. -/
theorem doubleComputer_initList (w : List A) :
    initList (doubleComputer A) w = ⟨some none, false, doubleStk w [] []⟩ := by
  unfold initList
  congr 1
  funext k
  rcases k with _ | _ | _ <;> rfl

/-- The halting configurations of `doubleComputer`. -/
theorem doubleComputer_haltList (v : List Bool) :
    haltList (doubleComputer A) v = ⟨none, false, doubleStk [] v []⟩ := by
  unfold haltList
  congr 1
  funext k
  rcases k with _ | _ | _ <;> rfl

/-- Reading an input letter starts a doubling round. -/
theorem doubleComputer_step_read (s : Bool) (x : A) (i : List A) (o t : List Bool) :
    (doubleComputer A).step ⟨some none, s, doubleStk (x :: i) o t⟩ =
      some ⟨some (some false), true, doubleStk i o t⟩ := by
  simp [FinTM2.step, TM2.step, TM2.stepAux]
  rfl

/-- At the end of the input the missing letter is added and the machine halts. -/
theorem doubleComputer_step_done (s : Bool) (o : List Bool) :
    (doubleComputer A).step ⟨some none, s, doubleStk [] o []⟩ =
      some (haltList (doubleComputer A) (true :: o)) := by
  rw [doubleComputer_haltList]
  simp [FinTM2.step, TM2.step, TM2.stepAux]
  rfl

/-- Doubling, a letter on the output stack: two letters go to the work stack. -/
theorem doubleComputer_step_double (s b : Bool) (i : List A) (o t : List Bool) :
    (doubleComputer A).step ⟨some (some false), s, doubleStk i (b :: o) t⟩ =
      some ⟨some (some false), true, doubleStk i o (true :: true :: t)⟩ := by
  simp [FinTM2.step, TM2.step, TM2.stepAux]
  rfl

/-- Doubling, the output stack is empty: one more letter goes to the work stack. -/
theorem doubleComputer_step_double_nil (s : Bool) (i : List A) (t : List Bool) :
    (doubleComputer A).step ⟨some (some false), s, doubleStk i [] t⟩ =
      some ⟨some (some true), false, doubleStk i [] (true :: t)⟩ := by
  simp [FinTM2.step, TM2.step, TM2.stepAux]
  rfl

/-- Moving back, a letter on the work stack: it goes to the output stack. -/
theorem doubleComputer_step_back (s b : Bool) (i : List A) (o t : List Bool) :
    (doubleComputer A).step ⟨some (some true), s, doubleStk i o (b :: t)⟩ =
      some ⟨some (some true), true, doubleStk i (true :: o) t⟩ := by
  simp [FinTM2.step, TM2.step, TM2.stepAux]
  rfl

/-- Moving back, the work stack is empty: the next input letter is read. -/
theorem doubleComputer_step_back_nil (s : Bool) (i : List A) (o : List Bool) :
    (doubleComputer A).step ⟨some (some true), s, doubleStk i o []⟩ =
      some ⟨some none, false, doubleStk i o []⟩ := by
  simp [FinTM2.step, TM2.step, TM2.stepAux]
  rfl

/-- The doubling loop. -/
theorem doubleComputer_stepsTo_double (s : Bool) (i : List A) (a t : ℕ) :
    StepsTo (doubleComputer A).step (a + 1)
      ⟨some (some false), s, doubleStk i (List.replicate a true) (List.replicate t true)⟩
      ⟨some (some true), false, doubleStk i [] (List.replicate (t + 2 * a + 1) true)⟩ := by
  induction a generalizing s t with
  | zero => exact StepsTo.single (doubleComputer_step_double_nil s i _)
  | succ a ih =>
    have h := ih true (t + 2)
    have e : t + 2 * (a + 1) + 1 = t + 2 + 2 * a + 1 := by ring
    rw [e]
    exact StepsTo.head (doubleComputer_step_double s true i _ _) h

/-- The loop that moves the work stack back. -/
theorem doubleComputer_stepsTo_back (s : Bool) (i : List A) (a t : ℕ) :
    StepsTo (doubleComputer A).step (t + 1)
      ⟨some (some true), s, doubleStk i (List.replicate a true) (List.replicate t true)⟩
      ⟨some none, false, doubleStk i (List.replicate (a + t) true) []⟩ := by
  induction t generalizing s a with
  | zero => exact StepsTo.single (doubleComputer_step_back_nil s i _)
  | succ t ih =>
    have h := ih true (a + 1)
    have e : a + (t + 1) = a + 1 + t := by ring
    rw [e]
    exact StepsTo.head (doubleComputer_step_back s true i _ _) h

/-- From `a` letters on the output stack and the word `i` still to read, `doubleComputer`
halts with `(a + 1) * 2 ^ i.length` letters. -/
theorem doubleComputer_exists_stepsTo_of_cfg (s : Bool) (i : List A) (a : ℕ) :
    ∃ n, StepsTo (doubleComputer A).step n
      ⟨some none, s, doubleStk i (List.replicate a true) []⟩
      (haltList (doubleComputer A) (List.replicate ((a + 1) * 2 ^ i.length) true)) := by
  induction i generalizing s a with
  | nil =>
    have h := StepsTo.single (doubleComputer_step_done (A := A) s (List.replicate a true))
    have e : (a + 1) * 2 ^ ([] : List A).length = a + 1 := by simp
    rw [e, List.replicate_succ]
    exact ⟨1, h⟩
  | cons x i ih =>
    obtain ⟨n, h⟩ := ih false (2 * a + 1)
    have h₁ := StepsTo.single (doubleComputer_step_read s x i (List.replicate a true) [])
    have h₂ := doubleComputer_stepsTo_double true i a 0
    have h₃ := doubleComputer_stepsTo_back false i 0 (0 + 2 * a + 1)
    simp only [List.replicate_zero, zero_add] at h₂ h₃
    have e : (a + 1) * 2 ^ (x :: i).length = (2 * a + 1 + 1) * 2 ^ i.length := by
      rw [List.length_cons, pow_succ]; ring
    rw [e]
    exact ⟨_, ((h₁.trans h₂).trans h₃).trans h⟩

/-- On an input of `n` letters `doubleComputer` halts with `2 ^ n` letters `true` on its output
stack. -/
theorem doubleComputer_exists_stepsTo (w : List A) :
    ∃ n, StepsTo (doubleComputer A).step n (initList (doubleComputer A) w)
      (haltList (doubleComputer A) (List.replicate (2 ^ w.length) true)) := by
  rw [doubleComputer_initList]
  have h := doubleComputer_exists_stepsTo_of_cfg false w 0
  rwa [List.replicate_zero, zero_add, one_mul] at h


/-- `doubleComputer` with its input alphabet `A` and its output alphabet `Bool`. -/
def doubleAux (A : Type) [Fintype A] : TM2ComputableAux A Bool where
  tm := doubleComputer A
  inputAlphabet := Equiv.refl A
  outputAlphabet := Equiv.refl Bool

/-- In terms of the alphabets: on an input of `n` letters the machine `doubleAux A` halts with
`2 ^ n` letters `true`; no polynomial bounds its running time, since it writes its output letter
by letter. -/
theorem doubleAux_outputs (w : List A) :
    Nonempty (TM2Outputs (doubleAux A).tm (w.map (doubleAux A).inputAlphabet.invFun)
      (some ((List.replicate (2 ^ w.length) true).map (doubleAux A).outputAlphabet.invFun))) := by
  have e₁ : w.map (doubleAux A).inputAlphabet.invFun = w := List.map_id w
  have e₂ : (List.replicate (2 ^ w.length) true).map (doubleAux A).outputAlphabet.invFun =
      List.replicate (2 ^ w.length) true := List.map_id _
  rw [e₁, e₂]
  obtain ⟨n, h⟩ := doubleComputer_exists_stepsTo w
  exact ⟨⟨n, h⟩⟩

end Double

end Turing.FinTM2

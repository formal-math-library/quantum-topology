import Canon.Lemmas.TM2.Multiplier

/-!
# A stack machine that multiplies in binary

`Turing.FinTM2.binMulComputer` is started on the binary digits of two numbers, lowest digits
first, those of the first number marked `Sum.inl` and those of the second marked `Sum.inr`: the
product code `Computability.encodingProd` of two binary numerals. It halts with the binary
numeral of the product, without a zero at the high end, within `(2 * ℓ + 3) ^ 2` steps on `ℓ`
digits.

It multiplies as one does by hand. The first factor is moved to a stack of its own. For each
digit of the second factor, lowest first, the first factor is added to the running sum where the
digit is one, and the lowest digit of the running sum, which no later addition changes, is moved
to the stack of finished digits. At the end the remaining digits of the sum follow, the zeros at
the high end are dropped, and the digits are moved to the output stack.

## Main declarations

* `Turing.FinTM2.BinMul.prog`, `Turing.FinTM2.binMulComputer`: the program and the machine.
* `Turing.FinTM2.BinMul.mulLoop`, `Turing.FinTM2.BinMul.bitsVal_reverse_mulLoop`: the digits
  that the main loop produces, and their value.
* `Turing.FinTM2.BinMul.exists_stepsTo`: the run of the machine.
* `Turing.FinTM2.binMulAux`, `Turing.FinTM2.binMulAux_outputsInTime`: the machine with its
  alphabets, and its output within the time bound.
-/

namespace Complexity.TM2

/-- The number with the digits `l` followed by the digits `l'`. -/
theorem bitsVal_append (l l' : List Bool) :
    bitsVal (l ++ l') = bitsVal l + 2 ^ l.length * bitsVal l' := by
  induction l with
  | nil => simp [bitsVal]
  | cons b l ih =>
    simp only [List.cons_append, bitsVal, ih, List.length_cons, pow_succ]
    ring

/-- A number is its lowest digit plus twice the number with the remaining digits. -/
theorem bitsVal_eq_head_add_tail (l : List Bool) :
    bitsVal l = (l.head?.getD false).toNat + 2 * bitsVal l.tail := by
  cases l <;> simp [bitsVal]

/-- A list of digits that ends with a one is the binary numeral of its number. -/
theorem bits_bitsVal_append_true (l : List Bool) :
    Nat.bits (bitsVal (l ++ [true])) = l ++ [true] := by
  induction l with
  | nil => simp [bitsVal]
  | cons b l ih =>
    have hn : bitsVal (l ++ [true]) ≠ 0 := by
      intro h0
      rw [h0] at ih
      simp at ih
    have e : bitsVal (b :: l ++ [true]) = Nat.bit b (bitsVal (l ++ [true])) := by
      rw [Nat.bit_val]
      simp only [List.cons_append, bitsVal]
      ring
    rw [e, Nat.bits_append_bit _ _ (fun h => absurd h hn), ih]
    rfl

/-- Dropping the zeros at the high end of a list of digits, given highest digit first, leaves
the binary numeral of its number. -/
theorem reverse_dropWhile_not_eq_bits (d : List Bool) :
    (d.dropWhile fun x => !x).reverse = Nat.bits (bitsVal d.reverse) := by
  induction d with
  | nil => simp [bitsVal]
  | cons x d ih =>
    cases x
    · simpa [bitsVal_append_singleton] using ih
    · simp [bits_bitsVal_append_true]

end Complexity.TM2

namespace Turing.FinTM2

open StateTransition TM2 Complexity.TM2

namespace BinMul

/-- The six stacks of the multiplication machine: input, output (which holds the running sum),
the first factor with its highest digit on top, the first factor with its lowest digit on top,
the sum being formed, and the finished low digits of the product. -/
inductive Stack
  | inp
  | out
  | a
  | b
  | t
  | d
  deriving DecidableEq

instance : Fintype Stack :=
  ⟨{.inp, .out, .a, .b, .t, .d}, fun k => by cases k <;> decide⟩

/-- The ten labels of the multiplication machine. -/
inductive Label
  | load
  | restore
  | next
  | add
  | unsum
  | shift
  | flush
  | clear
  | strip
  | emit
  deriving DecidableEq

instance : Fintype Label :=
  ⟨{.load, .restore, .next, .add, .unsum, .shift, .flush, .clear, .strip, .emit},
    fun k => by cases k <;> decide⟩

/-- The alphabets of the multiplication machine: marked bits on the input stack, bits on all
other stacks. -/
abbrev Γ : Stack → Type
  | .inp => Bool ⊕ Bool
  | .out => Bool
  | .a => Bool
  | .b => Bool
  | .t => Bool
  | .d => Bool

/-- The internal state of the multiplication machine: the last letters read from two stacks and
a carry. -/
abbrev State : Type := Option Bool × Option Bool × Bool

/-- The stacks of the multiplication machine with given contents. -/
def stk (i : List (Bool ⊕ Bool)) (o a b t d : List Bool) : ∀ k, List (Γ k)
  | .inp => i
  | .out => o
  | .a => a
  | .b => b
  | .t => t
  | .d => d

variable (i i' : List (Bool ⊕ Bool)) (o o' a a' b b' t t' d d' : List Bool)

/-- The input stack of `stk`. -/
@[simp] theorem stk_inp : stk i o a b t d .inp = i := rfl
/-- The output stack of `stk`. -/
@[simp] theorem stk_out : stk i o a b t d .out = o := rfl
/-- The stack `a` of `stk`. -/
@[simp] theorem stk_a : stk i o a b t d .a = a := rfl
/-- The stack `b` of `stk`. -/
@[simp] theorem stk_b : stk i o a b t d .b = b := rfl
/-- The stack `t` of `stk`. -/
@[simp] theorem stk_t : stk i o a b t d .t = t := rfl
/-- The stack `d` of `stk`. -/
@[simp] theorem stk_d : stk i o a b t d .d = d := rfl

/-- Replacing the input stack. -/
@[simp] theorem update_stk_inp :
    Function.update (stk i o a b t d) .inp i' = stk i' o a b t d := by
  funext k; cases k <;> rfl

/-- Replacing the output stack. -/
@[simp] theorem update_stk_out :
    Function.update (stk i o a b t d) .out o' = stk i o' a b t d := by
  funext k; cases k <;> rfl

/-- Replacing the stack `a`. -/
@[simp] theorem update_stk_a :
    Function.update (stk i o a b t d) .a a' = stk i o a' b t d := by
  funext k; cases k <;> rfl

/-- Replacing the stack `b`. -/
@[simp] theorem update_stk_b :
    Function.update (stk i o a b t d) .b b' = stk i o a b' t d := by
  funext k; cases k <;> rfl

/-- Replacing the stack `t`. -/
@[simp] theorem update_stk_t :
    Function.update (stk i o a b t d) .t t' = stk i o a b t' d := by
  funext k; cases k <;> rfl

/-- Replacing the stack `d`. -/
@[simp] theorem update_stk_d :
    Function.update (stk i o a b t d) .d d' = stk i o a b t d' := by
  funext k; cases k <;> rfl

/-- The program of the multiplication machine, label by label.

* `load`: move the digits of the first factor from the input stack to the stack `a`.
* `restore`: move the stack `a` to the stack `b`, which then holds the first factor with its
  lowest digit on top.
* `next`: read a digit of the second factor: go to `add` if it is one, to `shift` if it is zero,
  and to `flush` at the end of the input.
* `add`: add the stack `b` to the output stack, which holds the running sum, digit by digit with
  carry: the digits of the new sum go to the stack `t` and those of the first factor to `a`.
* `unsum`: move the stack `t` back to the output stack.
* `shift`: move the lowest digit of the running sum to the stack `d` of finished digits, and go
  to `restore`.
* `flush`: move the running sum to the stack `d`, which then holds the product with its highest
  digit on top.
* `clear`: empty the stack `b`.
* `strip`: drop the zeros on top of the stack `d`.
* `emit`: move the stack `d` to the output stack, reset the state and halt. -/
def prog : Label → TM2.Stmt Γ Label State
  | .load => .peek .inp (fun s o => (o.bind Sum.getLeft?, s.2))
      (.branch (fun s => s.1.isSome)
        (.pop .inp (fun s _ => s) (.push .a (fun s => s.1.getD false) (.goto fun _ => .load)))
        (.goto fun _ => .restore))
  | .restore => .pop .a (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .b (fun s => s.1.getD false) (.goto fun _ => .restore))
        (.goto fun _ => .next))
  | .next => .pop .inp (fun s o => (s.1, o.bind Sum.getRight?, false))
      (.branch (fun s => s.2.1.isSome)
        (.branch (fun s => s.2.1 == some true) (.goto fun _ => .add) (.goto fun _ => .shift))
        (.goto fun _ => .flush))
  | .add => .pop .out (fun s o => (o, s.2))
      (.pop .b (fun s o => (s.1, o, s.2.2))
        (.branch (fun s => s.1.isSome || s.2.1.isSome)
          (.push .t (fun s => s.1.getD false ^^ (s.2.1.getD false ^^ s.2.2))
            (.branch (fun s => s.2.1.isSome)
              (.push .a (fun s => s.2.1.getD false)
                (.load (fun s => (s.1, s.2.1, carryBit (s.1.getD false) (s.2.1.getD false) s.2.2))
                  (.goto fun _ => .add)))
              (.load (fun s => (s.1, s.2.1, carryBit (s.1.getD false) (s.2.1.getD false) s.2.2))
                (.goto fun _ => .add))))
          (.push .t (fun s => s.2.2) (.goto fun _ => .unsum))))
  | .unsum => .pop .t (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .out (fun s => s.1.getD false) (.goto fun _ => .unsum))
        (.goto fun _ => .shift))
  | .shift => .pop .out (fun s o => (o, s.2))
      (.push .d (fun s => s.1.getD false) (.goto fun _ => .restore))
  | .flush => .pop .out (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .d (fun s => s.1.getD false) (.goto fun _ => .flush))
        (.goto fun _ => .clear))
  | .clear => .pop .b (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome) (.goto fun _ => .clear) (.goto fun _ => .strip))
  | .strip => .pop .d (fun s o => (o, s.2))
      (.branch (fun s => s.1 == some false) (.goto fun _ => .strip)
        (.branch (fun s => s.1.isSome)
          (.push .out (fun _ => true) (.goto fun _ => .emit))
          (.load (fun _ => (none, none, false)) .halt)))
  | .emit => .pop .d (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .out (fun s => s.1.getD false) (.goto fun _ => .emit))
        (.load (fun _ => (none, none, false)) .halt))

end BinMul

/-- The machine that multiplies two numbers written in binary, lowest digits first: its input
stack holds the digits of the first number, marked `Sum.inl`, above those of the second, marked
`Sum.inr`, and it halts with the binary numeral of the product on its output stack. -/
abbrev binMulComputer : FinTM2 where
  K := BinMul.Stack
  k₀ := .inp
  k₁ := .out
  Γ := BinMul.Γ
  Λ := BinMul.Label
  main := .load
  σ := BinMul.State
  initialState := (none, none, false)
  Γk₀Fin := (inferInstance : Fintype (Bool ⊕ Bool))
  m := BinMul.prog

namespace BinMul

variable (i i' : List (Bool ⊕ Bool)) (o o' a a' b b' t t' d d' : List Bool) (s : State)

/-- The initial configuration of the multiplication machine. -/
theorem initList_eq (w : List (Bool ⊕ Bool)) :
    initList binMulComputer w = ⟨some .load, (none, none, false), stk w [] [] [] [] []⟩ := by
  unfold initList
  congr 1
  funext k
  cases k <;> rfl

/-- The halting configurations of the multiplication machine. -/
theorem haltList_eq (v : List Bool) :
    haltList binMulComputer v = ⟨none, (none, none, false), stk [] v [] [] [] []⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

/-- Loading, a digit of the first factor: it is moved to the stack `a`. -/
theorem step_load_inl (x : Bool) :
    binMulComputer.step ⟨some .load, s, stk (Sum.inl x :: i) o a b t d⟩ =
      some ⟨some .load, (some x, s.2), stk i o (x :: a) b t d⟩ := by
  simp [prog, TM2.stepAux]
  rfl

/-- Loading, a digit of the second factor: it stays, and the first factor is turned over. -/
theorem step_load_inr (y : Bool) :
    binMulComputer.step ⟨some .load, s, stk (Sum.inr y :: i) o a b t d⟩ =
      some ⟨some .restore, (none, s.2), stk (Sum.inr y :: i) o a b t d⟩ := by
  simp [prog, TM2.stepAux]
  rfl

/-- Loading, the end of the input: the first factor is turned over. -/
theorem step_load_nil :
    binMulComputer.step ⟨some .load, s, stk [] o a b t d⟩ =
      some ⟨some .restore, (none, s.2), stk [] o a b t d⟩ := by
  simp [prog, TM2.stepAux]
  rfl

/-- Turning the first factor over, a digit: it is moved from `a` to `b`. -/
theorem step_restore_cons (x : Bool) :
    binMulComputer.step ⟨some .restore, s, stk i o (x :: a) b t d⟩ =
      some ⟨some .restore, (some x, s.2), stk i o a (x :: b) t d⟩ := by
  simp [prog, TM2.stepAux]
  rfl

/-- Turning the first factor over, `a` is empty: the next digit of the second factor is read. -/
theorem step_restore_nil :
    binMulComputer.step ⟨some .restore, s, stk i o [] b t d⟩ =
      some ⟨some .next, (none, s.2), stk i o [] b t d⟩ := by
  simp [prog, TM2.stepAux]
  rfl

/-- The next digit of the second factor is one: the first factor is added, without carry. -/
theorem step_next_true :
    binMulComputer.step ⟨some .next, s, stk (Sum.inr true :: i) o a b t d⟩ =
      some ⟨some .add, (s.1, some true, false), stk i o a b t d⟩ := by
  simp [prog, TM2.stepAux]
  rfl

/-- The next digit of the second factor is zero: the running sum is only shifted. -/
theorem step_next_false :
    binMulComputer.step ⟨some .next, s, stk (Sum.inr false :: i) o a b t d⟩ =
      some ⟨some .shift, (s.1, some false, false), stk i o a b t d⟩ := by
  simp [prog, TM2.stepAux]
  rfl

/-- The second factor is exhausted: the running sum is flushed. -/
theorem step_next_nil :
    binMulComputer.step ⟨some .next, s, stk [] o a b t d⟩ =
      some ⟨some .flush, (s.1, none, false), stk [] o a b t d⟩ := by
  simp [prog, TM2.stepAux]
  rfl

/-- Adding, a digit of the sum and a digit of the first factor. -/
theorem step_add_cons_cons (x y : Bool) :
    binMulComputer.step ⟨some .add, s, stk i (x :: o) a (y :: b) t d⟩ =
      some ⟨some .add, (some x, some y, carryBit x y s.2.2),
        stk i o (y :: a) b ((x ^^ (y ^^ s.2.2)) :: t) d⟩ := by
  simp [prog, TM2.stepAux]
  rfl

/-- Adding, a digit of the sum when the first factor is exhausted. -/
theorem step_add_cons_nil (x : Bool) :
    binMulComputer.step ⟨some .add, s, stk i (x :: o) a [] t d⟩ =
      some ⟨some .add, (some x, none, x && s.2.2), stk i o a [] ((x ^^ s.2.2) :: t) d⟩ := by
  simp [prog, TM2.stepAux, carryBit]
  rfl

/-- Adding, a digit of the first factor when the sum is exhausted. -/
theorem step_add_nil_cons (y : Bool) :
    binMulComputer.step ⟨some .add, s, stk i [] a (y :: b) t d⟩ =
      some ⟨some .add, (none, some y, y && s.2.2),
        stk i [] (y :: a) b ((y ^^ s.2.2) :: t) d⟩ := by
  simp [prog, TM2.stepAux, carryBit]
  rfl

/-- Adding, both exhausted: the carry is the highest digit. -/
theorem step_add_nil_nil :
    binMulComputer.step ⟨some .add, s, stk i [] a [] t d⟩ =
      some ⟨some .unsum, (none, none, s.2.2), stk i [] a [] (s.2.2 :: t) d⟩ := by
  simp [prog, TM2.stepAux]
  rfl

/-- Moving the new sum back, a digit. -/
theorem step_unsum_cons (x : Bool) :
    binMulComputer.step ⟨some .unsum, s, stk i o a b (x :: t) d⟩ =
      some ⟨some .unsum, (some x, s.2), stk i (x :: o) a b t d⟩ := by
  simp [prog, TM2.stepAux]
  rfl

/-- Moving the new sum back, done: its lowest digit is shifted out. -/
theorem step_unsum_nil :
    binMulComputer.step ⟨some .unsum, s, stk i o a b [] d⟩ =
      some ⟨some .shift, (none, s.2), stk i o a b [] d⟩ := by
  simp [prog, TM2.stepAux]
  rfl

/-- Shifting: the lowest digit of the running sum, zero if there is none, is finished. -/
theorem step_shift :
    binMulComputer.step ⟨some .shift, s, stk i o a b t d⟩ =
      some ⟨some .restore, (o.head?, s.2), stk i o.tail a b t (o.head?.getD false :: d)⟩ := by
  simp [prog, TM2.stepAux]
  rfl

/-- Flushing, a digit of the running sum: it is finished. -/
theorem step_flush_cons (x : Bool) :
    binMulComputer.step ⟨some .flush, s, stk i (x :: o) a b t d⟩ =
      some ⟨some .flush, (some x, s.2), stk i o a b t (x :: d)⟩ := by
  simp [prog, TM2.stepAux]
  rfl

/-- Flushing, done: the first factor is cleared. -/
theorem step_flush_nil :
    binMulComputer.step ⟨some .flush, s, stk i [] a b t d⟩ =
      some ⟨some .clear, (none, s.2), stk i [] a b t d⟩ := by
  simp [prog, TM2.stepAux]
  rfl

/-- Clearing, a digit of the first factor: it is dropped. -/
theorem step_clear_cons (x : Bool) :
    binMulComputer.step ⟨some .clear, s, stk i o a (x :: b) t d⟩ =
      some ⟨some .clear, (some x, s.2), stk i o a b t d⟩ := by
  simp [prog, TM2.stepAux]
  rfl

/-- Clearing, done: the zeros at the high end are stripped. -/
theorem step_clear_nil :
    binMulComputer.step ⟨some .clear, s, stk i o a [] t d⟩ =
      some ⟨some .strip, (none, s.2), stk i o a [] t d⟩ := by
  simp [prog, TM2.stepAux]
  rfl

/-- Stripping, a zero at the high end: it is dropped. -/
theorem step_strip_false :
    binMulComputer.step ⟨some .strip, s, stk i o a b t (false :: d)⟩ =
      some ⟨some .strip, (some false, s.2), stk i o a b t d⟩ := by
  simp [prog, TM2.stepAux]
  rfl

/-- Stripping, the highest one: it is the first digit written. -/
theorem step_strip_true :
    binMulComputer.step ⟨some .strip, s, stk i o a b t (true :: d)⟩ =
      some ⟨some .emit, (some true, s.2), stk i (true :: o) a b t d⟩ := by
  simp [prog, TM2.stepAux]
  rfl

/-- Stripping, nothing is left: the product is zero, and the machine halts. -/
theorem step_strip_nil :
    binMulComputer.step ⟨some .strip, s, stk [] o [] [] [] []⟩ =
      some (haltList binMulComputer o) := by
  rw [haltList_eq]
  simp [prog, TM2.stepAux]
  rfl

/-- Writing, a digit: it is moved to the output stack. -/
theorem step_emit_cons (x : Bool) :
    binMulComputer.step ⟨some .emit, s, stk i o a b t (x :: d)⟩ =
      some ⟨some .emit, (some x, s.2), stk i (x :: o) a b t d⟩ := by
  simp [prog, TM2.stepAux]
  rfl

/-- Writing, done: the machine halts. -/
theorem step_emit_nil :
    binMulComputer.step ⟨some .emit, s, stk [] o [] [] [] []⟩ =
      some (haltList binMulComputer o) := by
  rw [haltList_eq]
  simp [prog, TM2.stepAux]
  rfl

/-- The loading loop moves the digits of the first factor to the stack `a`, highest on top. -/
theorem stepsTo_load (u v : List Bool) : ∀ (s : State) (a : List Bool),
    ∃ s', StepsTo binMulComputer.step (u.length + 1)
      ⟨some .load, s, stk (u.map Sum.inl ++ v.map Sum.inr) o a b t d⟩
      ⟨some .restore, s', stk (v.map Sum.inr) o (u.reverse ++ a) b t d⟩ := by
  induction u with
  | nil =>
    intro s a
    cases v with
    | nil => exact ⟨_, StepsTo.single (step_load_nil o a b t d s)⟩
    | cons y v => exact ⟨_, StepsTo.single (step_load_inr _ o a b t d s y)⟩
  | cons x u ih =>
    intro s a
    obtain ⟨s', h⟩ := ih (some x, s.2) (x :: a)
    refine ⟨s', ?_⟩
    have e : (x :: u).reverse ++ a = u.reverse ++ x :: a := by simp
    rw [e]
    exact StepsTo.head (step_load_inl _ o a b t d s x) h

/-- The loop that turns the first factor over, from the stack `a` to the stack `b`. -/
theorem stepsTo_restore : ∀ (a : List Bool) (s : State) (b : List Bool),
    ∃ s', StepsTo binMulComputer.step (a.length + 1)
      ⟨some .restore, s, stk i o a b t d⟩
      ⟨some .next, s', stk i o [] (a.reverse ++ b) t d⟩ := by
  intro a
  induction a with
  | nil => exact fun s b => ⟨_, StepsTo.single (step_restore_nil i o b t d s)⟩
  | cons x a ih =>
    intro s b
    obtain ⟨s', h⟩ := ih (some x, s.2) (x :: b)
    refine ⟨s', ?_⟩
    have e : (x :: a).reverse ++ b = a.reverse ++ x :: b := by simp
    rw [e]
    exact StepsTo.head (step_restore_cons i o a b t d s x) h

/-- The adding loop: the digits of the sum go to the stack `t`, highest on top, and the first
factor to the stack `a`. -/
theorem stepsTo_add : ∀ (o b : List Bool) (s : State) (a t : List Bool),
    ∃ s', StepsTo binMulComputer.step (max o.length b.length + 1)
      ⟨some .add, s, stk i o a b t d⟩
      ⟨some .unsum, s', stk i [] (b.reverse ++ a) [] ((addBits o b s.2.2).reverse ++ t) d⟩
  | [], [], s, a, t => by
    have e : (addBits [] [] s.2.2).reverse ++ t = s.2.2 :: t := by simp [addBits]
    rw [e]
    exact ⟨_, StepsTo.single (step_add_nil_nil i a t d s)⟩
  | x :: o, [], s, a, t => by
    obtain ⟨s', h⟩ := stepsTo_add o [] (some x, none, x && s.2.2) a ((x ^^ s.2.2) :: t)
    refine ⟨s', ?_⟩
    have e₁ : max (x :: o).length ([] : List Bool).length + 1 =
        max o.length ([] : List Bool).length + 1 + 1 := by simp
    have e₂ : (addBits (x :: o) [] s.2.2).reverse ++ t =
        (addBits o [] (x && s.2.2)).reverse ++ (x ^^ s.2.2) :: t := by simp [addBits]
    rw [e₁, e₂]
    exact StepsTo.head (step_add_cons_nil i o a t d s x) h
  | [], y :: b, s, a, t => by
    obtain ⟨s', h⟩ := stepsTo_add [] b (none, some y, y && s.2.2) (y :: a) ((y ^^ s.2.2) :: t)
    refine ⟨s', ?_⟩
    have e₁ : max ([] : List Bool).length (y :: b).length + 1 =
        max ([] : List Bool).length b.length + 1 + 1 := by simp
    have e₂ : (addBits [] (y :: b) s.2.2).reverse ++ t =
        (addBits [] b (y && s.2.2)).reverse ++ (y ^^ s.2.2) :: t := by simp [addBits]
    have e₃ : (y :: b).reverse ++ a = b.reverse ++ y :: a := by simp
    rw [e₁, e₂, e₃]
    exact StepsTo.head (step_add_nil_cons i a b t d s y) h
  | x :: o, y :: b, s, a, t => by
    obtain ⟨s', h⟩ := stepsTo_add o b (some x, some y, carryBit x y s.2.2) (y :: a)
      ((x ^^ (y ^^ s.2.2)) :: t)
    refine ⟨s', ?_⟩
    have e₁ : max (x :: o).length (y :: b).length + 1 = max o.length b.length + 1 + 1 := by simp
    have e₂ : (addBits (x :: o) (y :: b) s.2.2).reverse ++ t =
        (addBits o b (carryBit x y s.2.2)).reverse ++ (x ^^ (y ^^ s.2.2)) :: t := by
      simp [addBits]
    have e₃ : (y :: b).reverse ++ a = b.reverse ++ y :: a := by simp
    rw [e₁, e₂, e₃]
    exact StepsTo.head (step_add_cons_cons i o a b t d s x y) h

/-- The loop that moves the new sum from the stack `t` back to the output stack. -/
theorem stepsTo_unsum : ∀ (t : List Bool) (s : State) (o : List Bool),
    ∃ s', StepsTo binMulComputer.step (t.length + 1)
      ⟨some .unsum, s, stk i o a b t d⟩
      ⟨some .shift, s', stk i (t.reverse ++ o) a b [] d⟩ := by
  intro t
  induction t with
  | nil => exact fun s o => ⟨_, StepsTo.single (step_unsum_nil i o a b d s)⟩
  | cons x t ih =>
    intro s o
    obtain ⟨s', h⟩ := ih (some x, s.2) (x :: o)
    refine ⟨s', ?_⟩
    have e : (x :: t).reverse ++ o = t.reverse ++ x :: o := by simp
    rw [e]
    exact StepsTo.head (step_unsum_cons i o a b t d s x) h

/-- The flushing loop moves the running sum to the finished digits. -/
theorem stepsTo_flush : ∀ (o : List Bool) (s : State) (d : List Bool),
    ∃ s', StepsTo binMulComputer.step (o.length + 1)
      ⟨some .flush, s, stk i o a b t d⟩
      ⟨some .clear, s', stk i [] a b t (o.reverse ++ d)⟩ := by
  intro o
  induction o with
  | nil => exact fun s d => ⟨_, StepsTo.single (step_flush_nil i a b t d s)⟩
  | cons x o ih =>
    intro s d
    obtain ⟨s', h⟩ := ih (some x, s.2) (x :: d)
    refine ⟨s', ?_⟩
    have e : (x :: o).reverse ++ d = o.reverse ++ x :: d := by simp
    rw [e]
    exact StepsTo.head (step_flush_cons i o a b t d s x) h

/-- The clearing loop empties the stack `b`. -/
theorem stepsTo_clear : ∀ (b : List Bool) (s : State),
    ∃ s', StepsTo binMulComputer.step (b.length + 1)
      ⟨some .clear, s, stk i o a b t d⟩ ⟨some .strip, s', stk i o a [] t d⟩ := by
  intro b
  induction b with
  | nil => exact fun s => ⟨_, StepsTo.single (step_clear_nil i o a t d s)⟩
  | cons x b ih =>
    intro s
    obtain ⟨s', h⟩ := ih (some x, s.2)
    exact ⟨s', StepsTo.head (step_clear_cons i o a b t d s x) h⟩

/-- The writing loop moves the finished digits to the output stack and halts. -/
theorem stepsTo_emit : ∀ (d : List Bool) (s : State) (o : List Bool),
    StepsTo binMulComputer.step (d.length + 1)
      ⟨some .emit, s, stk [] o [] [] [] d⟩ (haltList binMulComputer (d.reverse ++ o)) := by
  intro d
  induction d with
  | nil => exact fun s o => StepsTo.single (step_emit_nil o s)
  | cons x d ih =>
    intro s o
    have h := ih (some x, s.2) (x :: o)
    have e : (x :: d).reverse ++ o = d.reverse ++ x :: o := by simp
    rw [e]
    exact StepsTo.head (step_emit_cons [] o [] [] [] d s x) h

/-- From the stripping label the machine drops the zeros at the high end, writes the remaining
digits and halts. -/
theorem stepsTo_strip : ∀ (d : List Bool) (s : State),
    ∃ n, n ≤ d.length + 1 ∧ StepsTo binMulComputer.step n
      ⟨some .strip, s, stk [] [] [] [] [] d⟩
      (haltList binMulComputer (d.dropWhile fun x => !x).reverse) := by
  intro d
  induction d with
  | nil => exact fun s => ⟨1, le_rfl, StepsTo.single (step_strip_nil [] s)⟩
  | cons x d ih =>
    intro s
    cases x
    · obtain ⟨n, hn, h⟩ := ih (some false, s.2)
      refine ⟨n + 1, by simpa using hn, ?_⟩
      have e : (false :: d).dropWhile (fun x => !x) = d.dropWhile fun x => !x := by simp
      rw [e]
      exact StepsTo.head (step_strip_false [] [] [] [] [] d s) h
    · have h := stepsTo_emit d (some true, s.2) [true]
      refine ⟨1 + (d.length + 1), by simp; omega, ?_⟩
      have e : ((true :: d).dropWhile fun x => !x).reverse = d.reverse ++ [true] := by simp
      rw [e]
      exact (StepsTo.single (step_strip_true [] [] [] [] [] d s)).trans h

/-- The running sum after the multiplier digit `y`: the first factor `u` is added when the
digit is one. -/
def roundSum (u : List Bool) (y : Bool) (acc : List Bool) : List Bool :=
  bif y then addBits acc u false else acc

/-- The digits that the main loop leaves on the stack of finished digits, highest digit on top:
for each digit of the multiplier `v`, lowest first, the first factor `u` is added to the running
sum `acc` where the digit is one, and the lowest digit of the sum is moved to `d`; at the end the
remaining digits of the sum follow. -/
def mulLoop (u : List Bool) : List Bool → List Bool → List Bool → List Bool
  | [], acc, d => acc.reverse ++ d
  | y :: v, acc, d =>
    mulLoop u v (roundSum u y acc).tail ((roundSum u y acc).head?.getD false :: d)

/-- The running sum, after its lowest digit is shifted out, is never longer than the first
factor. -/
theorem length_tail_roundSum_le (u : List Bool) (y : Bool) {acc : List Bool}
    (h : acc.length ≤ u.length) : (roundSum u y acc).tail.length ≤ u.length := by
  cases y
  · simp [roundSum]; omega
  · simp [roundSum, length_addBits, max_eq_right h]

/-- The value of the running sum after one digit of the multiplier. -/
theorem bitsVal_roundSum (u : List Bool) (y : Bool) (acc : List Bool) :
    bitsVal (roundSum u y acc) = bitsVal acc + y.toNat * bitsVal u := by
  cases y <;> simp [roundSum, bitsVal_addBits]

/-- The digits that the main loop produces are those of the finished digits plus, at their
place value, the running sum and the product of the two factors. -/
theorem bitsVal_reverse_mulLoop (u : List Bool) : ∀ v acc d : List Bool,
    bitsVal (mulLoop u v acc d).reverse =
      bitsVal d.reverse + 2 ^ d.length * (bitsVal acc + bitsVal u * bitsVal v)
  | [], acc, d => by
    simp [mulLoop, bitsVal_append, bitsVal]
  | y :: v, acc, d => by
    rw [mulLoop, bitsVal_reverse_mulLoop u v, List.reverse_cons, bitsVal_append_singleton,
      List.length_reverse, List.length_cons, pow_succ]
    have h₁ := bitsVal_eq_head_add_tail (roundSum u y acc)
    have h₂ := bitsVal_roundSum u y acc
    simp only [bitsVal]
    generalize bitsVal (roundSum u y acc).tail = T at *
    generalize ((roundSum u y acc).head?.getD false).toNat = S at *
    have h₃ : S + 2 * T = bitsVal acc + y.toNat * bitsVal u := by rw [← h₁, h₂]
    calc bitsVal d.reverse + 2 ^ d.length * S + 2 ^ d.length * 2 * (T + bitsVal u * bitsVal v)
        = bitsVal d.reverse + 2 ^ d.length * ((S + 2 * T) + 2 * (bitsVal u * bitsVal v)) := by
          ring
      _ = bitsVal d.reverse +
          2 ^ d.length * (bitsVal acc + bitsVal u * (y.toNat + 2 * bitsVal v)) := by
          rw [h₃]; ring

/-- The main loop produces at most one digit for each digit of the two factors. -/
theorem length_mulLoop_le (u : List Bool) : ∀ v acc d : List Bool, acc.length ≤ u.length →
    (mulLoop u v acc d).length ≤ v.length + u.length + d.length
  | [], acc, d, h => by simp [mulLoop]; omega
  | y :: v, acc, d, h => by
    rw [mulLoop]
    have := length_mulLoop_le u v _ ((roundSum u y acc).head?.getD false :: d)
      (length_tail_roundSum_le u y h)
    simp only [List.length_cons] at this ⊢
    omega

/-- One round of the main loop, for one digit of the multiplier. -/
theorem stepsTo_round (u : List Bool) (y : Bool) (acc : List Bool) (h : acc.length ≤ u.length)
    (s : State) :
    ∃ s' n, n ≤ 3 * u.length + 7 ∧ StepsTo binMulComputer.step n
      ⟨some .next, s, stk (Sum.inr y :: i) acc [] u [] d⟩
      ⟨some .next, s', stk i (roundSum u y acc).tail [] u []
        ((roundSum u y acc).head?.getD false :: d)⟩ := by
  cases y
  · have h₁ := StepsTo.single (step_next_false i acc [] u [] d s)
    have h₂ := StepsTo.single (step_shift i acc [] u [] d (s.1, some false, false))
    have h₃ := StepsTo.single (step_restore_nil i acc.tail u [] (acc.head?.getD false :: d)
      (acc.head?, (s.1, some false, false).2))
    exact ⟨_, _, by omega, (h₁.trans h₂).trans h₃⟩
  · rw [show roundSum u true acc = addBits acc u false from rfl]
    have h₁ := StepsTo.single (step_next_true i acc [] u [] d s)
    obtain ⟨s₂, h₂⟩ := stepsTo_add i d acc u (s.1, some true, false) [] []
    rw [List.append_nil, List.append_nil] at h₂
    obtain ⟨s₃, h₃⟩ := stepsTo_unsum i u.reverse [] d (addBits acc u false).reverse s₂ []
    rw [List.reverse_reverse, List.append_nil] at h₃
    have h₄ := StepsTo.single (step_shift i (addBits acc u false) u.reverse [] [] d s₃)
    obtain ⟨s₅, h₅⟩ := stepsTo_restore i (addBits acc u false).tail []
      ((addBits acc u false).head?.getD false :: d) u.reverse
      ((addBits acc u false).head?, s₃.2) []
    rw [List.reverse_reverse, List.append_nil] at h₅
    refine ⟨s₅, _, ?_, (((h₁.trans h₂).trans h₃).trans h₄).trans h₅⟩
    simp only [List.length_reverse, length_addBits, max_eq_right h]
    omega

/-- The main loop, for all digits of the multiplier, followed by the flushing loop. -/
theorem stepsTo_loop (u : List Bool) : ∀ (v acc : List Bool) (s : State) (d : List Bool),
    acc.length ≤ u.length →
    ∃ s' n, n ≤ v.length * (3 * u.length + 7) + u.length + 2 ∧ StepsTo binMulComputer.step n
      ⟨some .next, s, stk (v.map Sum.inr) acc [] u [] d⟩
      ⟨some .clear, s', stk [] [] [] u [] (mulLoop u v acc d)⟩
  | [], acc, s, d, h => by
    have h₁ := StepsTo.single (step_next_nil acc [] u [] d s)
    obtain ⟨s', h₂⟩ := stepsTo_flush [] [] u [] acc (s.1, none, false) d
    rw [mulLoop]
    exact ⟨s', _, by simp only [List.length_nil]; omega, h₁.trans h₂⟩
  | y :: v, acc, s, d, h => by
    obtain ⟨s₁, n₁, hn₁, h₁⟩ := stepsTo_round (v.map Sum.inr) d u y acc h s
    obtain ⟨s₂, n₂, hn₂, h₂⟩ := stepsTo_loop u v (roundSum u y acc).tail s₁
      ((roundSum u y acc).head?.getD false :: d) (length_tail_roundSum_le u y h)
    rw [mulLoop]
    refine ⟨s₂, n₁ + n₂, ?_, h₁.trans h₂⟩
    have e : (y :: v).length * (3 * u.length + 7) =
        v.length * (3 * u.length + 7) + (3 * u.length + 7) := by
      rw [List.length_cons]; ring
    rw [e]
    omega

/-- On the marked digits of two numbers, lowest digits first, the multiplication machine halts
with the binary numeral of the product, within a number of steps quadratic in the length of its
input. -/
theorem exists_stepsTo (u v : List Bool) :
    ∃ n, n ≤ (2 * (u.length + v.length) + 3) ^ 2 ∧ StepsTo binMulComputer.step n
      (initList binMulComputer (u.map Sum.inl ++ v.map Sum.inr))
      (haltList binMulComputer (Nat.bits (bitsVal u * bitsVal v))) := by
  rw [initList_eq]
  obtain ⟨s₁, h₁⟩ := stepsTo_load [] [] [] [] u v (none, none, false) []
  rw [List.append_nil] at h₁
  obtain ⟨s₂, h₂⟩ := stepsTo_restore (v.map Sum.inr) [] [] [] u.reverse s₁ []
  rw [List.reverse_reverse, List.append_nil] at h₂
  obtain ⟨s₃, n₃, hn₃, h₃⟩ := stepsTo_loop u v [] s₂ [] (Nat.zero_le _)
  obtain ⟨s₄, h₄⟩ := stepsTo_clear [] [] [] [] (mulLoop u v [] []) u s₃
  obtain ⟨n₅, hn₅, h₅⟩ := stepsTo_strip (mulLoop u v [] []) s₄
  have e : bitsVal ([] : List Bool).reverse +
      2 ^ ([] : List Bool).length * (bitsVal [] + bitsVal u * bitsVal v) =
        bitsVal u * bitsVal v := by
    simp [bitsVal]
  rw [reverse_dropWhile_not_eq_bits, bitsVal_reverse_mulLoop, e] at h₅
  refine ⟨_, ?_, (((h₁.trans h₂).trans h₃).trans h₄).trans h₅⟩
  have hl := length_mulLoop_le u v [] [] (Nat.zero_le _)
  simp only [List.length_reverse, List.length_nil] at hl ⊢
  nlinarith [Nat.zero_le (u.length * v.length), Nat.zero_le (u.length * u.length),
    Nat.zero_le (v.length * v.length)]

end BinMul

/-- The multiplication machine with its alphabets: marked bits in, bits out. -/
def binMulAux : TM2ComputableAux (Bool ⊕ Bool) Bool where
  tm := binMulComputer
  inputAlphabet := Equiv.refl (Bool ⊕ Bool)
  outputAlphabet := Equiv.refl Bool

/-- In terms of the alphabets: on the digits of two numbers, lowest first, those of the first
number marked `Sum.inl` and those of the second marked `Sum.inr`, the machine `binMulAux` outputs
the binary numeral of the product within `(2 * ℓ + 3) ^ 2` steps, where `ℓ` is the number of
digits given. -/
theorem binMulAux_outputsInTime (u v : List Bool) :
    Nonempty (TM2OutputsInTime binMulAux.tm
      ((u.map Sum.inl ++ v.map Sum.inr).map binMulAux.inputAlphabet.invFun)
      (some ((Nat.bits (bitsVal u * bitsVal v)).map binMulAux.outputAlphabet.invFun))
      ((2 * (u.length + v.length) + 3) ^ 2)) := by
  have e₁ : (u.map Sum.inl ++ v.map Sum.inr).map binMulAux.inputAlphabet.invFun =
      u.map Sum.inl ++ v.map Sum.inr := List.map_id _
  have e₂ : (Nat.bits (bitsVal u * bitsVal v)).map binMulAux.outputAlphabet.invFun =
      Nat.bits (bitsVal u * bitsVal v) := List.map_id _
  rw [e₁, e₂]
  obtain ⟨n, hn, h⟩ := BinMul.exists_stepsTo u v
  exact nonempty_outputsInTime_iff.2 ⟨n, hn, h⟩

end Turing.FinTM2

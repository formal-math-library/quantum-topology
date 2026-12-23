import Canon.Lemmas.TM2.Run
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Size

/-!
# A stack machine that checks a factorisation in binary

`Complexity.TM2.mulChecker` is started on the binary digits of a number, lowest first, marked
`Sum.inl`, followed by certificate bits marked `Sum.inr`. With `k` the number of digits, it
accepts, by the output `[true]`, exactly when the certificate lists `k - 1` pairs of bits that
are the digits of two numbers whose product is the number given; in every case it halts after
at most `9 * k * k + 2` steps. It multiplies as one does by hand: for each digit of the first
factor, highest first, the running product is doubled and the second factor is added where the
digit is one.

Since a number with `k` digits is a product of two numbers greater than one exactly when it is a
product of two numbers with at most `k - 1` digits (`exists_pairs_iff_composite`), the machine
verifies that a number written in binary is composite.
-/

namespace Complexity.TM2

open Turing StateTransition

section Digits

/-- The number whose binary digits, lowest first, are `l`. -/
def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * bitsVal l

/-- The carry of three binary digits. -/
def carryBit (x y c : Bool) : Bool :=
  (x && y) || (x && c) || (y && c)

/-- Binary addition with carry, lowest digit first: the digits of the sum, one more than the
longer summand has. -/
def addBits : List Bool → List Bool → Bool → List Bool
  | [], [], c => [c]
  | x :: u, [], c => (x ^^ c) :: addBits u [] (x && c)
  | [], y :: v, c => (y ^^ c) :: addBits [] v (y && c)
  | x :: u, y :: v, c => (x ^^ (y ^^ c)) :: addBits u v (carryBit x y c)

/-- `addBits` adds. -/
theorem bitsVal_addBits : ∀ (u v : List Bool) (c : Bool),
    bitsVal (addBits u v c) = bitsVal u + bitsVal v + c.toNat
  | [], [], c => by simp [addBits, bitsVal]
  | x :: u, [], c => by
    have ih := bitsVal_addBits u [] (x && c)
    simp only [addBits, bitsVal] at ih ⊢
    rw [ih]
    cases x <;> cases c <;> simp <;> omega
  | [], y :: v, c => by
    have ih := bitsVal_addBits [] v (y && c)
    simp only [addBits, bitsVal] at ih ⊢
    rw [ih]
    cases y <;> cases c <;> simp <;> omega
  | x :: u, y :: v, c => by
    have ih := bitsVal_addBits u v (carryBit x y c)
    simp only [addBits, bitsVal] at ih ⊢
    rw [ih]
    cases x <;> cases y <;> cases c <;> simp [carryBit] <;> omega

/-- The sum has one digit more than the longer summand. -/
theorem length_addBits : ∀ (u v : List Bool) (c : Bool),
    (addBits u v c).length = max u.length v.length + 1
  | [], [], c => by simp [addBits]
  | x :: u, [], c => by
    rw [addBits, List.length_cons, length_addBits u [] (x && c)]
    simp
  | [], y :: v, c => by
    rw [addBits, List.length_cons, length_addBits [] v (y && c)]
    simp
  | x :: u, y :: v, c => by
    rw [addBits, List.length_cons, length_addBits u v (carryBit x y c)]
    simp

/-- A number with `n` binary digits is less than `2 ^ n`. -/
theorem bitsVal_lt : ∀ l : List Bool, bitsVal l < 2 ^ l.length
  | [] => by simp [bitsVal]
  | b :: l => by
    have ih := bitsVal_lt l
    rw [bitsVal, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

/-- Zeros at the end do not change the number. -/
theorem bitsVal_append_replicate (l : List Bool) (n : ℕ) :
    bitsVal (l ++ List.replicate n false) = bitsVal l := by
  induction l with
  | nil =>
    induction n with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ, bitsVal] using ih
  | cons b l ih => simp [bitsVal, ih]

/-- A further digit at the high end adds its place value. -/
theorem bitsVal_append_singleton (l : List Bool) (d : Bool) :
    bitsVal (l ++ [d]) = bitsVal l + 2 ^ l.length * d.toNat := by
  induction l with
  | nil => simp [bitsVal]
  | cons b l ih =>
    simp only [List.cons_append, bitsVal, ih, List.length_cons, pow_succ]
    ring

/-- The number with the binary digits of `n` is `n`. -/
theorem bitsVal_bits (n : ℕ) : bitsVal (Nat.bits n) = n := by
  have h : ∀ l : List Bool, bitsVal l = Nat.ofDigits 2 (l.map fun b => bif b then 1 else 0) := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => cases b <;> simp [bitsVal, Nat.ofDigits_cons, ih]
  rw [h, ← Nat.digits_two_eq_bits, Nat.ofDigits_digits]

end Digits

/-- The eight stacks of the multiplication checker: input, output, the number, a spare stack,
the two factors, the running product, and a stack on which the second factor is saved. -/
inductive MulStack
  | inp
  | out
  | num
  | tmp
  | fa
  | fb
  | acc
  | sav
  deriving DecidableEq

instance : Fintype MulStack :=
  ⟨{.inp, .out, .num, .tmp, .fa, .fb, .acc, .sav}, fun k => by cases k <;> decide⟩

/-- The ten labels of the multiplication checker. -/
inductive MulLabel
  | load
  | first
  | read
  | chk
  | mul
  | add
  | rst
  | rsb
  | cmp
  | clr
  deriving DecidableEq

instance : Fintype MulLabel :=
  ⟨{.load, .first, .read, .chk, .mul, .add, .rst, .rsb, .cmp, .clr},
    fun k => by cases k <;> decide⟩

/-- The alphabets of the multiplication checker: marked bits on the input stack, bits on all
other stacks. -/
abbrev mulAlphabet : MulStack → Type
  | .inp => Bool ⊕ Bool
  | .out => Bool
  | .num => Bool
  | .tmp => Bool
  | .fa => Bool
  | .fb => Bool
  | .acc => Bool
  | .sav => Bool

/-- The states of the multiplication checker: two registers for bits that were popped, and a
carry. -/
abbrev MulState : Type := Option Bool × Option Bool × Bool

/-- The stacks of the multiplication checker, as a record of eight words. -/
def mulStacks (i : List (Bool ⊕ Bool)) (o n t a b c s : List Bool) : ∀ k, List (mulAlphabet k)
  | .inp => i
  | .out => o
  | .num => n
  | .tmp => t
  | .fa => a
  | .fb => b
  | .acc => c
  | .sav => s

section Stacks

variable (i i' : List (Bool ⊕ Bool)) (o n t a b c s l : List Bool)

/-- The input stack of the record. -/
@[simp] theorem mulStacks_inp : mulStacks i o n t a b c s .inp = i := rfl

/-- The output stack of the record. -/
@[simp] theorem mulStacks_out : mulStacks i o n t a b c s .out = o := rfl

/-- The number stack of the record. -/
@[simp] theorem mulStacks_num : mulStacks i o n t a b c s .num = n := rfl

/-- The spare stack of the record. -/
@[simp] theorem mulStacks_tmp : mulStacks i o n t a b c s .tmp = t := rfl

/-- The stack of the first factor. -/
@[simp] theorem mulStacks_fa : mulStacks i o n t a b c s .fa = a := rfl

/-- The stack of the second factor. -/
@[simp] theorem mulStacks_fb : mulStacks i o n t a b c s .fb = b := rfl

/-- The stack of the running product. -/
@[simp] theorem mulStacks_acc : mulStacks i o n t a b c s .acc = c := rfl

/-- The stack on which the second factor is saved. -/
@[simp] theorem mulStacks_sav : mulStacks i o n t a b c s .sav = s := rfl

/-- Replacing the input stack of the record. -/
@[simp] theorem update_mulStacks_inp :
    Function.update (mulStacks i o n t a b c s) .inp i' = mulStacks i' o n t a b c s := by
  funext k; cases k <;> rfl

/-- Replacing the output stack of the record. -/
@[simp] theorem update_mulStacks_out :
    Function.update (mulStacks i o n t a b c s) .out l = mulStacks i l n t a b c s := by
  funext k; cases k <;> rfl

/-- Replacing the number stack of the record. -/
@[simp] theorem update_mulStacks_num :
    Function.update (mulStacks i o n t a b c s) .num l = mulStacks i o l t a b c s := by
  funext k; cases k <;> rfl

/-- Replacing the spare stack of the record. -/
@[simp] theorem update_mulStacks_tmp :
    Function.update (mulStacks i o n t a b c s) .tmp l = mulStacks i o n l a b c s := by
  funext k; cases k <;> rfl

/-- Replacing the stack of the first factor. -/
@[simp] theorem update_mulStacks_fa :
    Function.update (mulStacks i o n t a b c s) .fa l = mulStacks i o n t l b c s := by
  funext k; cases k <;> rfl

/-- Replacing the stack of the second factor. -/
@[simp] theorem update_mulStacks_fb :
    Function.update (mulStacks i o n t a b c s) .fb l = mulStacks i o n t a l c s := by
  funext k; cases k <;> rfl

/-- Replacing the stack of the running product. -/
@[simp] theorem update_mulStacks_acc :
    Function.update (mulStacks i o n t a b c s) .acc l = mulStacks i o n t a b l s := by
  funext k; cases k <;> rfl

/-- Replacing the saving stack. -/
@[simp] theorem update_mulStacks_sav :
    Function.update (mulStacks i o n t a b c s) .sav l = mulStacks i o n t a b c l := by
  funext k; cases k <;> rfl

end Stacks

/-- The statement by which the multiplication checker refuses: it halts with the carry set,
which the initial state does not have. -/
def mulReject : TM2.Stmt mulAlphabet MulLabel MulState :=
  TM2.Stmt.load (fun _ => (none, none, true)) TM2.Stmt.halt

/-- The program of the multiplication checker. On the input stack it expects the binary digits
of a number, lowest first, marked `Sum.inl`, followed by certificate bits marked `Sum.inr`.

* `load`: move the digits of the number to the spare stack.
* `first`: move the highest digit back to the number stack; refuse if there is none.
* `read`: for each further digit moved back, read two certificate bits, a digit of the first
  factor and a digit of the second; refuse if the certificate ends too early.
* `chk`: refuse if certificate bits are left.
* `mul`: for each digit of the first factor, highest first, double the running product, and
  add the second factor if the digit is one, by `add`, `rst` and `rsb`.
* `add`: add the second factor to the running product, digit by digit with carry, writing the
  sum to the spare stack and saving the second factor.
* `rst`: move the sum back to the stack of the running product.
* `rsb`: move the second factor back.
* `cmp`: compare the product with the number, digit by digit, a missing digit counting as zero;
  refuse at the first difference.
* `clr`: erase the second factor and accept. -/
def mulProg : MulLabel → TM2.Stmt mulAlphabet MulLabel MulState
  | .load =>
    TM2.Stmt.peek .inp (fun _ o => (o.bind Sum.getLeft?, none, false))
      (TM2.Stmt.branch (fun s => s.1.isSome)
        (TM2.Stmt.pop .inp (fun s _ => s)
          (TM2.Stmt.push .tmp (fun s => s.1.getD false) (TM2.Stmt.goto fun _ => .load)))
        (TM2.Stmt.goto fun _ => .first))
  | .first =>
    TM2.Stmt.pop .tmp (fun _ o => (o, none, false))
      (TM2.Stmt.branch (fun s => s.1.isSome)
        (TM2.Stmt.push .num (fun s => s.1.getD false) (TM2.Stmt.goto fun _ => .read))
        mulReject)
  | .read =>
    TM2.Stmt.pop .tmp (fun _ o => (o, none, false))
      (TM2.Stmt.branch (fun s => s.1.isSome)
        (TM2.Stmt.push .num (fun s => s.1.getD false)
          (TM2.Stmt.pop .inp (fun _ o => (o.bind Sum.getRight?, none, false))
            (TM2.Stmt.branch (fun s => s.1.isSome)
              (TM2.Stmt.push .fa (fun s => s.1.getD false)
                (TM2.Stmt.pop .inp (fun _ o => (o.bind Sum.getRight?, none, false))
                  (TM2.Stmt.branch (fun s => s.1.isSome)
                    (TM2.Stmt.push .fb (fun s => s.1.getD false)
                      (TM2.Stmt.goto fun _ => .read))
                    mulReject)))
              mulReject)))
        (TM2.Stmt.goto fun _ => .chk))
  | .chk =>
    TM2.Stmt.pop .inp (fun _ o => (none, none, o.isSome))
      (TM2.Stmt.branch (fun s => s.2.2) mulReject (TM2.Stmt.goto fun _ => .mul))
  | .mul =>
    TM2.Stmt.pop .fa (fun _ o => (o, none, false))
      (TM2.Stmt.branch (fun s => s.1.isSome)
        (TM2.Stmt.push .acc (fun _ => false)
          (TM2.Stmt.branch (fun s => s.1.getD false)
            (TM2.Stmt.goto fun _ => .add)
            (TM2.Stmt.goto fun _ => .mul)))
        (TM2.Stmt.goto fun _ => .cmp))
  | .add =>
    TM2.Stmt.pop .acc (fun s o => (o, none, s.2.2))
      (TM2.Stmt.pop .fb (fun s o => (s.1, o, s.2.2))
        (TM2.Stmt.branch (fun s => s.1.isSome || s.2.1.isSome)
          (TM2.Stmt.push .tmp (fun s => s.1.getD false ^^ (s.2.1.getD false ^^ s.2.2))
            (TM2.Stmt.branch (fun s => s.2.1.isSome)
              (TM2.Stmt.push .sav (fun s => s.2.1.getD false)
                (TM2.Stmt.load
                  (fun s => (none, none, carryBit (s.1.getD false) (s.2.1.getD false) s.2.2))
                  (TM2.Stmt.goto fun _ => .add)))
              (TM2.Stmt.load
                (fun s => (none, none, carryBit (s.1.getD false) (s.2.1.getD false) s.2.2))
                (TM2.Stmt.goto fun _ => .add))))
          (TM2.Stmt.push .tmp (fun s => s.2.2) (TM2.Stmt.goto fun _ => .rst))))
  | .rst =>
    TM2.Stmt.pop .tmp (fun _ o => (o, none, false))
      (TM2.Stmt.branch (fun s => s.1.isSome)
        (TM2.Stmt.push .acc (fun s => s.1.getD false) (TM2.Stmt.goto fun _ => .rst))
        (TM2.Stmt.goto fun _ => .rsb))
  | .rsb =>
    TM2.Stmt.pop .sav (fun _ o => (o, none, false))
      (TM2.Stmt.branch (fun s => s.1.isSome)
        (TM2.Stmt.push .fb (fun s => s.1.getD false) (TM2.Stmt.goto fun _ => .rsb))
        (TM2.Stmt.goto fun _ => .mul))
  | .cmp =>
    TM2.Stmt.pop .acc (fun _ o => (o, none, false))
      (TM2.Stmt.pop .num (fun s o => (s.1, o, false))
        (TM2.Stmt.branch (fun s => s.1.isSome || s.2.1.isSome)
          (TM2.Stmt.branch (fun s => s.1.getD false == s.2.1.getD false)
            (TM2.Stmt.goto fun _ => .cmp)
            mulReject)
          (TM2.Stmt.goto fun _ => .clr)))
  | .clr =>
    TM2.Stmt.pop .fb (fun _ o => (o, none, false))
      (TM2.Stmt.branch (fun s => s.1.isSome)
        (TM2.Stmt.goto fun _ => .clr)
        (TM2.Stmt.push .out (fun _ => true)
          (TM2.Stmt.load (fun _ => (none, none, false)) TM2.Stmt.halt)))

section Steps

variable (st : MulState) (i : List (Bool ⊕ Bool)) (n t a b c s : List Bool)

/-- `load` moves a digit of the number to the spare stack. -/
theorem mulProg_load_inl (x : Bool) :
    TM2.step mulProg ⟨some .load, st, mulStacks (Sum.inl x :: i) [] n t a b c s⟩ =
      some ⟨some .load, (some x, none, false), mulStacks i [] n (x :: t) a b c s⟩ := by
  simp [TM2.step, TM2.stepAux, mulProg]

/-- `load` passes to `first` at the first certificate bit. -/
theorem mulProg_load_inr (x : Bool) :
    TM2.step mulProg ⟨some .load, st, mulStacks (Sum.inr x :: i) [] n t a b c s⟩ =
      some ⟨some .first, (none, none, false), mulStacks (Sum.inr x :: i) [] n t a b c s⟩ := by
  simp [TM2.step, TM2.stepAux, mulProg]

/-- `load` passes to `first` at the end of the input. -/
theorem mulProg_load_nil :
    TM2.step mulProg ⟨some .load, st, mulStacks [] [] n t a b c s⟩ =
      some ⟨some .first, (none, none, false), mulStacks [] [] n t a b c s⟩ := by
  simp [TM2.step, TM2.stepAux, mulProg]

/-- `first` moves the highest digit back. -/
theorem mulProg_first_cons (x : Bool) :
    TM2.step mulProg ⟨some .first, st, mulStacks i [] n (x :: t) a b c s⟩ =
      some ⟨some .read, (some x, none, false), mulStacks i [] (x :: n) t a b c s⟩ := by
  simp [TM2.step, TM2.stepAux, mulProg]

/-- `first` refuses a number without digits. -/
theorem mulProg_first_nil :
    TM2.step mulProg ⟨some .first, st, mulStacks i [] n [] a b c s⟩ =
      some ⟨none, (none, none, true), mulStacks i [] n [] a b c s⟩ := by
  simp [TM2.step, TM2.stepAux, mulProg, mulReject]

/-- `read` moves a digit back and reads a digit of each factor. -/
theorem mulProg_read_cons (x y z : Bool) :
    TM2.step mulProg
        ⟨some .read, st, mulStacks (Sum.inr y :: Sum.inr z :: i) [] n (x :: t) a b c s⟩ =
      some ⟨some .read, (some z, none, false),
        mulStacks i [] (x :: n) t (y :: a) (z :: b) c s⟩ := by
  simp [TM2.step, TM2.stepAux, mulProg]

/-- `read` refuses when only one certificate bit is left. -/
theorem mulProg_read_one (x y : Bool) :
    TM2.step mulProg ⟨some .read, st, mulStacks [Sum.inr y] [] n (x :: t) a b c s⟩ =
      some ⟨none, (none, none, true), mulStacks [] [] (x :: n) t (y :: a) b c s⟩ := by
  simp [TM2.step, TM2.stepAux, mulProg, mulReject]

/-- `read` refuses when no certificate bit is left. -/
theorem mulProg_read_none (x : Bool) :
    TM2.step mulProg ⟨some .read, st, mulStacks [] [] n (x :: t) a b c s⟩ =
      some ⟨none, (none, none, true), mulStacks [] [] (x :: n) t a b c s⟩ := by
  simp [TM2.step, TM2.stepAux, mulProg, mulReject]

/-- `read` passes to `chk` when all digits are moved back. -/
theorem mulProg_read_nil :
    TM2.step mulProg ⟨some .read, st, mulStacks i [] n [] a b c s⟩ =
      some ⟨some .chk, (none, none, false), mulStacks i [] n [] a b c s⟩ := by
  simp [TM2.step, TM2.stepAux, mulProg]

/-- `chk` refuses a certificate bit that is left. -/
theorem mulProg_chk_cons (y : Bool ⊕ Bool) :
    TM2.step mulProg ⟨some .chk, st, mulStacks (y :: i) [] n t a b c s⟩ =
      some ⟨none, (none, none, true), mulStacks i [] n t a b c s⟩ := by
  simp [TM2.step, TM2.stepAux, mulProg, mulReject]

/-- `chk` passes to `mul` when the input is exhausted. -/
theorem mulProg_chk_nil :
    TM2.step mulProg ⟨some .chk, st, mulStacks [] [] n t a b c s⟩ =
      some ⟨some .mul, (none, none, false), mulStacks [] [] n t a b c s⟩ := by
  simp [TM2.step, TM2.stepAux, mulProg]

/-- `mul` doubles the running product for a digit zero. -/
theorem mulProg_mul_false :
    TM2.step mulProg ⟨some .mul, st, mulStacks i [] n t (false :: a) b c s⟩ =
      some ⟨some .mul, (some false, none, false), mulStacks i [] n t a b (false :: c) s⟩ := by
  simp [TM2.step, TM2.stepAux, mulProg]

/-- `mul` doubles the running product and passes to `add` for a digit one. -/
theorem mulProg_mul_true :
    TM2.step mulProg ⟨some .mul, st, mulStacks i [] n t (true :: a) b c s⟩ =
      some ⟨some .add, (some true, none, false), mulStacks i [] n t a b (false :: c) s⟩ := by
  simp [TM2.step, TM2.stepAux, mulProg]

/-- `mul` passes to `cmp` when the first factor is exhausted. -/
theorem mulProg_mul_nil :
    TM2.step mulProg ⟨some .mul, st, mulStacks i [] n t [] b c s⟩ =
      some ⟨some .cmp, (none, none, false), mulStacks i [] n t [] b c s⟩ := by
  simp [TM2.step, TM2.stepAux, mulProg]

/-- `add` adds a digit of each summand. -/
theorem mulProg_add_cons_cons (p q : Option Bool) (r x y : Bool) :
    TM2.step mulProg ⟨some .add, (p, q, r), mulStacks i [] n t a (y :: b) (x :: c) s⟩ =
      some ⟨some .add, (none, none, carryBit x y r),
        mulStacks i [] n ((x ^^ (y ^^ r)) :: t) a b c (y :: s)⟩ := by
  simp [TM2.step, TM2.stepAux, mulProg]

/-- `add` adds a digit of the running product when the second factor is exhausted. -/
theorem mulProg_add_cons_nil (p q : Option Bool) (r x : Bool) :
    TM2.step mulProg ⟨some .add, (p, q, r), mulStacks i [] n t a [] (x :: c) s⟩ =
      some ⟨some .add, (none, none, x && r), mulStacks i [] n ((x ^^ r) :: t) a [] c s⟩ := by
  simp [TM2.step, TM2.stepAux, mulProg, carryBit]

/-- `add` adds a digit of the second factor when the running product is exhausted. -/
theorem mulProg_add_nil_cons (p q : Option Bool) (r y : Bool) :
    TM2.step mulProg ⟨some .add, (p, q, r), mulStacks i [] n t a (y :: b) [] s⟩ =
      some ⟨some .add, (none, none, y && r),
        mulStacks i [] n ((y ^^ r) :: t) a b [] (y :: s)⟩ := by
  simp [TM2.step, TM2.stepAux, mulProg, carryBit]

/-- `add` writes the last carry and passes to `rst` when both summands are exhausted. -/
theorem mulProg_add_nil_nil (p q : Option Bool) (r : Bool) :
    TM2.step mulProg ⟨some .add, (p, q, r), mulStacks i [] n t a [] [] s⟩ =
      some ⟨some .rst, (none, none, r), mulStacks i [] n (r :: t) a [] [] s⟩ := by
  simp [TM2.step, TM2.stepAux, mulProg]

/-- `rst` moves a digit of the sum back. -/
theorem mulProg_rst_cons (x : Bool) :
    TM2.step mulProg ⟨some .rst, st, mulStacks i [] n (x :: t) a b c s⟩ =
      some ⟨some .rst, (some x, none, false), mulStacks i [] n t a b (x :: c) s⟩ := by
  simp [TM2.step, TM2.stepAux, mulProg]

/-- `rst` passes to `rsb` when the sum is moved back. -/
theorem mulProg_rst_nil :
    TM2.step mulProg ⟨some .rst, st, mulStacks i [] n [] a b c s⟩ =
      some ⟨some .rsb, (none, none, false), mulStacks i [] n [] a b c s⟩ := by
  simp [TM2.step, TM2.stepAux, mulProg]

/-- `rsb` moves a digit of the second factor back. -/
theorem mulProg_rsb_cons (x : Bool) :
    TM2.step mulProg ⟨some .rsb, st, mulStacks i [] n t a b c (x :: s)⟩ =
      some ⟨some .rsb, (some x, none, false), mulStacks i [] n t a (x :: b) c s⟩ := by
  simp [TM2.step, TM2.stepAux, mulProg]

/-- `rsb` passes to `mul` when the second factor is moved back. -/
theorem mulProg_rsb_nil :
    TM2.step mulProg ⟨some .rsb, st, mulStacks i [] n t a b c []⟩ =
      some ⟨some .mul, (none, none, false), mulStacks i [] n t a b c []⟩ := by
  simp [TM2.step, TM2.stepAux, mulProg]

/-- `cmp` compares a digit of the product with a digit of the number. -/
theorem mulProg_cmp_cons_cons (x y : Bool) :
    TM2.step mulProg ⟨some .cmp, st, mulStacks i [] (y :: n) t a b (x :: c) s⟩ =
      some (bif x == y then ⟨some .cmp, (some x, some y, false), mulStacks i [] n t a b c s⟩
        else ⟨none, (none, none, true), mulStacks i [] n t a b c s⟩) := by
  cases x <;> cases y <;> simp [TM2.step, TM2.stepAux, mulProg, mulReject]

/-- `cmp` compares a digit of the product with zero when the number is exhausted. -/
theorem mulProg_cmp_cons_nil (x : Bool) :
    TM2.step mulProg ⟨some .cmp, st, mulStacks i [] [] t a b (x :: c) s⟩ =
      some (bif !x then ⟨some .cmp, (some x, none, false), mulStacks i [] [] t a b c s⟩
        else ⟨none, (none, none, true), mulStacks i [] [] t a b c s⟩) := by
  cases x <;> simp [TM2.step, TM2.stepAux, mulProg, mulReject]

/-- `cmp` compares zero with a digit of the number when the product is exhausted. -/
theorem mulProg_cmp_nil_cons (y : Bool) :
    TM2.step mulProg ⟨some .cmp, st, mulStacks i [] (y :: n) t a b [] s⟩ =
      some (bif !y then ⟨some .cmp, (none, some y, false), mulStacks i [] n t a b [] s⟩
        else ⟨none, (none, none, true), mulStacks i [] n t a b [] s⟩) := by
  cases y <;> simp [TM2.step, TM2.stepAux, mulProg, mulReject]

/-- `cmp` passes to `clr` when both are exhausted. -/
theorem mulProg_cmp_nil_nil :
    TM2.step mulProg ⟨some .cmp, st, mulStacks i [] [] t a b [] s⟩ =
      some ⟨some .clr, (none, none, false), mulStacks i [] [] t a b [] s⟩ := by
  simp [TM2.step, TM2.stepAux, mulProg]

/-- `clr` erases a digit of the second factor. -/
theorem mulProg_clr_cons (x : Bool) :
    TM2.step mulProg ⟨some .clr, st, mulStacks i [] n t a (x :: b) c s⟩ =
      some ⟨some .clr, (some x, none, false), mulStacks i [] n t a b c s⟩ := by
  simp [TM2.step, TM2.stepAux, mulProg]

/-- `clr` accepts when the second factor is erased. -/
theorem mulProg_clr_nil :
    TM2.step mulProg ⟨some .clr, st, mulStacks i [] n t a [] c s⟩ =
      some ⟨none, (none, none, false), mulStacks i [true] n t a [] c s⟩ := by
  simp [TM2.step, TM2.stepAux, mulProg]

end Steps

section Loops

variable (i : List (Bool ⊕ Bool)) (n t a b c s : List Bool)

/-- `load` moves a block of digits of the number to the spare stack, one per step. -/
theorem mulProg_load_loop (x : List Bool) : ∀ (st : MulState) (t : List Bool),
    ∃ st', StepsTo (TM2.step mulProg) x.length
      ⟨some .load, st, mulStacks (x.map Sum.inl ++ i) [] n t a b c s⟩
      ⟨some .load, st', mulStacks i [] n (x.reverse ++ t) a b c s⟩ := by
  induction x with
  | nil => exact fun st t => ⟨st, StepsTo.refl _ _⟩
  | cons d x ih =>
    intro st t
    obtain ⟨st', h⟩ := ih (some d, none, false) (d :: t)
    refine ⟨st', ?_⟩
    have h' := StepsTo.head (mulProg_load_inl st (x.map Sum.inl ++ i) n t a b c s d) h
    simpa using h'

/-- `load` passes to `first` when only certificate bits are left. -/
theorem mulProg_load_end (st : MulState) (w : List Bool) :
    TM2.step mulProg ⟨some .load, st, mulStacks (w.map Sum.inr) [] n t a b c s⟩ =
      some ⟨some .first, (none, none, false), mulStacks (w.map Sum.inr) [] n t a b c s⟩ := by
  cases w with
  | nil => exact mulProg_load_nil st n t a b c s
  | cons y w => exact mulProg_load_inr st _ n t a b c s y

/-- The certificate that lists the pairs of bits `ps`. -/
def pairBits : List (Bool × Bool) → List Bool
  | [] => []
  | p :: ps => p.1 :: p.2 :: pairBits ps

/-- The certificate of `ps` has two bits for each pair. -/
theorem length_pairBits : ∀ ps : List (Bool × Bool), (pairBits ps).length = 2 * ps.length
  | [] => rfl
  | p :: ps => by simp [pairBits, length_pairBits ps]; omega

/-- Different lists of pairs have different certificates. -/
theorem pairBits_injective : Function.Injective pairBits
  | [], [], _ => rfl
  | [], p :: ps, h => by simp [pairBits] at h
  | p :: ps, [], h => by simp [pairBits] at h
  | p :: ps, q :: qs, h => by
    simp only [pairBits, List.cons.injEq] at h
    rw [pairBits_injective h.2.2, Prod.ext h.1 h.2.1]

/-- Every word of bits begins with the certificate of at most `m` pairs, after which either
`m` pairs are reached or at most one bit is left. -/
theorem exists_pairBits_append : ∀ (m : ℕ) (w : List Bool),
    ∃ (ps : List (Bool × Bool)) (rest : List Bool), w = pairBits ps ++ rest ∧ ps.length ≤ m ∧
      (ps.length = m ∨ rest.length ≤ 1)
  | 0, w => ⟨[], w, rfl, le_rfl, Or.inl rfl⟩
  | m + 1, [] => ⟨[], [], rfl, Nat.zero_le _, Or.inr (Nat.zero_le _)⟩
  | m + 1, [y] => ⟨[], [y], rfl, Nat.zero_le _, Or.inr le_rfl⟩
  | m + 1, y :: z :: w => by
    obtain ⟨ps, rest, rfl, h₁, h₂⟩ := exists_pairBits_append m w
    refine ⟨(y, z) :: ps, rest, rfl, Nat.succ_le_succ h₁, ?_⟩
    rcases h₂ with h₂ | h₂
    · exact Or.inl (congrArg Nat.succ h₂)
    · exact Or.inr h₂

/-- `read` moves back one digit of the number for each pair of the certificate, and writes the
two bits of the pair to the stacks of the two factors. -/
theorem mulProg_read_loop : ∀ (ps : List (Bool × Bool)) (xs : List Bool),
    xs.length = ps.length → ∀ (st : MulState) (n a b : List Bool),
    ∃ st', StepsTo (TM2.step mulProg) ps.length
      ⟨some .read, st, mulStacks ((pairBits ps).map Sum.inr ++ i) [] n (xs ++ t) a b c s⟩
      ⟨some .read, st', mulStacks i [] (xs.reverse ++ n) t ((ps.map Prod.fst).reverse ++ a)
        ((ps.map Prod.snd).reverse ++ b) c s⟩
  | [], [], _, st, n, a, b => ⟨st, StepsTo.refl _ _⟩
  | [], _ :: _, h, _, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _, _ => by simp at h
  | p :: ps, x :: xs, h, st, n, a, b => by
    obtain ⟨st', h'⟩ := mulProg_read_loop ps xs (by simpa using h) (some p.2, none, false)
      (x :: n) (p.1 :: a) (p.2 :: b)
    refine ⟨st', ?_⟩
    have h'' := StepsTo.head (mulProg_read_cons st ((pairBits ps).map Sum.inr ++ i) n
      (xs ++ t) a b c s x p.1 p.2) h'
    simpa [pairBits] using h''

/-- `add` adds the second factor to the running product, with carry `r`: the digits of the sum
are written to the spare stack, highest on top, and the second factor is saved. -/
theorem mulProg_add_loop : ∀ (u v : List Bool) (p q : Option Bool) (r : Bool)
    (t s : List Bool),
    ∃ st', StepsTo (TM2.step mulProg) (addBits u v r).length
      ⟨some .add, (p, q, r), mulStacks i [] n t a v u s⟩
      ⟨some .rst, st', mulStacks i [] n ((addBits u v r).reverse ++ t) a [] []
        (v.reverse ++ s)⟩
  | [], [], p, q, r, t, s =>
    ⟨_, by simpa [addBits] using StepsTo.single (mulProg_add_nil_nil i n t a s p q r)⟩
  | x :: u, [], p, q, r, t, s => by
    obtain ⟨st', h⟩ := mulProg_add_loop u [] none none (x && r) ((x ^^ r) :: t) s
    refine ⟨st', ?_⟩
    have h' := StepsTo.head (mulProg_add_cons_nil i n t a u s p q r x) h
    simpa [addBits] using h'
  | [], y :: v, p, q, r, t, s => by
    obtain ⟨st', h⟩ := mulProg_add_loop [] v none none (y && r) ((y ^^ r) :: t) (y :: s)
    refine ⟨st', ?_⟩
    have h' := StepsTo.head (mulProg_add_nil_cons i n t a v s p q r y) h
    simpa [addBits] using h'
  | x :: u, y :: v, p, q, r, t, s => by
    obtain ⟨st', h⟩ := mulProg_add_loop u v none none (carryBit x y r)
      ((x ^^ (y ^^ r)) :: t) (y :: s)
    refine ⟨st', ?_⟩
    have h' := StepsTo.head (mulProg_add_cons_cons i n t a v u s p q r x y) h
    simpa [addBits] using h'

/-- `rst` moves a block of digits from the spare stack to the running product. -/
theorem mulProg_rst_loop (w : List Bool) : ∀ (st : MulState) (c : List Bool),
    ∃ st', StepsTo (TM2.step mulProg) w.length
      ⟨some .rst, st, mulStacks i [] n (w ++ t) a b c s⟩
      ⟨some .rst, st', mulStacks i [] n t a b (w.reverse ++ c) s⟩ := by
  induction w with
  | nil => exact fun st c => ⟨st, StepsTo.refl _ _⟩
  | cons d w ih =>
    intro st c
    obtain ⟨st', h⟩ := ih (some d, none, false) (d :: c)
    refine ⟨st', ?_⟩
    have h' := StepsTo.head (mulProg_rst_cons st i n (w ++ t) a b c s d) h
    simpa using h'

/-- `rsb` moves a block of digits from the saving stack to the second factor. -/
theorem mulProg_rsb_loop (w : List Bool) : ∀ (st : MulState) (b : List Bool),
    ∃ st', StepsTo (TM2.step mulProg) w.length
      ⟨some .rsb, st, mulStacks i [] n t a b c (w ++ s)⟩
      ⟨some .rsb, st', mulStacks i [] n t a (w.reverse ++ b) c s⟩ := by
  induction w with
  | nil => exact fun st b => ⟨st, StepsTo.refl _ _⟩
  | cons d w ih =>
    intro st b
    obtain ⟨st', h⟩ := ih (some d, none, false) (d :: b)
    refine ⟨st', ?_⟩
    have h' := StepsTo.head (mulProg_rsb_cons st i n t a b c (w ++ s) d) h
    simpa using h'

/-- `clr` erases the second factor and accepts. -/
theorem mulProg_clr_loop (w : List Bool) : ∀ st : MulState,
    StepsTo (TM2.step mulProg) (w.length + 1) ⟨some .clr, st, mulStacks i [] n t a w c s⟩
      ⟨none, (none, none, false), mulStacks i [true] n t a [] c s⟩ := by
  induction w with
  | nil => exact fun st => StepsTo.single (mulProg_clr_nil st i n t a c s)
  | cons d w ih => exact fun st => StepsTo.head (mulProg_clr_cons st i n t a w c s d) (ih _)

end Loops

section Runs

/-- The accepting configuration of the multiplication checker: no label, the initial state, the
output `true` and all other stacks empty. -/
def mulAccept : TM2.Cfg mulAlphabet MulLabel MulState :=
  ⟨none, (none, none, false), mulStacks [] [true] [] [] [] [] [] []⟩

/-- From the configuration `c₀` the program reaches, within `B` steps, a configuration without
label, and this is the accepting configuration exactly when `P` holds. -/
def MulHalts (B : ℕ) (c₀ : TM2.Cfg mulAlphabet MulLabel MulState) (P : Prop) : Prop :=
  ∃ k ≤ B, ∃ cfg : TM2.Cfg mulAlphabet MulLabel MulState, cfg.l = none ∧
    StepsTo (TM2.step mulProg) k c₀ cfg ∧ (cfg = mulAccept ↔ P)

/-- A run that ends by refusing. -/
theorem MulHalts.of_reject {j : ℕ} {c₀ : TM2.Cfg mulAlphabet MulLabel MulState}
    {S : ∀ k, List (mulAlphabet k)}
    (h : StepsTo (TM2.step mulProg) j c₀ ⟨none, (none, none, true), S⟩) :
    MulHalts j c₀ False :=
  ⟨j, le_rfl, _, rfl, h, iff_of_false (fun e => by cases congrArg TM2.Cfg.var e) id⟩

/-- A run that ends by accepting. -/
theorem MulHalts.of_accept {j : ℕ} {c₀ : TM2.Cfg mulAlphabet MulLabel MulState}
    (h : StepsTo (TM2.step mulProg) j c₀ mulAccept) : MulHalts j c₀ True :=
  ⟨j, le_rfl, _, rfl, h, iff_of_true rfl trivial⟩

/-- A run may be extended backwards. -/
theorem MulHalts.of_stepsTo {j B : ℕ} {c₀ c₁ : TM2.Cfg mulAlphabet MulLabel MulState}
    {P : Prop} (h : StepsTo (TM2.step mulProg) j c₀ c₁) (h' : MulHalts B c₁ P) :
    MulHalts (j + B) c₀ P := by
  obtain ⟨k, hk, cfg, hcfg, hrun, hP⟩ := h'
  exact ⟨j + k, Nat.add_le_add_left hk j, cfg, hcfg, h.trans hrun, hP⟩

/-- The bound and the condition of a run may be replaced. -/
theorem MulHalts.mono {B B' : ℕ} {c₀ : TM2.Cfg mulAlphabet MulLabel MulState} {P P' : Prop}
    (h : MulHalts B c₀ P) (hB : B ≤ B') (hP : P ↔ P') : MulHalts B' c₀ P' := by
  obtain ⟨k, hk, cfg, hcfg, hrun, hP'⟩ := h
  exact ⟨k, hk.trans hB, cfg, hcfg, hrun, hP'.trans hP⟩

/-- From `cmp`, with the product `u` and the number `v` on their stacks, the program halts, and
it accepts exactly when the two are equal as numbers. -/
theorem mulProg_cmp_run (bb : List Bool) : ∀ (u v : List Bool) (st : MulState),
    MulHalts (max u.length v.length + bb.length + 2)
      ⟨some .cmp, st, mulStacks [] [] v [] [] bb u []⟩ (bitsVal u = bitsVal v)
  | [], [], st => by
    have h := (StepsTo.single (mulProg_cmp_nil_nil st [] [] [] bb [])).trans
      (mulProg_clr_loop [] [] [] [] [] [] bb _)
    exact (MulHalts.of_accept h).mono (by simp; omega) (by simp)
  | x :: u, [], st => by
    cases x with
    | false =>
      have h₁ := StepsTo.single (mulProg_cmp_cons_nil st [] [] [] bb u [] false)
      refine (MulHalts.of_stepsTo h₁ (mulProg_cmp_run bb u [] _)).mono (by simp; omega) ?_
      simp only [bitsVal, Bool.toNat_false]
      omega
    | true =>
      have h₁ := StepsTo.single (mulProg_cmp_cons_nil st [] [] [] bb u [] true)
      refine (MulHalts.of_reject h₁).mono (by simp) (iff_of_false id ?_)
      simp only [bitsVal, Bool.toNat_true]
      omega
  | [], y :: v, st => by
    cases y with
    | false =>
      have h₁ := StepsTo.single (mulProg_cmp_nil_cons st [] v [] [] bb [] false)
      refine (MulHalts.of_stepsTo h₁ (mulProg_cmp_run bb [] v _)).mono (by simp; omega) ?_
      simp only [bitsVal, Bool.toNat_false]
      omega
    | true =>
      have h₁ := StepsTo.single (mulProg_cmp_nil_cons st [] v [] [] bb [] true)
      refine (MulHalts.of_reject h₁).mono (by simp) (iff_of_false id ?_)
      simp only [bitsVal, Bool.toNat_true]
      omega
  | x :: u, y :: v, st => by
    by_cases hxy : x = y
    · subst hxy
      have h₁ := StepsTo.single (mulProg_cmp_cons_cons st [] v [] [] bb u [] x x)
      rw [beq_self_eq_true, cond_true] at h₁
      refine (MulHalts.of_stepsTo h₁ (mulProg_cmp_run bb u v _)).mono (by simp; omega) ?_
      simp only [bitsVal]
      omega
    · have h₁ := StepsTo.single (mulProg_cmp_cons_cons st [] v [] [] bb u [] x y)
      rw [beq_eq_false_iff_ne.2 hxy, cond_false] at h₁
      refine (MulHalts.of_reject h₁).mono (by simp) (iff_of_false id ?_)
      cases x <;> cases y <;> simp only [bitsVal, Bool.toNat_false, Bool.toNat_true] <;>
        first | omega | exact absurd rfl hxy

/-- The multiplication loop: for the digits `as` of the first factor, highest first, the
running product is doubled and the second factor `bb` is added where the digit is one. With
`M` a bound for the lengths, it takes at most `3 * M + 7` steps per digit. -/
theorem mulProg_mul_loop (nn bb a : List Bool) (M : ℕ) : ∀ (as : List Bool) (st : MulState)
    (acc : List Bool), max acc.length bb.length + 2 * as.length ≤ M →
    ∃ (st' : MulState) (acc' : List Bool) (k : ℕ), k ≤ as.length * (3 * M + 7) ∧
      StepsTo (TM2.step mulProg) k ⟨some .mul, st, mulStacks [] [] nn [] (as ++ a) bb acc []⟩
        ⟨some .mul, st', mulStacks [] [] nn [] a bb acc' []⟩ ∧
      bitsVal acc' = 2 ^ as.length * bitsVal acc + bitsVal as.reverse * bitsVal bb ∧
      acc'.length ≤ M := by
  intro as
  induction as with
  | nil =>
    intro st acc hM
    exact ⟨st, acc, 0, by simp, StepsTo.refl _ _, by simp [bitsVal], by omega⟩
  | cons d as ih =>
    intro st acc hM
    rw [List.length_cons] at hM
    cases d with
    | false =>
      obtain ⟨st', acc', k, hk, hrun, hval, hlen⟩ := ih (some false, none, false) (false :: acc)
        (by rw [List.length_cons]; omega)
      refine ⟨st', acc', k + 1, ?_, ?_, ?_, hlen⟩
      · rw [List.length_cons, Nat.succ_mul]
        omega
      · have h₁ := StepsTo.head (mulProg_mul_false st [] nn [] (as ++ a) bb acc []) hrun
        simpa using h₁
      · rw [hval, List.reverse_cons, bitsVal_append_singleton, List.length_cons, pow_succ]
        simp [bitsVal]
        ring
    | true =>
      obtain ⟨s₁, h₁⟩ := mulProg_add_loop [] nn (as ++ a) (false :: acc) bb (some true) none
        false [] []
      obtain ⟨s₂, h₂⟩ := mulProg_rst_loop [] nn [] (as ++ a) [] bb.reverse
        (addBits (false :: acc) bb false).reverse s₁ []
      obtain ⟨s₃, h₃⟩ := mulProg_rsb_loop [] nn [] (as ++ a) (addBits (false :: acc) bb false) []
        bb.reverse (none, none, false) []
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h₁ h₂ h₃
      have h₅ := (((((StepsTo.single (mulProg_mul_true st [] nn [] (as ++ a) bb acc [])).trans
        h₁).trans h₂).trans (StepsTo.single (mulProg_rst_nil s₂ [] nn (as ++ a) [] _ _))).trans
        h₃).trans (StepsTo.single (mulProg_rsb_nil s₃ [] nn [] (as ++ a) _ _))
      have hsum := length_addBits (false :: acc) bb false
      rw [List.length_cons] at hsum
      obtain ⟨st', acc', k, hk, hrun, hval, hlen⟩ := ih (none, none, false)
        (addBits (false :: acc) bb false) (by rw [hsum]; omega)
      refine ⟨st', acc', _, ?_, h₅.trans hrun, ?_, hlen⟩
      · rw [List.length_cons, Nat.succ_mul, hsum]
        omega
      · rw [hval, bitsVal_addBits, List.reverse_cons, bitsVal_append_singleton,
          List.length_cons, pow_succ]
        simp [bitsVal]
        ring

/-- From `read`, with the highest digit `xl` of the number moved back and its other digits
`xs` on the spare stack, on the certificate `w`: the program halts within
`9 * m * m + 12 * m + 6` steps, where `m` is the length of `xs`, and it accepts exactly when
`w` lists `m` pairs of bits that give two factors of the number. -/
theorem mulProg_read_run (xs : List Bool) (xl : Bool) (w : List Bool) (st : MulState) :
    MulHalts (9 * xs.length * xs.length + 12 * xs.length + 6)
      ⟨some .read, st, mulStacks (w.map Sum.inr) [] [xl] xs [] [] [] []⟩
      (∃ ps : List (Bool × Bool), ps.length = xs.length ∧ w = pairBits ps ∧
        bitsVal (ps.map Prod.fst) * bitsVal (ps.map Prod.snd).reverse =
          bitsVal (xs.reverse ++ [xl])) := by
  obtain ⟨ps, rest, rfl, hps, hrest⟩ := exists_pairBits_append xs.length w
  obtain ⟨xs₁, xs₂, rfl, hxs₁⟩ : ∃ xs₁ xs₂ : List Bool, xs = xs₁ ++ xs₂ ∧ xs₁.length = ps.length :=
    ⟨xs.take ps.length, xs.drop ps.length, (List.take_append_drop _ _).symm,
      List.length_take_of_le hps⟩
  obtain ⟨s₁, h₁⟩ := mulProg_read_loop (rest.map Sum.inr) xs₂ [] [] ps xs₁ hxs₁ st [xl] [] []
  rw [← List.map_append] at h₁
  rw [List.length_append] at hps hrest ⊢
  cases xs₂ with
  | cons z xs₂ =>
    -- the certificate ends too early
    have hrest' : rest.length ≤ 1 := by
      rcases hrest with h | h
      · rw [List.length_cons] at h
        omega
      · exact h
    have hfalse : ¬ ∃ ps' : List (Bool × Bool), ps'.length = xs₁.length + (z :: xs₂).length ∧
        pairBits ps ++ rest = pairBits ps' ∧
        bitsVal (ps'.map Prod.fst) * bitsVal (ps'.map Prod.snd).reverse =
          bitsVal ((xs₁ ++ z :: xs₂).reverse ++ [xl]) := by
      rintro ⟨ps', hlen, he, -⟩
      have := congrArg List.length he
      rw [List.length_append, length_pairBits, length_pairBits, hlen, List.length_cons] at this
      omega
    match rest, hrest' with
    | [], _ =>
      have h₂ := h₁.trans (StepsTo.single (mulProg_read_none s₁ _ _ _ _ _ _ z))
      refine (MulHalts.of_reject h₂).mono ?_ (iff_of_false id hfalse)
      rw [List.length_cons]
      nlinarith
    | [y], _ =>
      have h₂ := h₁.trans (StepsTo.single (mulProg_read_one s₁ _ _ _ _ _ _ z y))
      refine (MulHalts.of_reject h₂).mono ?_ (iff_of_false id hfalse)
      rw [List.length_cons]
      nlinarith
  | nil =>
    simp only [List.append_nil, List.length_nil, Nat.add_zero] at h₁ hps hrest ⊢
    have h₂ := h₁.trans (StepsTo.single (mulProg_read_nil s₁ _ _ _ _ _ _))
    cases rest with
    | cons y rest =>
      -- certificate bits are left
      have h₃ := h₂.trans (StepsTo.single (mulProg_chk_cons _ _ _ _ _ _ _ _ (Sum.inr y)))
      refine (MulHalts.of_reject h₃).mono (by nlinarith) (iff_of_false id ?_)
      rintro ⟨ps', hlen, he, -⟩
      have := congrArg List.length he
      rw [List.length_append, length_pairBits, length_pairBits, hlen, List.length_cons] at this
      omega
    | nil =>
      simp only [List.append_nil, List.map_nil] at h₂ ⊢
      have h₃ := h₂.trans (StepsTo.single (mulProg_chk_nil _ _ _ _ _ _ _))
      obtain ⟨s₄, acc', k, hk, h₄, hval, hlen⟩ := mulProg_mul_loop (xs₁.reverse ++ [xl])
        (ps.map Prod.snd).reverse [] (3 * xs₁.length) (ps.map Prod.fst).reverse
        (none, none, false) [] (by simp; omega)
      simp only [List.append_nil] at h₄
      have h₅ := (h₃.trans h₄).trans (StepsTo.single (mulProg_mul_nil s₄ _ _ _ _ _ _))
      have h₆ := MulHalts.of_stepsTo h₅
        (mulProg_cmp_run (ps.map Prod.snd).reverse acc' (xs₁.reverse ++ [xl]) _)
      refine h₆.mono ?_ ?_
      · simp only [List.length_reverse, List.length_map, List.length_append,
          List.length_singleton] at hk ⊢
        rw [← hxs₁] at hk ⊢
        have e : xs₁.length * (3 * (3 * xs₁.length) + 7) =
            9 * xs₁.length * xs₁.length + 7 * xs₁.length := by ring
        rw [e] at hk
        have hmax : max acc'.length (xs₁.length + 1) ≤ 3 * xs₁.length + 1 :=
          max_le (by omega) (by omega)
        omega
      · rw [hval, List.reverse_reverse]
        simp only [bitsVal, Nat.mul_zero, Nat.zero_add]
        constructor
        · intro h
          exact ⟨ps, hxs₁.symm, rfl, h⟩
        · rintro ⟨ps', -, he, h⟩
          rw [pairBits_injective he]
          exact h

/-- The run of the program on the digits `x` of a number, lowest first, followed by the
certificate `w`: it halts within `9 * k * k + 2` steps, where `k` is the number of digits, and
it accepts exactly when `w` lists `k - 1` pairs of bits that give two factors of the number. -/
theorem mulProg_run (x w : List Bool) :
    MulHalts (9 * x.length * x.length + 2)
      ⟨some .load, (none, none, false),
        mulStacks (x.map Sum.inl ++ w.map Sum.inr) [] [] [] [] [] [] []⟩
      (∃ ps : List (Bool × Bool), ps.length + 1 = x.length ∧ w = pairBits ps ∧
        bitsVal (ps.map Prod.fst) * bitsVal (ps.map Prod.snd).reverse = bitsVal x) := by
  obtain ⟨s₀, h₀⟩ := mulProg_load_loop (w.map Sum.inr) [] [] [] [] [] x (none, none, false) []
  have h₁ := h₀.trans (StepsTo.single (mulProg_load_end [] _ [] [] [] [] s₀ w))
  rcases List.eq_nil_or_concat' x with rfl | ⟨xs, xl, rfl⟩
  · have h₂ := h₁.trans (StepsTo.single (mulProg_first_nil _ _ _ _ _ _ _))
    refine (MulHalts.of_reject h₂).mono (by simp) (iff_of_false id ?_)
    rintro ⟨ps, h, -⟩
    simp at h
  · rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.append_nil]
      at h₁
    have h₂ := h₁.trans (StepsTo.single (mulProg_first_cons _ _ _ _ _ _ _ _ xl))
    have h₃ := MulHalts.of_stepsTo h₂ (mulProg_read_run xs.reverse xl w _)
    refine h₃.mono ?_ ?_
    · simp only [List.length_append, List.length_reverse, List.length_singleton]
      nlinarith
    · simp only [List.length_reverse, List.reverse_reverse, List.length_append,
        List.length_singleton, Nat.add_right_cancel_iff]

end Runs

section Machine

/-- The multiplication checker: the machine with eight stacks and the program `mulProg`. Started
on the binary digits of a number, lowest first, marked `Sum.inl`, followed by certificate bits
marked `Sum.inr`, it outputs `true` exactly when the certificate lists, pair by pair, the digits
of two factors of the number, each with one digit less than the number. -/
abbrev mulChecker : FinTM2 where
  K := MulStack
  k₀ := .inp
  k₁ := .out
  Γ := mulAlphabet
  Λ := MulLabel
  main := .load
  σ := MulState
  initialState := (none, none, false)
  Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
  m := mulProg

/-- The initial configuration of the multiplication checker. -/
theorem mulChecker_initList (w : List (Bool ⊕ Bool)) :
    initList mulChecker w =
      ⟨some .load, (none, none, false), mulStacks w [] [] [] [] [] [] []⟩ := by
  unfold initList
  congr 1
  funext k
  cases k with
  | inp => exact FinTM2.initList_stk_k₀ mulChecker w
  | out => exact FinTM2.initList_stk_of_ne mulChecker w (k := .out) (by decide)
  | num => exact FinTM2.initList_stk_of_ne mulChecker w (k := .num) (by decide)
  | tmp => exact FinTM2.initList_stk_of_ne mulChecker w (k := .tmp) (by decide)
  | fa => exact FinTM2.initList_stk_of_ne mulChecker w (k := .fa) (by decide)
  | fb => exact FinTM2.initList_stk_of_ne mulChecker w (k := .fb) (by decide)
  | acc => exact FinTM2.initList_stk_of_ne mulChecker w (k := .acc) (by decide)
  | sav => exact FinTM2.initList_stk_of_ne mulChecker w (k := .sav) (by decide)

/-- The halting configuration of the multiplication checker with output `true` is the accepting
configuration of its program. -/
theorem mulChecker_haltList : haltList mulChecker [true] = mulAccept := by
  unfold haltList mulAccept
  congr 1
  funext k
  cases k with
  | inp => exact FinTM2.haltList_stk_of_ne mulChecker [true] (k := .inp) (by decide)
  | out => exact FinTM2.haltList_stk_k₁ mulChecker [true]
  | num => exact FinTM2.haltList_stk_of_ne mulChecker [true] (k := .num) (by decide)
  | tmp => exact FinTM2.haltList_stk_of_ne mulChecker [true] (k := .tmp) (by decide)
  | fa => exact FinTM2.haltList_stk_of_ne mulChecker [true] (k := .fa) (by decide)
  | fb => exact FinTM2.haltList_stk_of_ne mulChecker [true] (k := .fb) (by decide)
  | acc => exact FinTM2.haltList_stk_of_ne mulChecker [true] (k := .acc) (by decide)
  | sav => exact FinTM2.haltList_stk_of_ne mulChecker [true] (k := .sav) (by decide)

/-- The run of the multiplication checker on the digits `x` of a number, lowest first, followed
by the certificate `w`: it reaches a configuration without label within `9 * k * k + 2` steps,
where `k` is the number of digits, and this configuration carries the output `true` exactly
when `w` lists `k - 1` pairs of bits, the first bits being the digits of a number `a`, lowest
first, and the second bits the digits of a number `b`, highest first, with `a * b` the number
given. -/
theorem mulChecker_run (x w : List Bool) :
    ∃ k ≤ 9 * x.length * x.length + 2, ∃ cfg : mulChecker.Cfg, cfg.l = none ∧
      StepsTo mulChecker.step k (initList mulChecker (x.map Sum.inl ++ w.map Sum.inr)) cfg ∧
      (cfg = haltList mulChecker [true] ↔
        ∃ ps : List (Bool × Bool), ps.length + 1 = x.length ∧ w = pairBits ps ∧
          bitsVal (ps.map Prod.fst) * bitsVal (ps.map Prod.snd).reverse = bitsVal x) := by
  rw [mulChecker_initList, mulChecker_haltList]
  exact mulProg_run x w

/-- The multiplication checker, bundled with its alphabets. -/
abbrev mulCheckerAux : TM2ComputableAux (Bool ⊕ Bool) Bool :=
  ⟨mulChecker, Equiv.refl (Bool ⊕ Bool), Equiv.refl Bool⟩

end Machine

section Composite

/-- The binary digits of `a`, lowest first, filled up with zeros to `m` digits. -/
def padBits (m a : ℕ) : List Bool :=
  Nat.bits a ++ List.replicate (m - (Nat.bits a).length) false

/-- Filling up with zeros does not change the number. -/
theorem bitsVal_padBits (m a : ℕ) : bitsVal (padBits m a) = a := by
  rw [padBits, bitsVal_append_replicate, bitsVal_bits]

/-- A number below `2 ^ m` has `m` digits after filling up. -/
theorem length_padBits {m a : ℕ} (h : a < 2 ^ m) : (padBits m a).length = m := by
  have h' : (Nat.bits a).length ≤ m := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.2 h
  rw [padBits, List.length_append, List.length_replicate]
  omega

/-- A number `n` is a product of two numbers greater than one exactly when it is the product of
two numbers that can be written with one binary digit less than `n`: the form in which the
multiplication checker finds a factorisation. -/
theorem exists_pairs_iff_composite (n : ℕ) :
    (∃ ps : List (Bool × Bool), ps.length + 1 = (Nat.bits n).length ∧
        bitsVal (ps.map Prod.fst) * bitsVal (ps.map Prod.snd).reverse = n) ↔
      ∃ a b, 2 ≤ a ∧ 2 ≤ b ∧ n = a * b := by
  constructor
  · rintro ⟨ps, hlen, hprod⟩
    have ha := bitsVal_lt (ps.map Prod.fst)
    have hb := bitsVal_lt (ps.map Prod.snd).reverse
    rw [List.length_map] at ha
    rw [List.length_reverse, List.length_map] at hb
    have hn : 2 ^ ps.length ≤ n := by
      rw [← Nat.lt_size, ← Nat.size_eq_bits_len]
      omega
    refine ⟨_, _, ?_, ?_, hprod.symm⟩
    · by_contra h
      have h1 : bitsVal (ps.map Prod.fst) ≤ 1 := by omega
      have := Nat.mul_le_mul_right (bitsVal (ps.map Prod.snd).reverse) h1
      omega
    · by_contra h
      have h1 : bitsVal (ps.map Prod.snd).reverse ≤ 1 := by omega
      have := Nat.mul_le_mul_left (bitsVal (ps.map Prod.fst)) h1
      omega
  · rintro ⟨a, b, ha, hb, rfl⟩
    have hpos : 0 < (a * b).size := Nat.size_pos.2 (Nat.mul_pos (by omega) (by omega))
    obtain ⟨m, hm⟩ : ∃ m, (a * b).size = m + 1 := ⟨(a * b).size - 1, by omega⟩
    have hlt : a * b < 2 ^ (m + 1) := hm ▸ Nat.lt_size_self (a * b)
    rw [pow_succ] at hlt
    have ham : a < 2 ^ m := by nlinarith
    have hbm : b < 2 ^ m := by nlinarith
    refine ⟨List.zip (padBits m a) (padBits m b).reverse, ?_, ?_⟩
    · rw [List.length_zip, List.length_reverse, length_padBits ham, length_padBits hbm,
        Nat.size_eq_bits_len, hm]
      simp
    · rw [List.map_fst_zip (by rw [List.length_reverse, length_padBits ham, length_padBits hbm]),
        List.map_snd_zip (by rw [List.length_reverse, length_padBits ham, length_padBits hbm]),
        List.reverse_reverse, bitsVal_padBits, bitsVal_padBits]

end Composite

end Complexity.TM2

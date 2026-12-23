import Canon.Lemmas.Complexity.SqrtTwo
import Canon.Lemmas.TM2.BinaryMul
import Mathlib.Computability.Encoding

/-!
# A stack machine that writes rational approximations of `1/√2`

`Turing.FinTM2.sqrtTwoComputer sg im` is started on `n` letters. It keeps the binary digits of
the pair `(p, q) = Complexity.sqrtTwoPair k`, lowest digits first and padded with zeros, as a word
of pairs of digits on one stack; for each letter of its input it replaces `(p, q)` by
`(p + 2 q, p + q)` in one pass with two carries. At the end it writes, over Mathlib's alphabet
`Computability.Γ'`, the integers `± q`, `p` and then either `0`, `1` or `± q`, `p`: each as a
sign bit and a binary numeral, highest digit first and without zeros at the high end, followed
by a comma. It halts within `(2 * n + 9) ^ 2` steps.

## Main declarations

* `Turing.FinTM2.SqrtTwo.prog`, `Turing.FinTM2.sqrtTwoComputer`: the program and the machine.
* `Turing.FinTM2.SqrtTwo.addPairs`: one pass of the addition, on words of pairs of digits.
* `Turing.FinTM2.SqrtTwo.word`: the word that the machine writes.
* `Turing.FinTM2.sqrtTwoAux`, `Turing.FinTM2.sqrtTwoAux_outputsInTime`: the machine with its
  alphabets, and its output within the time bound.
-/

namespace Turing.FinTM2

open StateTransition TM2 Complexity Complexity.TM2 Computability

namespace SqrtTwo

/-- One pass of the addition on a word of pairs of binary digits `(pᵢ, qᵢ)`, lowest first: the
digits of `p + 2 q` and of `p + q`, with the carry `c₁` of the sum `p + q`, the carry `c₂` of the
sum `p + 2 q` and the digit `r` of `q` one place lower. The result is two pairs longer. -/
def addPairs : List (Bool × Bool) → Bool → Bool → Bool → List (Bool × Bool)
  | [], c₁, c₂, r => [(r ^^ c₂, c₁), (r && c₂, false)]
  | x :: l, c₁, c₂, r =>
    (x.1 ^^ (r ^^ c₂), x.1 ^^ (x.2 ^^ c₁)) ::
      addPairs l (carryBit x.1 x.2 c₁) (carryBit x.1 r c₂) x.2

/-- The first digits after a pass are those of `p + 2 q`. -/
theorem bitsVal_fst_addPairs : ∀ (l : List (Bool × Bool)) (c₁ c₂ r : Bool),
    bitsVal ((addPairs l c₁ c₂ r).map Prod.fst) =
      bitsVal (l.map Prod.fst) + 2 * bitsVal (l.map Prod.snd) + r.toNat + c₂.toNat
  | [], c₁, c₂, r => by
    cases c₂ <;> cases r <;> simp [addPairs, bitsVal]
  | x :: l, c₁, c₂, r => by
    have ih := bitsVal_fst_addPairs l (carryBit x.1 x.2 c₁) (carryBit x.1 r c₂) x.2
    simp only [addPairs, List.map_cons, bitsVal] at ih ⊢
    rw [ih]
    obtain ⟨p, q⟩ := x
    cases p <;> cases q <;> cases c₂ <;> cases r <;> simp [carryBit] <;> omega

/-- The second digits after a pass are those of `p + q`. -/
theorem bitsVal_snd_addPairs : ∀ (l : List (Bool × Bool)) (c₁ c₂ r : Bool),
    bitsVal ((addPairs l c₁ c₂ r).map Prod.snd) =
      bitsVal (l.map Prod.fst) + bitsVal (l.map Prod.snd) + c₁.toNat
  | [], c₁, c₂, r => by
    cases c₁ <;> simp [addPairs, bitsVal]
  | x :: l, c₁, c₂, r => by
    have ih := bitsVal_snd_addPairs l (carryBit x.1 x.2 c₁) (carryBit x.1 r c₂) x.2
    simp only [addPairs, List.map_cons, bitsVal] at ih ⊢
    rw [ih]
    obtain ⟨p, q⟩ := x
    cases p <;> cases q <;> cases c₁ <;> simp [carryBit] <;> omega

/-- A pass makes the word two pairs longer. -/
theorem length_addPairs : ∀ (l : List (Bool × Bool)) (c₁ c₂ r : Bool),
    (addPairs l c₁ c₂ r).length = l.length + 2
  | [], c₁, c₂, r => rfl
  | x :: l, c₁, c₂, r => by
    rw [addPairs, List.length_cons, length_addPairs l, List.length_cons]

/-- The word of pairs of digits after `n` passes, from the pair `(1, 1)`. -/
def digits : ℕ → List (Bool × Bool)
  | 0 => [(true, true)]
  | n + 1 => addPairs (digits n) false false false

/-- After `n` passes the word holds the digits of the `n`-th pair. -/
theorem bitsVal_digits (n : ℕ) :
    bitsVal ((digits n).map Prod.fst) = (sqrtTwoPair n).1 ∧
      bitsVal ((digits n).map Prod.snd) = (sqrtTwoPair n).2 := by
  induction n with
  | zero => simp [digits, sqrtTwoPair, bitsVal]
  | succ n ih =>
    rw [digits, bitsVal_fst_addPairs, bitsVal_snd_addPairs, ih.1, ih.2]
    simp [sqrtTwoPair]

/-- After `n` passes the word has `2 * n + 1` pairs. -/
theorem length_digits (n : ℕ) : (digits n).length = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [digits, length_addPairs, ih]
    ring

/-- The four stacks of the machine: input, output, the word of pairs of digits, and a stack on
which that word is turned over. -/
inductive Stack
  | inp
  | out
  | a
  | b
  deriving DecidableEq

instance : Fintype Stack :=
  ⟨{.inp, .out, .a, .b}, fun k => by cases k <;> decide⟩

/-- The labels of the machine. The labels `emit`, `strip` and `restore` carry the number `(r, d)`
of the integer being written: `r` tells the real part from the imaginary part and `d` the
numerator from the denominator. -/
inductive Label
  | init
  | iter
  | add
  | back
  | emit (r d : Bool)
  | strip (r d : Bool)
  | restore (r d : Bool)
  | clear
  deriving DecidableEq, Fintype

/-- The alphabets of the machine: letters `true` on the input stack, Mathlib's alphabet
`Computability.Γ'` on the output stack, pairs of digits on the other two. -/
abbrev Γ : Stack → Type
  | .inp => Bool
  | .out => Γ'
  | .a => Bool × Bool
  | .b => Bool × Bool

/-- The internal state of the machine: the last pair read, the two carries and the digit one
place lower, and the last letter read from the output stack. -/
abbrev State : Type := Option (Bool × Bool) × (Bool × Bool × Bool) × Option Γ'

/-- The stacks of the machine with given contents. -/
def stk (i : List Bool) (o : List Γ') (a b : List (Bool × Bool)) : ∀ k, List (Γ k)
  | .inp => i
  | .out => o
  | .a => a
  | .b => b

variable (i i' : List Bool) (o o' : List Γ') (a a' b b' : List (Bool × Bool))

/-- The input stack of `stk`. -/
@[simp] theorem stk_inp : stk i o a b .inp = i := rfl
/-- The output stack of `stk`. -/
@[simp] theorem stk_out : stk i o a b .out = o := rfl
/-- The stack `a` of `stk`. -/
@[simp] theorem stk_a : stk i o a b .a = a := rfl
/-- The stack `b` of `stk`. -/
@[simp] theorem stk_b : stk i o a b .b = b := rfl

/-- Replacing the input stack. -/
@[simp] theorem update_stk_inp : Function.update (stk i o a b) .inp i' = stk i' o a b := by
  funext k; cases k <;> rfl

/-- Replacing the output stack. -/
@[simp] theorem update_stk_out : Function.update (stk i o a b) .out o' = stk i o' a b := by
  funext k; cases k <;> rfl

/-- Replacing the stack `a`. -/
@[simp] theorem update_stk_a : Function.update (stk i o a b) .a a' = stk i o a' b := by
  funext k; cases k <;> rfl

/-- Replacing the stack `b`. -/
@[simp] theorem update_stk_b : Function.update (stk i o a b) .b b' = stk i o a b' := by
  funext k; cases k <;> rfl

/-- The digit of a pair that the integer number `d` uses: the first for a denominator, the
second for a numerator. -/
def sel (d : Bool) (x : Bool × Bool) : Bool :=
  bif d then x.2 else x.1

/-- The sign bit of the integer number `(r, d)`: denominators are positive, the numerator of the
real part has the sign `sg` and that of the imaginary part the sign `im`. -/
def sign (sg : Bool) (im : Option Bool) (r d : Bool) : Bool :=
  d && (bif r then sg else im.getD false)

/-- The program of the machine, label by label.

* `init`: write the pair of digits `(1, 1)` on the stack `a`.
* `iter`: read a letter of the input and go to `add` with the carries reset; at the end of the
  input, write the integers `0` and `1` if there is no imaginary part, and go to `emit`.
* `add`: one pass of the addition, from the stack `a` to the stack `b`.
* `back`: move the stack `b` back to the stack `a`.
* `emit r d`: write the digits of one of the two numbers on the output stack, lowest first, and
  move the pairs to the stack `b`.
* `strip r d`: drop the zeros on top of the output stack and write the sign bit.
* `restore r d`: move the stack `b` back to the stack `a`, write a comma and go to the next
  integer, or to `clear` after the last one.
* `clear`: empty the stack `a`, reset the state and halt. -/
def prog (sg : Bool) (im : Option Bool) : Label → TM2.Stmt Γ Label State
  | .init => .push .a (fun _ => (true, true)) (.goto fun _ => .iter)
  | .iter => .pop .inp (fun _ o => (o.map fun _ => (false, false), (false, false, false), none))
      (.branch (fun s => s.1.isSome) (.goto fun _ => .add)
        (match im with
          | none =>
            .push .out (fun _ => Γ'.comma) (.push .out (fun _ => Γ'.bit true)
              (.push .out (fun _ => Γ'.bit false) (.push .out (fun _ => Γ'.comma)
                (.push .out (fun _ => Γ'.bit false) (.push .out (fun _ => Γ'.bit false)
                  (.push .out (fun _ => Γ'.comma) (.goto fun _ => .emit true false)))))))
          | some _ => .push .out (fun _ => Γ'.comma) (.goto fun _ => .emit false false)))
  | .add => .pop .a (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .b (fun s => ((s.1.getD default).1 ^^ (s.2.1.2.2 ^^ s.2.1.2.1),
            (s.1.getD default).1 ^^ ((s.1.getD default).2 ^^ s.2.1.1)))
          (.load (fun s => (s.1, (carryBit (s.1.getD default).1 (s.1.getD default).2 s.2.1.1,
              carryBit (s.1.getD default).1 s.2.1.2.2 s.2.1.2.1, (s.1.getD default).2), s.2.2))
            (.goto fun _ => .add)))
        (.push .b (fun s => (s.2.1.2.2 ^^ s.2.1.2.1, s.2.1.1))
          (.push .b (fun s => (s.2.1.2.2 && s.2.1.2.1, false)) (.goto fun _ => .back))))
  | .back => .pop .b (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .a (fun s => s.1.getD default) (.goto fun _ => .back))
        (.goto fun _ => .iter))
  | .emit r d => .pop .a (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .out (fun s => Γ'.bit (sel d (s.1.getD default)))
          (.push .b (fun s => s.1.getD default) (.goto fun _ => .emit r d)))
        (.goto fun _ => .strip r d))
  | .strip r d => .pop .out (fun s o => (s.1, s.2.1, o))
      (.branch (fun s => s.2.2 == some (Γ'.bit false)) (.goto fun _ => .strip r d)
        (.push .out (fun s => s.2.2.getD (Γ'.bit true))
          (.push .out (fun _ => Γ'.bit (sign sg im r d)) (.goto fun _ => .restore r d))))
  | .restore r d => .pop .b (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .a (fun s => s.1.getD default) (.goto fun _ => .restore r d))
        (bif r && d then .goto fun _ => .clear
          else .push .out (fun _ => Γ'.comma) (.goto fun _ => .emit (r || d) (!d))))
  | .clear => .pop .a (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome) (.goto fun _ => .clear)
        (.load (fun _ => (none, (false, false, false), none)) .halt))

end SqrtTwo

/-- The machine that, on `n` letters, writes the integers `± q`, `p` and then `0`, `1` (for
`im = none`) or `± q`, `p` (for `im = some t`), where `(p, q)` is the `n`-th pair of
`Complexity.sqrtTwoPair`; the sign of the first integer is negative when `sg` holds, that of the
third one when `t` holds. -/
abbrev sqrtTwoComputer (sg : Bool) (im : Option Bool) : FinTM2 where
  K := SqrtTwo.Stack
  k₀ := .inp
  k₁ := .out
  Γ := SqrtTwo.Γ
  Λ := SqrtTwo.Label
  main := .init
  σ := SqrtTwo.State
  initialState := (none, (false, false, false), none)
  Γk₀Fin := (inferInstance : Fintype Bool)
  m := SqrtTwo.prog sg im

namespace SqrtTwo

variable (sg : Bool) (im : Option Bool) (i : List Bool) (o : List Γ') (a b : List (Bool × Bool))
  (s : State)

/-- The initial configuration of the machine. -/
theorem initList_eq (w : List Bool) :
    initList (sqrtTwoComputer sg im) w =
      ⟨some .init, (none, (false, false, false), none), stk w [] [] []⟩ := by
  unfold initList
  congr 1
  funext k
  cases k <;> rfl

/-- The halting configurations of the machine. -/
theorem haltList_eq (v : List Γ') :
    haltList (sqrtTwoComputer sg im) v =
      ⟨none, (none, (false, false, false), none), stk [] v [] []⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

/-- The first step writes the pair of digits `(1, 1)`. -/
theorem step_init :
    (sqrtTwoComputer sg im).step ⟨some .init, s, stk i o a b⟩ =
      some ⟨some .iter, s, stk i o ((true, true) :: a) b⟩ := by
  simp [prog, TM2.stepAux]
  rfl

/-- A letter of the input starts a pass, with the carries reset. -/
theorem step_iter_cons (x : Bool) :
    (sqrtTwoComputer sg im).step ⟨some .iter, s, stk (x :: i) o a b⟩ =
      some ⟨some .add, (some (false, false), (false, false, false), none), stk i o a b⟩ := by
  simp [prog, TM2.stepAux]
  rfl

/-- The word written at the end of the input: the integers `0` and `1` when there is no imaginary
part, and a comma. -/
def tailWord : Option Bool → List Γ'
  | none => [Γ'.comma, Γ'.bit false, Γ'.bit false, Γ'.comma, Γ'.bit false, Γ'.bit true, Γ'.comma]
  | some _ => [Γ'.comma]

/-- At the end of the input the machine starts to write. -/
theorem step_iter_nil :
    (sqrtTwoComputer sg im).step ⟨some .iter, s, stk [] o a b⟩ =
      some ⟨some (.emit im.isNone false), (none, (false, false, false), none),
        stk [] (tailWord im ++ o) a b⟩ := by
  cases im <;> simp [prog, TM2.stepAux, tailWord] <;> rfl

/-- The pass, a pair of digits: the digits of the two sums go to the stack `b`. -/
theorem step_add_cons (x : Bool × Bool) :
    (sqrtTwoComputer sg im).step ⟨some .add, s, stk i o (x :: a) b⟩ =
      some ⟨some .add, (some x, (carryBit x.1 x.2 s.2.1.1, carryBit x.1 s.2.1.2.2 s.2.1.2.1, x.2),
        s.2.2), stk i o a ((x.1 ^^ (s.2.1.2.2 ^^ s.2.1.2.1), x.1 ^^ (x.2 ^^ s.2.1.1)) :: b)⟩ := by
  simp [prog, TM2.stepAux]
  rfl

/-- The pass, the end of the word: the last digits of the two sums follow. -/
theorem step_add_nil :
    (sqrtTwoComputer sg im).step ⟨some .add, s, stk i o [] b⟩ =
      some ⟨some .back, (none, s.2), stk i o []
        ((s.2.1.2.2 && s.2.1.2.1, false) :: (s.2.1.2.2 ^^ s.2.1.2.1, s.2.1.1) :: b)⟩ := by
  simp [prog, TM2.stepAux]
  rfl

/-- Moving back, a pair: it is moved from `b` to `a`. -/
theorem step_back_cons (x : Bool × Bool) :
    (sqrtTwoComputer sg im).step ⟨some .back, s, stk i o a (x :: b)⟩ =
      some ⟨some .back, (some x, s.2), stk i o (x :: a) b⟩ := by
  simp [prog, TM2.stepAux]
  rfl

/-- Moving back, `b` is empty: the next letter of the input is read. -/
theorem step_back_nil :
    (sqrtTwoComputer sg im).step ⟨some .back, s, stk i o a []⟩ =
      some ⟨some .iter, (none, s.2), stk i o a []⟩ := by
  simp [prog, TM2.stepAux]
  rfl

/-- Writing, a pair: its digit goes to the output stack and the pair to `b`. -/
theorem step_emit_cons (r d : Bool) (x : Bool × Bool) :
    (sqrtTwoComputer sg im).step ⟨some (.emit r d), s, stk i o (x :: a) b⟩ =
      some ⟨some (.emit r d), (some x, s.2), stk i (Γ'.bit (sel d x) :: o) a (x :: b)⟩ := by
  simp [prog, TM2.stepAux]
  rfl

/-- Writing, the end of the word: the zeros at the high end are dropped next. -/
theorem step_emit_nil (r d : Bool) :
    (sqrtTwoComputer sg im).step ⟨some (.emit r d), s, stk i o [] b⟩ =
      some ⟨some (.strip r d), (none, s.2), stk i o [] b⟩ := by
  simp [prog, TM2.stepAux]
  rfl

/-- Dropping zeros, a zero: it is dropped. -/
theorem step_strip_false (r d : Bool) :
    (sqrtTwoComputer sg im).step ⟨some (.strip r d), s, stk i (Γ'.bit false :: o) a b⟩ =
      some ⟨some (.strip r d), (s.1, s.2.1, some (Γ'.bit false)), stk i o a b⟩ := by
  simp [prog, TM2.stepAux]
  rfl

/-- Dropping zeros, a one: it stays, and the sign bit is written. -/
theorem step_strip_true (r d : Bool) :
    (sqrtTwoComputer sg im).step ⟨some (.strip r d), s, stk i (Γ'.bit true :: o) a b⟩ =
      some ⟨some (.restore r d), (s.1, s.2.1, some (Γ'.bit true)),
        stk i (Γ'.bit (sign sg im r d) :: Γ'.bit true :: o) a b⟩ := by
  simp [prog, TM2.stepAux]
  rfl

/-- Restoring, a pair: it is moved from `b` to `a`. -/
theorem step_restore_cons (r d : Bool) (x : Bool × Bool) :
    (sqrtTwoComputer sg im).step ⟨some (.restore r d), s, stk i o a (x :: b)⟩ =
      some ⟨some (.restore r d), (some x, s.2), stk i o (x :: a) b⟩ := by
  simp [prog, TM2.stepAux]
  rfl

/-- Restoring, `b` is empty and an integer remains to be written: a comma, and the next
integer. -/
theorem step_restore_nil (r d : Bool) (h : (r && d) = false) :
    (sqrtTwoComputer sg im).step ⟨some (.restore r d), s, stk i o a []⟩ =
      some ⟨some (.emit (r || d) (!d)), (none, s.2), stk i (Γ'.comma :: o) a []⟩ := by
  simp [prog, TM2.stepAux, h]
  rfl

/-- Restoring, `b` is empty after the last integer: the stack `a` is emptied next. -/
theorem step_restore_last :
    (sqrtTwoComputer sg im).step ⟨some (.restore true true), s, stk i o a []⟩ =
      some ⟨some .clear, (none, s.2), stk i o a []⟩ := by
  simp [prog, TM2.stepAux]
  rfl

/-- Clearing, a pair: it is dropped. -/
theorem step_clear_cons (x : Bool × Bool) :
    (sqrtTwoComputer sg im).step ⟨some .clear, s, stk i o (x :: a) b⟩ =
      some ⟨some .clear, (some x, s.2), stk i o a b⟩ := by
  simp [prog, TM2.stepAux]
  rfl

/-- Clearing, done: the machine halts. -/
theorem step_clear_nil :
    (sqrtTwoComputer sg im).step ⟨some .clear, s, stk [] o [] []⟩ =
      some (haltList (sqrtTwoComputer sg im) o) := by
  rw [haltList_eq]
  simp [prog, TM2.stepAux]
  rfl

/-- The pass: the digits of the two sums go to the stack `b`, highest on top. -/
theorem stepsTo_add : ∀ (a : List (Bool × Bool)) (s : State) (b : List (Bool × Bool)),
    ∃ s', StepsTo (sqrtTwoComputer sg im).step (a.length + 1)
      ⟨some .add, s, stk i o a b⟩
      ⟨some .back, s', stk i o [] ((addPairs a s.2.1.1 s.2.1.2.1 s.2.1.2.2).reverse ++ b)⟩
  | [], s, b => by
    have e : (addPairs [] s.2.1.1 s.2.1.2.1 s.2.1.2.2).reverse ++ b =
        (s.2.1.2.2 && s.2.1.2.1, false) :: (s.2.1.2.2 ^^ s.2.1.2.1, s.2.1.1) :: b := by
      simp [addPairs]
    rw [e]
    exact ⟨_, StepsTo.single (step_add_nil sg im i o b s)⟩
  | x :: a, s, b => by
    obtain ⟨s', h⟩ := stepsTo_add a
      (some x, (carryBit x.1 x.2 s.2.1.1, carryBit x.1 s.2.1.2.2 s.2.1.2.1, x.2), s.2.2)
      ((x.1 ^^ (s.2.1.2.2 ^^ s.2.1.2.1), x.1 ^^ (x.2 ^^ s.2.1.1)) :: b)
    refine ⟨s', ?_⟩
    have e : (addPairs (x :: a) s.2.1.1 s.2.1.2.1 s.2.1.2.2).reverse ++ b =
        (addPairs a (carryBit x.1 x.2 s.2.1.1) (carryBit x.1 s.2.1.2.2 s.2.1.2.1) x.2).reverse ++
          (x.1 ^^ (s.2.1.2.2 ^^ s.2.1.2.1), x.1 ^^ (x.2 ^^ s.2.1.1)) :: b := by
      simp [addPairs]
    rw [e]
    exact StepsTo.head (step_add_cons sg im i o a b s x) h

/-- The loop that moves the stack `b` back to the stack `a`. -/
theorem stepsTo_back : ∀ (b : List (Bool × Bool)) (s : State) (a : List (Bool × Bool)),
    ∃ s', StepsTo (sqrtTwoComputer sg im).step (b.length + 1)
      ⟨some .back, s, stk i o a b⟩ ⟨some .iter, s', stk i o (b.reverse ++ a) []⟩ := by
  intro b
  induction b with
  | nil => exact fun s a => ⟨_, StepsTo.single (step_back_nil sg im i o a s)⟩
  | cons x b ih =>
    intro s a
    obtain ⟨s', h⟩ := ih (some x, s.2) (x :: a)
    refine ⟨s', ?_⟩
    have e : (x :: b).reverse ++ a = b.reverse ++ x :: a := by simp
    rw [e]
    exact StepsTo.head (step_back_cons sg im i o a b s x) h

/-- One round, for one letter of the input: a pass and the way back. -/
theorem stepsTo_round (x : Bool) :
    ∃ s', StepsTo (sqrtTwoComputer sg im).step (2 * a.length + 5)
      ⟨some .iter, s, stk (x :: i) o a []⟩
      ⟨some .iter, s', stk i o (addPairs a false false false) []⟩ := by
  have h₁ := StepsTo.single (step_iter_cons sg im i o a [] s x)
  obtain ⟨s₂, h₂⟩ := stepsTo_add sg im i o a
    (some (false, false), (false, false, false), none) []
  rw [List.append_nil] at h₂
  obtain ⟨s₃, h₃⟩ := stepsTo_back sg im i o (addPairs a false false false).reverse s₂ []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse, length_addPairs] at h₃
  refine ⟨s₃, ?_⟩
  have e : 2 * a.length + 5 = 1 + (a.length + 1) + (a.length + 2 + 1) := by ring
  rw [e]
  exact (h₁.trans h₂).trans h₃

/-- The rounds for `n` letters of the input. -/
theorem stepsTo_rounds (n : ℕ) : ∀ (m : ℕ) (s : State),
    ∃ s' t, t ≤ n * (4 * (m + n) + 7) ∧ StepsTo (sqrtTwoComputer sg im).step t
      ⟨some .iter, s, stk (List.replicate n true ++ i) o (digits m) []⟩
      ⟨some .iter, s', stk i o (digits (m + n)) []⟩ := by
  induction n with
  | zero => exact fun m s => ⟨s, 0, Nat.zero_le _, StepsTo.refl _ _⟩
  | succ n ih =>
    intro m s
    obtain ⟨s₁, h₁⟩ := stepsTo_round sg im (List.replicate n true ++ i) o (digits m) s true
    obtain ⟨s₂, t, ht, h₂⟩ := ih (m + 1) s₁
    have e : m + 1 + n = m + (n + 1) := by ring
    rw [e] at h₂
    refine ⟨s₂, 2 * (digits m).length + 5 + t, ?_, h₁.trans h₂⟩
    rw [length_digits]
    have e' : (n + 1) * (4 * (m + (n + 1)) + 7) =
        n * (4 * (m + 1 + n) + 7) + (4 * (m + (n + 1)) + 7) := by ring
    rw [e']
    omega

/-- The writing loop: the digits of one of the two numbers go to the output stack, highest on
top, and the pairs to the stack `b`. -/
theorem stepsTo_emit (r d : Bool) : ∀ (a : List (Bool × Bool)) (s : State) (o : List Γ')
    (b : List (Bool × Bool)),
    ∃ s', StepsTo (sqrtTwoComputer sg im).step (a.length + 1)
      ⟨some (.emit r d), s, stk i o a b⟩
      ⟨some (.strip r d), s', stk i (((a.map (sel d)).reverse).map Γ'.bit ++ o) []
        (a.reverse ++ b)⟩ := by
  intro a
  induction a with
  | nil => exact fun s o b => ⟨_, StepsTo.single (step_emit_nil sg im i o b s r d)⟩
  | cons x a ih =>
    intro s o b
    obtain ⟨s', h⟩ := ih (some x, s.2) (Γ'.bit (sel d x) :: o) (x :: b)
    refine ⟨s', ?_⟩
    have e₁ : (((x :: a).map (sel d)).reverse).map Γ'.bit ++ o =
        ((a.map (sel d)).reverse).map Γ'.bit ++ Γ'.bit (sel d x) :: o := by simp
    have e₂ : (x :: a).reverse ++ b = a.reverse ++ x :: b := by simp
    rw [e₁, e₂]
    exact StepsTo.head (step_emit_cons sg im i o a b s r d x) h

/-- The loop that drops the zeros at the high end of a number that is not zero, and writes the
sign bit. -/
theorem stepsTo_strip (r d : Bool) : ∀ (D : List Bool) (s : State), true ∈ D →
    ∃ s' t, t ≤ D.length ∧ StepsTo (sqrtTwoComputer sg im).step t
      ⟨some (.strip r d), s, stk i (D.map Γ'.bit ++ o) a b⟩
      ⟨some (.restore r d), s',
        stk i (Γ'.bit (sign sg im r d) :: (D.dropWhile fun x => !x).map Γ'.bit ++ o) a b⟩ := by
  intro D
  induction D with
  | nil => exact fun s h => absurd h (by simp)
  | cons x D ih =>
    intro s h
    cases x
    · obtain ⟨s', t, ht, h'⟩ := ih (s.1, s.2.1, some (Γ'.bit false)) (by simpa using h)
      refine ⟨s', t + 1, by simpa using ht, ?_⟩
      have e : (false :: D).dropWhile (fun x => !x) = D.dropWhile fun x => !x := by simp
      rw [e]
      exact StepsTo.head (step_strip_false sg im i (D.map Γ'.bit ++ o) a b s r d) h'
    · refine ⟨(s.1, s.2.1, some (Γ'.bit true)), 1, by simp, ?_⟩
      have e : (true :: D).dropWhile (fun x => !x) = true :: D := by simp
      rw [e]
      exact StepsTo.single (step_strip_true sg im i (D.map Γ'.bit ++ o) a b s r d)

/-- The loop that moves the stack `b` back to the stack `a` after an integer is written. -/
theorem stepsTo_restore (r d : Bool) : ∀ (b : List (Bool × Bool)) (s : State)
    (a : List (Bool × Bool)),
    ∃ s', StepsTo (sqrtTwoComputer sg im).step b.length
      ⟨some (.restore r d), s, stk i o a b⟩
      ⟨some (.restore r d), s', stk i o (b.reverse ++ a) []⟩ := by
  intro b
  induction b with
  | nil => exact fun s a => ⟨s, StepsTo.refl _ _⟩
  | cons x b ih =>
    intro s a
    obtain ⟨s', h⟩ := ih (some x, s.2) (x :: a)
    refine ⟨s', ?_⟩
    have e : (x :: b).reverse ++ a = b.reverse ++ x :: a := by simp
    rw [e]
    exact StepsTo.head (step_restore_cons sg im i o a b s r d x) h

/-- The binary numeral of a number, highest digit first, as a word of bit symbols. -/
def numeral (v : ℕ) : List Γ' :=
  ((Nat.bits v).map Γ'.bit).reverse

/-- A list of digits whose number is not zero contains a one. -/
theorem true_mem_of_bitsVal_ne_zero : ∀ l : List Bool, bitsVal l ≠ 0 → true ∈ l
  | [], h => absurd rfl h
  | x :: l, h => by
    cases x
    · have h' : bitsVal l ≠ 0 := fun h0 => h (by simp [bitsVal, h0])
      exact List.mem_cons_of_mem _ (true_mem_of_bitsVal_ne_zero l h')
    · exact List.mem_cons_self

/-- Writing one integer: its numeral, without zeros at the high end, and its sign bit are put on
the output stack, and the word of pairs is back on the stack `a`. -/
theorem stepsTo_block (r d : Bool) (h : bitsVal (a.map (sel d)) ≠ 0) :
    ∃ s' t, t ≤ 3 * a.length + 1 ∧ StepsTo (sqrtTwoComputer sg im).step t
      ⟨some (.emit r d), s, stk i o a []⟩
      ⟨some (.restore r d), s',
        stk i (Γ'.bit (sign sg im r d) :: numeral (bitsVal (a.map (sel d))) ++ o) a []⟩ := by
  obtain ⟨s₁, h₁⟩ := stepsTo_emit sg im i r d a s o []
  rw [List.append_nil] at h₁
  have hmem : true ∈ (a.map (sel d)).reverse :=
    List.mem_reverse.2 (true_mem_of_bitsVal_ne_zero _ h)
  obtain ⟨s₂, t₂, ht₂, h₂⟩ := stepsTo_strip sg im i o [] a.reverse r d
    (a.map (sel d)).reverse s₁ hmem
  obtain ⟨s₃, h₃⟩ := stepsTo_restore sg im i
    (Γ'.bit (sign sg im r d) ::
      ((a.map (sel d)).reverse.dropWhile fun x => !x).map Γ'.bit ++ o) r d a.reverse s₂ []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h₃
  have e : ((a.map (sel d)).reverse.dropWhile fun x => !x).map Γ'.bit =
      numeral (bitsVal (a.map (sel d))) := by
    have h' := reverse_dropWhile_not_eq_bits (a.map (sel d)).reverse
    rw [List.reverse_reverse] at h'
    rw [numeral, ← h', List.map_reverse, List.reverse_reverse]
  rw [e] at h₂ h₃
  refine ⟨s₃, a.length + 1 + t₂ + a.length, ?_, (h₁.trans h₂).trans h₃⟩
  simp only [List.length_reverse, List.length_map] at ht₂
  omega

/-- The clearing loop empties the stack `a` and halts. -/
theorem stepsTo_clear : ∀ (a : List (Bool × Bool)) (s : State),
    StepsTo (sqrtTwoComputer sg im).step (a.length + 1)
      ⟨some .clear, s, stk [] o a []⟩ (haltList (sqrtTwoComputer sg im) o) := by
  intro a
  induction a with
  | nil => exact fun s => StepsTo.single (step_clear_nil sg im o s)
  | cons x a ih => exact fun s => StepsTo.head (step_clear_cons sg im [] o a [] s x) (ih _)

/-- Writing the real part: the last two integers. -/
theorem stepsTo_real (hp : bitsVal (a.map Prod.fst) ≠ 0) (hq : bitsVal (a.map Prod.snd) ≠ 0) :
    ∃ t, t ≤ 7 * a.length + 5 ∧ StepsTo (sqrtTwoComputer sg im).step t
      ⟨some (.emit true false), s, stk [] o a []⟩
      (haltList (sqrtTwoComputer sg im) (Γ'.bit sg :: numeral (bitsVal (a.map Prod.snd)) ++
        Γ'.comma :: (Γ'.bit false :: numeral (bitsVal (a.map Prod.fst)) ++ o))) := by
  obtain ⟨s₁, t₁, ht₁, h₁⟩ := stepsTo_block sg im [] o a s true false hp
  have h₂ := StepsTo.single (step_restore_nil sg im []
    (Γ'.bit (sign sg im true false) :: numeral (bitsVal (a.map (sel false))) ++ o) a s₁
    true false rfl)
  obtain ⟨s₃, t₃, ht₃, h₃⟩ := stepsTo_block sg im []
    (Γ'.comma :: Γ'.bit (sign sg im true false) :: numeral (bitsVal (a.map (sel false))) ++ o)
    a (none, s₁.2) true true hq
  have h₄ := StepsTo.single (step_restore_last sg im []
    (Γ'.bit (sign sg im true true) :: numeral (bitsVal (a.map (sel true))) ++
      (Γ'.comma :: (Γ'.bit (sign sg im true false) :: numeral (bitsVal (a.map (sel false))) ++ o)))
    a s₃)
  have h₅ := stepsTo_clear sg im
    (Γ'.bit (sign sg im true true) :: numeral (bitsVal (a.map (sel true))) ++
      (Γ'.comma :: (Γ'.bit (sign sg im true false) :: numeral (bitsVal (a.map (sel false))) ++ o)))
    a (none, s₃.2)
  have e₁ : sign sg im true true = sg := by simp [sign]
  have e₂ : sign sg im true false = false := by simp [sign]
  have e₃ : a.map (sel true) = a.map Prod.snd := List.map_congr_left fun x _ => rfl
  have e₄ : a.map (sel false) = a.map Prod.fst := List.map_congr_left fun x _ => rfl
  have H := (((h₁.trans h₂).trans h₃).trans h₄).trans h₅
  rw [e₁, e₂, e₃, e₄] at H
  exact ⟨t₁ + 1 + t₃ + 1 + (a.length + 1), by omega, H⟩

/-- Writing the imaginary part, when there is one: the first two integers. -/
theorem stepsTo_imag (t : Bool) (hp : bitsVal (a.map Prod.fst) ≠ 0)
    (hq : bitsVal (a.map Prod.snd) ≠ 0) :
    ∃ s' n, n ≤ 6 * a.length + 4 ∧ StepsTo (sqrtTwoComputer sg (some t)).step n
      ⟨some (.emit false false), s, stk [] o a []⟩
      ⟨some (.emit true false), s', stk [] (Γ'.comma :: (Γ'.bit t ::
        numeral (bitsVal (a.map Prod.snd)) ++
          (Γ'.comma :: (Γ'.bit false :: numeral (bitsVal (a.map Prod.fst)) ++ o)))) a []⟩ := by
  obtain ⟨s₁, t₁, ht₁, h₁⟩ := stepsTo_block sg (some t) [] o a s false false hp
  have h₂ := StepsTo.single (step_restore_nil sg (some t) []
    (Γ'.bit (sign sg (some t) false false) :: numeral (bitsVal (a.map (sel false))) ++ o) a s₁
    false false rfl)
  obtain ⟨s₃, t₃, ht₃, h₃⟩ := stepsTo_block sg (some t) []
    (Γ'.comma :: (Γ'.bit (sign sg (some t) false false) ::
      numeral (bitsVal (a.map (sel false))) ++ o))
    a (none, s₁.2) false true hq
  have h₄ := StepsTo.single (step_restore_nil sg (some t) []
    (Γ'.bit (sign sg (some t) false true) :: numeral (bitsVal (a.map (sel true))) ++
      (Γ'.comma :: (Γ'.bit (sign sg (some t) false false) ::
        numeral (bitsVal (a.map (sel false))) ++ o)))
    a s₃ false true rfl)
  have e₁ : sign sg (some t) false true = t := by simp [sign]
  have e₂ : sign sg (some t) false false = false := by simp [sign]
  have e₃ : a.map (sel true) = a.map Prod.snd := List.map_congr_left fun x _ => rfl
  have e₄ : a.map (sel false) = a.map Prod.fst := List.map_congr_left fun x _ => rfl
  have H := ((h₁.trans h₂).trans h₃).trans h₄
  rw [e₁, e₂, e₃, e₄] at H
  exact ⟨_, t₁ + 1 + t₃ + 1, by omega, H⟩

/-- The word that the machine writes for the pair `(p, q)`: the integers `± q`, `p` and then `0`,
`1` or `± q`, `p`, each as a sign bit and a binary numeral, followed by a comma. -/
def word (sg : Bool) (im : Option Bool) (p q : ℕ) : List Γ' :=
  Γ'.bit sg :: numeral q ++ Γ'.comma :: (Γ'.bit false :: numeral p ++
    match im with
    | none => tailWord none
    | some t => Γ'.comma :: (Γ'.bit t :: numeral q ++
        (Γ'.comma :: (Γ'.bit false :: numeral p ++ tailWord (some t)))))

/-- On `n` letters the machine halts with the word of the `n`-th pair, within `(2 * n + 9) ^ 2`
steps. -/
theorem exists_stepsTo (n : ℕ) :
    ∃ t, t ≤ (2 * n + 9) ^ 2 ∧ StepsTo (sqrtTwoComputer sg im).step t
      (initList (sqrtTwoComputer sg im) (List.replicate n true))
      (haltList (sqrtTwoComputer sg im) (word sg im (sqrtTwoPair n).1 (sqrtTwoPair n).2)) := by
  rw [initList_eq]
  have h₁ := StepsTo.single (step_init sg im (List.replicate n true) [] [] []
    (none, (false, false, false), none))
  obtain ⟨s₂, t₂, ht₂, h₂⟩ := stepsTo_rounds sg im [] [] n 0 (none, (false, false, false), none)
  rw [List.append_nil, Nat.zero_add] at h₂
  have h₃ := StepsTo.single (step_iter_nil sg im [] (digits n) [] s₂)
  rw [List.append_nil] at h₃
  have hp : bitsVal ((digits n).map Prod.fst) ≠ 0 := by
    rw [(bitsVal_digits n).1]
    exact (sqrtTwoPair_pos n).1.ne'
  have hq : bitsVal ((digits n).map Prod.snd) ≠ 0 := by
    rw [(bitsVal_digits n).2]
    exact (sqrtTwoPair_pos n).2.ne'
  have hb : 4 * n ^ 2 + 33 * n + 24 ≤ (2 * n + 9) ^ 2 := by nlinarith
  cases im with
  | none =>
    obtain ⟨t₄, ht₄, h₄⟩ := stepsTo_real sg none (tailWord none) (digits n)
      (none, (false, false, false), none) hp hq
    rw [(bitsVal_digits n).1, (bitsVal_digits n).2] at h₄
    refine ⟨1 + t₂ + 1 + t₄, ?_, ((h₁.trans h₂).trans h₃).trans h₄⟩
    rw [length_digits] at ht₄
    nlinarith
  | some t =>
    obtain ⟨s₄, t₄, ht₄, h₄⟩ := stepsTo_imag sg (tailWord (some t)) (digits n)
      (none, (false, false, false), none) t hp hq
    obtain ⟨t₅, ht₅, h₅⟩ := stepsTo_real sg (some t)
      (Γ'.comma :: (Γ'.bit t :: numeral (bitsVal ((digits n).map Prod.snd)) ++
        (Γ'.comma :: (Γ'.bit false :: numeral (bitsVal ((digits n).map Prod.fst)) ++
          tailWord (some t))))) (digits n) s₄ hp hq
    rw [(bitsVal_digits n).1, (bitsVal_digits n).2] at h₄ h₅
    refine ⟨1 + t₂ + 1 + t₄ + t₅, ?_, (((h₁.trans h₂).trans h₃).trans h₄).trans h₅⟩
    rw [length_digits] at ht₄ ht₅
    nlinarith

end SqrtTwo

/-- The machine with its alphabets: letters `true` in, Mathlib's alphabet `Computability.Γ'`
out. -/
def sqrtTwoAux (sg : Bool) (im : Option Bool) : TM2ComputableAux Bool Γ' where
  tm := sqrtTwoComputer sg im
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Γ'

/-- In terms of the alphabets: on `n` letters `true` the machine `sqrtTwoAux sg im` outputs the
word of the `n`-th pair within `(2 * n + 9) ^ 2` steps. -/
theorem sqrtTwoAux_outputsInTime (sg : Bool) (im : Option Bool) (n : ℕ) :
    Nonempty (TM2OutputsInTime (sqrtTwoAux sg im).tm
      ((List.replicate n true).map (sqrtTwoAux sg im).inputAlphabet.invFun)
      (some ((SqrtTwo.word sg im (sqrtTwoPair n).1 (sqrtTwoPair n).2).map
        (sqrtTwoAux sg im).outputAlphabet.invFun))
      ((2 * n + 9) ^ 2)) := by
  have e₁ : (List.replicate n true).map (sqrtTwoAux sg im).inputAlphabet.invFun =
      List.replicate n true := List.map_id _
  have e₂ : (SqrtTwo.word sg im (sqrtTwoPair n).1 (sqrtTwoPair n).2).map
      (sqrtTwoAux sg im).outputAlphabet.invFun =
      SqrtTwo.word sg im (sqrtTwoPair n).1 (sqrtTwoPair n).2 := List.map_id _
  rw [e₁, e₂]
  obtain ⟨t, ht, h⟩ := SqrtTwo.exists_stepsTo sg im n
  exact nonempty_outputsInTime_iff.2 ⟨t, ht, h⟩

end Turing.FinTM2

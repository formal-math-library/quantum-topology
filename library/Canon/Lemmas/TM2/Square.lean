import Canon.Lemmas.TM2.Run

/-!
# A stack machine that squares the length of a word

`Complexity.TM2.sqMachine a₀` takes a word `u` over an alphabet `A` and outputs the word made of
`(u.length + 2) ^ 2` copies of the letter `a₀`, after `(u.length + 2) * (u.length + 6) + 2`
steps.  Such machines, run one after the other, count to any polynomial in the length of a word.

The machine has five stacks over `A`: the input `0`, the output `1`, a counter `2` and two
stacks `3`, `4` between which a block of `u.length + 2` letters is moved back and forth, once
for each letter of the counter, a letter being written on the output for each letter moved.
-/

namespace Complexity.TM2

open Turing StateTransition

section Square

variable {A : Type}

/-- The five stacks of the squaring machine, as a record: input, output, counter, and the two
stacks between which a block is moved. -/
def sqStk (i o r p q : List A) : Fin 5 → List A
  | 0 => i
  | 1 => o
  | 2 => r
  | 3 => p
  | 4 => q

section Stacks

variable (i o r p q l : List A)

/-- The stack `0` of `sqStk i o r p q` is `i`. -/
@[simp] theorem sqStk_zero : sqStk i o r p q 0 = i := rfl

/-- The stack `1` of `sqStk i o r p q` is `o`. -/
@[simp] theorem sqStk_one : sqStk i o r p q 1 = o := rfl

/-- The stack `2` of `sqStk i o r p q` is `r`. -/
@[simp] theorem sqStk_two : sqStk i o r p q 2 = r := rfl

/-- The stack `3` of `sqStk i o r p q` is `p`. -/
@[simp] theorem sqStk_three : sqStk i o r p q 3 = p := rfl

/-- The stack `4` of `sqStk i o r p q` is `q`. -/
@[simp] theorem sqStk_four : sqStk i o r p q 4 = q := rfl

/-- Replacing the stack `0` of `sqStk i o r p q` by `l` gives `sqStk l o r p q`. -/
@[simp] theorem update_sqStk_zero :
    Function.update (sqStk i o r p q) 0 l = sqStk l o r p q := by
  funext k; fin_cases k <;> rfl

/-- Replacing the stack `1` of `sqStk i o r p q` by `l` gives `sqStk i l r p q`. -/
@[simp] theorem update_sqStk_one :
    Function.update (sqStk i o r p q) 1 l = sqStk i l r p q := by
  funext k; fin_cases k <;> rfl

/-- Replacing the stack `2` of `sqStk i o r p q` by `l` gives `sqStk i o l p q`. -/
@[simp] theorem update_sqStk_two :
    Function.update (sqStk i o r p q) 2 l = sqStk i o l p q := by
  funext k; fin_cases k <;> rfl

/-- Replacing the stack `3` of `sqStk i o r p q` by `l` gives `sqStk i o r l q`. -/
@[simp] theorem update_sqStk_three :
    Function.update (sqStk i o r p q) 3 l = sqStk i o r l q := by
  funext k; fin_cases k <;> rfl

/-- Replacing the stack `4` of `sqStk i o r p q` by `l` gives `sqStk i o r p l`. -/
@[simp] theorem update_sqStk_four :
    Function.update (sqStk i o r p q) 4 l = sqStk i o r p l := by
  funext k; fin_cases k <;> rfl

end Stacks

variable (a₀ : A)

/-- The program of the squaring machine.  The state is a pair of bits: the direction in which
the block is moved next, and whether the last pop found a letter.

* `0`: for each letter of the input, and twice more at its end, put a letter on the counter and
  a letter on the block.
* `1`: take a letter off the counter and move the block once; when the counter is empty, go on
  to `3`.
* `2`: move the block, from the stack `3` to the stack `4` or back, writing a letter on the
  output for each letter moved; then change the direction and return to `1`.
* `3`, `4`: empty the stacks `3` and `4`, restore the state and halt. -/
def sqProg : Fin 5 → TM2.Stmt (fun _ : Fin 5 => A) (Fin 5) (Bool × Bool)
  | 0 =>
    .pop 0 (fun s o => (s.1, o.isSome))
      (.push 2 (fun _ => a₀) (.push 3 (fun _ => a₀)
        (.branch (fun s => s.2) (.goto fun _ => 0)
          (.push 2 (fun _ => a₀) (.push 3 (fun _ => a₀) (.goto fun _ => 1))))))
  | 1 =>
    .pop 2 (fun s o => (s.1, o.isSome))
      (.branch (fun s => s.2) (.goto fun _ => 2) (.goto fun _ => 3))
  | 2 =>
    .branch (fun s => s.1)
      (.pop 4 (fun s o => (s.1, o.isSome))
        (.branch (fun s => s.2)
          (.push 3 (fun _ => a₀) (.push 1 (fun _ => a₀) (.goto fun _ => 2)))
          (.load (fun s => (false, s.2)) (.goto fun _ => 1))))
      (.pop 3 (fun s o => (s.1, o.isSome))
        (.branch (fun s => s.2)
          (.push 4 (fun _ => a₀) (.push 1 (fun _ => a₀) (.goto fun _ => 2)))
          (.load (fun s => (true, s.2)) (.goto fun _ => 1))))
  | 3 =>
    .pop 3 (fun s o => (s.1, o.isSome))
      (.branch (fun s => s.2) (.goto fun _ => 3) (.goto fun _ => 4))
  | 4 =>
    .pop 4 (fun s o => (s.1, o.isSome))
      (.branch (fun s => s.2) (.goto fun _ => 4) (.load (fun _ => (false, false)) .halt))

section Steps

variable (d f : Bool) (i o r p q : List A)

/-- The first phase reads a letter of the input. -/
theorem sqProg_split_cons (a : A) :
    TM2.step (sqProg a₀) ⟨some 0, (d, f), sqStk (a :: i) o r p q⟩ =
      some ⟨some 0, (d, true), sqStk i o (a₀ :: r) (a₀ :: p) q⟩ := by
  simp [TM2.step, TM2.stepAux, sqProg]

/-- The first phase ends when the input is exhausted. -/
theorem sqProg_split_nil :
    TM2.step (sqProg a₀) ⟨some 0, (d, f), sqStk [] o r p q⟩ =
      some ⟨some 1, (d, false), sqStk [] o (a₀ :: a₀ :: r) (a₀ :: a₀ :: p) q⟩ := by
  simp [TM2.step, TM2.stepAux, sqProg]

/-- A letter of the counter starts a move of the block. -/
theorem sqProg_outer_cons (a : A) :
    TM2.step (sqProg a₀) ⟨some 1, (d, f), sqStk i o (a :: r) p q⟩ =
      some ⟨some 2, (d, true), sqStk i o r p q⟩ := by
  simp [TM2.step, TM2.stepAux, sqProg]

/-- When the counter is empty the stacks are emptied. -/
theorem sqProg_outer_nil :
    TM2.step (sqProg a₀) ⟨some 1, (d, f), sqStk i o [] p q⟩ =
      some ⟨some 3, (d, false), sqStk i o [] p q⟩ := by
  simp [TM2.step, TM2.stepAux, sqProg]

/-- Moving the block forwards: a letter passes from the stack `3` to the stack `4`. -/
theorem sqProg_fwd_cons (a : A) :
    TM2.step (sqProg a₀) ⟨some 2, (false, f), sqStk i o r (a :: p) q⟩ =
      some ⟨some 2, (false, true), sqStk i (a₀ :: o) r p (a₀ :: q)⟩ := by
  simp [TM2.step, TM2.stepAux, sqProg]

/-- Moving the block forwards ends when the stack `3` is empty. -/
theorem sqProg_fwd_nil :
    TM2.step (sqProg a₀) ⟨some 2, (false, f), sqStk i o r [] q⟩ =
      some ⟨some 1, (true, false), sqStk i o r [] q⟩ := by
  simp [TM2.step, TM2.stepAux, sqProg]

/-- Moving the block backwards: a letter passes from the stack `4` to the stack `3`. -/
theorem sqProg_bwd_cons (a : A) :
    TM2.step (sqProg a₀) ⟨some 2, (true, f), sqStk i o r p (a :: q)⟩ =
      some ⟨some 2, (true, true), sqStk i (a₀ :: o) r (a₀ :: p) q⟩ := by
  simp [TM2.step, TM2.stepAux, sqProg]

/-- Moving the block backwards ends when the stack `4` is empty. -/
theorem sqProg_bwd_nil :
    TM2.step (sqProg a₀) ⟨some 2, (true, f), sqStk i o r p []⟩ =
      some ⟨some 1, (false, false), sqStk i o r p []⟩ := by
  simp [TM2.step, TM2.stepAux, sqProg]

/-- Emptying the stack `3`. -/
theorem sqProg_drain_cons (a : A) :
    TM2.step (sqProg a₀) ⟨some 3, (d, f), sqStk i o r (a :: p) q⟩ =
      some ⟨some 3, (d, true), sqStk i o r p q⟩ := by
  simp [TM2.step, TM2.stepAux, sqProg]

/-- The stack `3` is empty: go on with the stack `4`. -/
theorem sqProg_drain_nil :
    TM2.step (sqProg a₀) ⟨some 3, (d, f), sqStk i o r [] q⟩ =
      some ⟨some 4, (d, false), sqStk i o r [] q⟩ := by
  simp [TM2.step, TM2.stepAux, sqProg]

/-- Emptying the stack `4`. -/
theorem sqProg_drain'_cons (a : A) :
    TM2.step (sqProg a₀) ⟨some 4, (d, f), sqStk i o r p (a :: q)⟩ =
      some ⟨some 4, (d, true), sqStk i o r p q⟩ := by
  simp [TM2.step, TM2.stepAux, sqProg]

/-- The stack `4` is empty: restore the state and halt. -/
theorem sqProg_drain'_nil :
    TM2.step (sqProg a₀) ⟨some 4, (d, f), sqStk i o r p []⟩ =
      some ⟨none, (false, false), sqStk i o r p []⟩ := by
  simp [TM2.step, TM2.stepAux, sqProg]

end Steps

section Loops

/-- The first phase: for each letter of the input, and twice more at its end, a letter is put on
the counter and on the block. -/
theorem sqProg_split_loop (u : List A) : ∀ (d f : Bool) (o : List A) (r p : ℕ) (q : List A),
    StepsTo (TM2.step (sqProg a₀)) (u.length + 1)
      ⟨some 0, (d, f), sqStk u o (List.replicate r a₀) (List.replicate p a₀) q⟩
      ⟨some 1, (d, false), sqStk [] o (List.replicate (r + u.length + 2) a₀)
        (List.replicate (p + u.length + 2) a₀) q⟩ := by
  induction u with
  | nil =>
    intro d f o r p q
    exact StepsTo.single (sqProg_split_nil a₀ d f o _ _ q)
  | cons a u ih =>
    intro d f o r p q
    have h := StepsTo.head (sqProg_split_cons a₀ d f u o _ _ q a) (ih d true o (r + 1) (p + 1) q)
    have e₁ : r + 1 + u.length + 2 = r + (a :: u).length + 2 := by simp; omega
    have e₂ : p + 1 + u.length + 2 = p + (a :: u).length + 2 := by simp; omega
    rw [e₁, e₂] at h
    exact h

/-- Moving the block forwards takes one step for each of its letters and one more, and writes
as many letters on the output. -/
theorem sqProg_fwd_loop (p : ℕ) : ∀ (f : Bool) (i r : List A) (o q : ℕ),
    StepsTo (TM2.step (sqProg a₀)) (p + 1)
      ⟨some 2, (false, f), sqStk i (List.replicate o a₀) r (List.replicate p a₀)
        (List.replicate q a₀)⟩
      ⟨some 1, (true, false), sqStk i (List.replicate (o + p) a₀) r []
        (List.replicate (q + p) a₀)⟩ := by
  induction p with
  | zero =>
    intro f i r o q
    exact StepsTo.single (sqProg_fwd_nil a₀ f i _ r _)
  | succ p ih =>
    intro f i r o q
    have h := StepsTo.head (sqProg_fwd_cons a₀ f i (List.replicate o a₀) r
      (List.replicate p a₀) (List.replicate q a₀) a₀) (ih true i r (o + 1) (q + 1))
    have e₁ : o + 1 + p = o + (p + 1) := by omega
    have e₂ : q + 1 + p = q + (p + 1) := by omega
    rw [e₁, e₂] at h
    exact h

/-- Moving the block backwards takes one step for each of its letters and one more, and writes
as many letters on the output. -/
theorem sqProg_bwd_loop (q : ℕ) : ∀ (f : Bool) (i r : List A) (o p : ℕ),
    StepsTo (TM2.step (sqProg a₀)) (q + 1)
      ⟨some 2, (true, f), sqStk i (List.replicate o a₀) r (List.replicate p a₀)
        (List.replicate q a₀)⟩
      ⟨some 1, (false, false), sqStk i (List.replicate (o + q) a₀) r
        (List.replicate (p + q) a₀) []⟩ := by
  induction q with
  | zero =>
    intro f i r o p
    exact StepsTo.single (sqProg_bwd_nil a₀ f i _ r _)
  | succ q ih =>
    intro f i r o p
    have h := StepsTo.head (sqProg_bwd_cons a₀ f i (List.replicate o a₀) r
      (List.replicate p a₀) (List.replicate q a₀) a₀) (ih true i r (o + 1) (p + 1))
    have e₁ : o + 1 + q = o + (q + 1) := by omega
    have e₂ : p + 1 + q = p + (q + 1) := by omega
    rw [e₁, e₂] at h
    exact h

/-- The block of `m` letters, on the stack `3` when the next move is forwards. -/
def sqBlockP (d : Bool) (m : ℕ) : List A := if d then [] else List.replicate m a₀

/-- The block of `m` letters, on the stack `4` when the next move is backwards. -/
def sqBlockQ (d : Bool) (m : ℕ) : List A := if d then List.replicate m a₀ else []

/-- One move of the block of `m` letters, in either direction. -/
theorem sqProg_move (m : ℕ) (d f : Bool) (i r : List A) (o : ℕ) :
    StepsTo (TM2.step (sqProg a₀)) (m + 1)
      ⟨some 2, (d, f), sqStk i (List.replicate o a₀) r (sqBlockP a₀ d m) (sqBlockQ a₀ d m)⟩
      ⟨some 1, (!d, false), sqStk i (List.replicate (o + m) a₀) r (sqBlockP a₀ (!d) m)
        (sqBlockQ a₀ (!d) m)⟩ := by
  cases d
  · have h := sqProg_fwd_loop a₀ m f i r o 0
    simpa [sqBlockP, sqBlockQ] using h
  · have h := sqProg_bwd_loop a₀ m f i r o 0
    simpa [sqBlockP, sqBlockQ] using h

/-- The second phase: the block of `m` letters is moved once for each letter of the counter. -/
theorem sqProg_outer_loop (m r : ℕ) : ∀ (d f : Bool) (i : List A) (o : ℕ),
    ∃ d', StepsTo (TM2.step (sqProg a₀)) (r * (m + 2) + 1)
      ⟨some 1, (d, f), sqStk i (List.replicate o a₀) (List.replicate r a₀) (sqBlockP a₀ d m)
        (sqBlockQ a₀ d m)⟩
      ⟨some 3, (d', false), sqStk i (List.replicate (o + r * m) a₀) [] (sqBlockP a₀ d' m)
        (sqBlockQ a₀ d' m)⟩ := by
  induction r with
  | zero =>
    intro d f i o
    refine ⟨d, ?_⟩
    have h := StepsTo.single (sqProg_outer_nil a₀ d f i (List.replicate o a₀)
      (sqBlockP a₀ d m) (sqBlockQ a₀ d m))
    simpa using h
  | succ r ih =>
    intro d f i o
    obtain ⟨d', h'⟩ := ih (!d) false i (o + m)
    refine ⟨d', ?_⟩
    have h₁ := StepsTo.single (sqProg_outer_cons a₀ d f i (List.replicate o a₀)
      (List.replicate r a₀) (sqBlockP a₀ d m) (sqBlockQ a₀ d m) a₀)
    have h₂ := sqProg_move a₀ m d true i (List.replicate r a₀) o
    have h := (h₁.trans h₂).trans h'
    have e₁ : 1 + (m + 1) + (r * (m + 2) + 1) = (r + 1) * (m + 2) + 1 := by ring
    have e₂ : o + m + r * m = o + (r + 1) * m := by ring
    rw [e₁, e₂] at h
    exact h

/-- The last phase empties the stacks `3` and `4`, restores the state and halts. -/
theorem sqProg_drain_loop (p : ℕ) : ∀ (d f : Bool) (i o r q : List A),
    StepsTo (TM2.step (sqProg a₀)) (p + 1)
      ⟨some 3, (d, f), sqStk i o r (List.replicate p a₀) q⟩
      ⟨some 4, (d, false), sqStk i o r [] q⟩ := by
  induction p with
  | zero =>
    intro d f i o r q
    exact StepsTo.single (sqProg_drain_nil a₀ d f i o r q)
  | succ p ih =>
    intro d f i o r q
    exact StepsTo.head (sqProg_drain_cons a₀ d f i o r (List.replicate p a₀) q a₀)
      (ih d true i o r q)

/-- The last phase empties the stack `4`, restores the state and halts. -/
theorem sqProg_drain'_loop (q : ℕ) : ∀ (d f : Bool) (i o r p : List A),
    StepsTo (TM2.step (sqProg a₀)) (q + 1)
      ⟨some 4, (d, f), sqStk i o r p (List.replicate q a₀)⟩
      ⟨none, (false, false), sqStk i o r p []⟩ := by
  induction q with
  | zero =>
    intro d f i o r p
    exact StepsTo.single (sqProg_drain'_nil a₀ d f i o r p)
  | succ q ih =>
    intro d f i o r p
    exact StepsTo.head (sqProg_drain'_cons a₀ d f i o r p (List.replicate q a₀) a₀)
      (ih d true i o r p)

/-- The whole run of the program on a word `u`: after `(u.length + 2) * (u.length + 6) + 2`
steps it halts with `(u.length + 2) ^ 2` letters on the output and nothing else. -/
theorem sqProg_stepsTo (u : List A) :
    StepsTo (TM2.step (sqProg a₀)) ((u.length + 2) * (u.length + 6) + 2)
      ⟨some 0, (false, false), sqStk u [] [] [] []⟩
      ⟨none, (false, false), sqStk [] (List.replicate ((u.length + 2) ^ 2) a₀) [] [] []⟩ := by
  have h₁ := sqProg_split_loop a₀ u false false [] 0 0 []
  simp only [List.replicate_zero, Nat.zero_add] at h₁
  obtain ⟨d', h₂⟩ := sqProg_outer_loop a₀ (u.length + 2) (u.length + 2) false false [] 0
  simp only [List.replicate_zero, Nat.zero_add] at h₂
  have h₁' : StepsTo (TM2.step (sqProg a₀)) (u.length + 1)
      ⟨some 0, (false, false), sqStk u [] [] [] []⟩
      ⟨some 1, (false, false), sqStk [] [] (List.replicate (u.length + 2) a₀)
        (sqBlockP a₀ false (u.length + 2)) (sqBlockQ a₀ false (u.length + 2))⟩ := by
    simpa [sqBlockP, sqBlockQ] using h₁
  have h₃ : StepsTo (TM2.step (sqProg a₀)) (u.length + 2 + 2)
      ⟨some 3, (d', false), sqStk [] (List.replicate ((u.length + 2) * (u.length + 2)) a₀) []
        (sqBlockP a₀ d' (u.length + 2)) (sqBlockQ a₀ d' (u.length + 2))⟩
      ⟨none, (false, false),
        sqStk [] (List.replicate ((u.length + 2) * (u.length + 2)) a₀) [] [] []⟩ := by
    cases d'
    · have a := sqProg_drain_loop a₀ (u.length + 2) false false []
        (List.replicate ((u.length + 2) * (u.length + 2)) a₀) [] []
      have b := sqProg_drain'_loop a₀ 0 false false []
        (List.replicate ((u.length + 2) * (u.length + 2)) a₀) [] []
      simpa [sqBlockP, sqBlockQ] using a.trans b
    · have a := sqProg_drain_loop a₀ 0 true false []
        (List.replicate ((u.length + 2) * (u.length + 2)) a₀) []
        (List.replicate (u.length + 2) a₀)
      have b := sqProg_drain'_loop a₀ (u.length + 2) true false []
        (List.replicate ((u.length + 2) * (u.length + 2)) a₀) [] []
      have c := a.trans b
      have e : 0 + 1 + (u.length + 2 + 1) = u.length + 2 + 2 := by omega
      rw [e] at c
      simpa [sqBlockP, sqBlockQ] using c
  have h := (h₁'.trans h₂).trans h₃
  have e₁ : u.length + 1 + ((u.length + 2) * (u.length + 2 + 2) + 1) + (u.length + 2 + 2) =
      (u.length + 2) * (u.length + 6) + 2 := by ring
  have e₂ : (u.length + 2) * (u.length + 2) = (u.length + 2) ^ 2 := by ring
  rw [e₁, e₂] at h
  exact h

end Loops

variable [Fintype A]

/-- The squaring machine: on a word `u` it outputs `(u.length + 2) ^ 2` copies of the letter
`a₀`.  Its program is `sqProg a₀`. -/
abbrev sqMachine : FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 1
  Γ := fun _ => A
  Λ := Fin 5
  main := 0
  σ := Bool × Bool
  initialState := (false, false)
  Γk₀Fin := ‹Fintype A›
  m := sqProg a₀

/-- The initial configuration of the squaring machine. -/
theorem sqMachine_initList (u : List A) :
    initList (sqMachine a₀) u = ⟨some 0, (false, false), sqStk u [] [] [] []⟩ := by
  unfold initList
  congr 1
  funext k
  fin_cases k
  · exact FinTM2.initList_stk_k₀ (sqMachine a₀) u
  · exact FinTM2.initList_stk_of_ne (sqMachine a₀) u (k := 1) (show (1 : Fin 5) ≠ 0 by decide)
  · exact FinTM2.initList_stk_of_ne (sqMachine a₀) u (k := 2) (show (2 : Fin 5) ≠ 0 by decide)
  · exact FinTM2.initList_stk_of_ne (sqMachine a₀) u (k := 3) (show (3 : Fin 5) ≠ 0 by decide)
  · exact FinTM2.initList_stk_of_ne (sqMachine a₀) u (k := 4) (show (4 : Fin 5) ≠ 0 by decide)

/-- The halting configurations of the squaring machine. -/
theorem sqMachine_haltList (v : List A) :
    haltList (sqMachine a₀) v = ⟨none, (false, false), sqStk [] v [] [] []⟩ := by
  unfold haltList
  congr 1
  funext k
  fin_cases k
  · exact FinTM2.haltList_stk_of_ne (sqMachine a₀) v (k := 0) (show (0 : Fin 5) ≠ 1 by decide)
  · exact FinTM2.haltList_stk_k₁ (sqMachine a₀) v
  · exact FinTM2.haltList_stk_of_ne (sqMachine a₀) v (k := 2) (show (2 : Fin 5) ≠ 1 by decide)
  · exact FinTM2.haltList_stk_of_ne (sqMachine a₀) v (k := 3) (show (3 : Fin 5) ≠ 1 by decide)
  · exact FinTM2.haltList_stk_of_ne (sqMachine a₀) v (k := 4) (show (4 : Fin 5) ≠ 1 by decide)

/-- On a word `u` the squaring machine outputs `(u.length + 2) ^ 2` copies of `a₀`, after
`(u.length + 2) * (u.length + 6) + 2` steps. -/
theorem sqMachine_stepsTo (u : List A) :
    StepsTo (sqMachine a₀).step ((u.length + 2) * (u.length + 6) + 2) (initList (sqMachine a₀) u)
      (haltList (sqMachine a₀) (List.replicate ((u.length + 2) ^ 2) a₀)) := by
  rw [sqMachine_initList, sqMachine_haltList]
  exact sqProg_stepsTo a₀ u

/-- The squaring machine, bundled with its alphabets. -/
abbrev sqMachineAux : TM2ComputableAux A A :=
  ⟨sqMachine a₀, Equiv.refl A, Equiv.refl A⟩

/-- The run of the squaring machine, in the terms of Mathlib: on a word `u` it outputs
`(u.length + 2) ^ 2` copies of `a₀` within `(u.length + 2) * (u.length + 6) + 2` steps. -/
theorem sqMachineAux_outputsInTime (u : List A) :
    Nonempty (TM2OutputsInTime (sqMachineAux a₀).tm (u.map (sqMachineAux a₀).inputAlphabet.invFun)
      (some ((List.replicate ((u.length + 2) ^ 2) a₀).map (sqMachineAux a₀).outputAlphabet.invFun))
      ((u.length + 2) * (u.length + 6) + 2)) := by
  refine FinTM2.nonempty_outputsInTime_iff.2 ⟨_, le_rfl, ?_⟩
  have e₁ : u.map (sqMachineAux a₀).inputAlphabet.invFun = u := List.map_id u
  have e₂ : (List.replicate ((u.length + 2) ^ 2) a₀).map (sqMachineAux a₀).outputAlphabet.invFun =
      List.replicate ((u.length + 2) ^ 2) a₀ := List.map_id _
  rw [e₁, e₂]
  exact sqMachine_stepsTo a₀ u

end Square

end Complexity.TM2

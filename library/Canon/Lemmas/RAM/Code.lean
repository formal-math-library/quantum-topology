import Canon.Computability.RAM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD

/-!
# Programming random access machines

A toolkit for writing programs for the machine of `Canon.Computability.RAM` and for proving that
they halt with the intended answer within a given number of instructions.  It has four parts:

* structured code (`RAM.Code`) with its translation to lists of instructions;
* a language with variables and arrays (`RAM.Stmt`) with its translation to structured code;
* verification rules for that language;
* the prologue that turns a statement of the language into a complete halting program
  (`RAM.program`, `RAM.haltsIn_program`).
-/

section

/-!
## Structured code for random access machines

Programs for the machine of `Canon.Computability.RAM` are lists of instructions with absolute
jump targets.  This part provides a small structured language (`RAM.Code`: arithmetic
instructions, sequences, conditionals and loops), its translation `RAM.Code.compile` to lists
of instructions, a big-step semantics `RAM.Exec` that records the exact number of executed
instructions and a bound on the numbers stored, and the proof that the translation is
faithful:

* `RAM.Steps P B s t s'`: the program `P` goes from the state `s` to the state `s'` in
  exactly `t` instructions, through memories whose cells are at most `B` in absolute value;
* `RAM.Exec.steps`: an execution of a piece of code is a run of every program that contains
  its translation;
* `RAM.HaltsWithin P B m t m'`: the program `P` halts on `m` after `t` instructions with the
  memory `m'` (`RAM.HaltsIn`), and no cell ever holds a number larger than `B`;
* `RAM.Exec.haltsIn`: an execution of `c` makes the program `c.compile 0 ++ [halt]` halt.
-/

namespace RAM

/-- Every cell of the memory `m` is at most `B` in absolute value. -/
def Bounded (B : ℕ) (m : ℕ → ℤ) : Prop :=
  ∀ a, (m a).natAbs ≤ B

/-- Writing a number of absolute value at most `B` keeps a memory bounded by `B`. -/
theorem Bounded.write {B : ℕ} {m : ℕ → ℤ} (h : Bounded B m) (a : ℕ) {v : ℤ}
    (hv : v.natAbs ≤ B) : Bounded B (write m a v) := by
  intro b
  unfold RAM.write
  split
  · exact hv
  · exact h b

/-! ### Runs of a program -/

/-- The program `P` goes from the state `s` to the state `s'` by executing exactly `t`
instructions, and every memory on the way, the first and the last included, is bounded by
`B`. -/
inductive Steps (P : List (Σ f, Instruction f)) (B : ℕ) :
    ℕ × (ℕ → ℤ) → ℕ → ℕ × (ℕ → ℤ) → Prop
  | refl (s : ℕ × (ℕ → ℤ)) (hs : Bounded B s.2) : Steps P B s 0 s
  | snoc {s s' s'' : ℕ × (ℕ → ℤ)} {t : ℕ} (h : Steps P B s t s') (hstep : step P s' = some s'')
      (hs : Bounded B s''.2) : Steps P B s (t + 1) s''

namespace Steps

variable {P : List (Σ f, Instruction f)} {B : ℕ}

/-- The last memory of a run is bounded. -/
theorem bounded_right {s s' : ℕ × (ℕ → ℤ)} {t : ℕ} (h : Steps P B s t s') :
    Bounded B s'.2 := by
  cases h with
  | refl hs => exact hs
  | snoc _ _ hs => exact hs

/-- Runs compose, and their lengths add. -/
theorem trans {s s' s'' : ℕ × (ℕ → ℤ)} {t₁ t₂ : ℕ} (h₁ : Steps P B s t₁ s')
    (h₂ : Steps P B s' t₂ s'') : Steps P B s (t₁ + t₂) s'' := by
  induction h₂ with
  | refl hs => exact h₁
  | snoc _ hstep hs ih => exact Steps.snoc ih hstep hs

/-- A single instruction is a run of length one. -/
theorem single {s s' : ℕ × (ℕ → ℤ)} (hs : Bounded B s.2) (hstep : step P s = some s')
    (hs' : Bounded B s'.2) : Steps P B s 1 s' :=
  Steps.snoc (Steps.refl s hs) hstep hs'

/-- A run from the first instruction is what `exec` computes. -/
theorem exec_eq {m : ℕ → ℤ} {s' : ℕ × (ℕ → ℤ)} {t : ℕ} (h : Steps P B (0, m) t s') :
    exec P m t = some s' := by
  induction h with
  | refl _ => rfl
  | snoc _ hstep _ ih =>
    change (exec P m _).bind (step P) = _
    rw [ih]
    exact hstep

/-- Every memory that `exec` reaches during a run is bounded. -/
theorem exec_bounded {m : ℕ → ℤ} {s' : ℕ × (ℕ → ℤ)} {t : ℕ} (h : Steps P B (0, m) t s') :
    ∀ j : ℕ, j ≤ t → ∀ s : ℕ × (ℕ → ℤ), exec P m j = some s → Bounded B s.2 := by
  induction h with
  | refl hs₁ =>
    intro j hj s hjs
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0
    have : s = (0, m) := (Option.some.inj hjs).symm
    rw [this]
    exact hs₁
  | @snoc s₂ s₃ t h₁ hstep hs₃ ih =>
    intro j hj s hjs
    rcases Nat.lt_or_eq_of_le hj with hlt | heq
    · exact ih j (Nat.lt_succ_iff.mp hlt) s hjs
    · subst heq
      have h₂ : exec P m (t + 1) = some s₃ := exec_eq (Steps.snoc h₁ hstep hs₃)
      rw [h₂] at hjs
      rw [← Option.some.inj hjs]
      exact hs₃

end Steps

/-- Once the machine stands at a halt instruction, there is no later state. -/
theorem exec_eq_none_of_halt {P : List (Σ f, Instruction f)} {m m' : ℕ → ℤ} {k pc : ℕ}
    (hk : exec P m k = some (pc, m')) (hpc : P[pc]? = some ⟨_, Instruction.halt⟩) (j : ℕ)
    (hj : k < j) : exec P m j = none := by
  induction j with
  | zero => exact absurd hj (Nat.not_lt_zero k)
  | succ j ih =>
    change (exec P m j).bind (step P) = none
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
    · rw [ih hlt]
      rfl
    · rw [hk]
      change (P[pc]?.bind fun I => I.1 (pc, m')) = none
      rw [hpc]
      rfl

/-- The program `P`, started on the memory `m`, halts after exactly `t` instructions with the
memory `m'`, and at no moment of the run does a cell hold a number larger than `B` in absolute
value. -/
def HaltsWithin (P : List (Σ f, Instruction f)) (B : ℕ) (m : ℕ → ℤ) (t : ℕ) (m' : ℕ → ℤ) :
    Prop :=
  HaltsIn P m t m' ∧ ∀ (k : ℕ) (s : ℕ × (ℕ → ℤ)), exec P m k = some s → Bounded B s.2

/-- A run from the first instruction that ends at a halt instruction makes the program
halt. -/
theorem Steps.haltsIn {P : List (Σ f, Instruction f)} {B : ℕ} {m m' : ℕ → ℤ} {k pc : ℕ}
    (h : Steps P B (0, m) k (pc, m')) (hpc : P[pc]? = some ⟨_, Instruction.halt⟩) :
    HaltsWithin P B m (k + 1) m' := by
  refine ⟨⟨k, pc, rfl, h.exec_eq, hpc⟩, fun j s hs => ?_⟩
  rcases Nat.lt_or_ge k j with hlt | hle
  · rw [exec_eq_none_of_halt h.exec_eq hpc j hlt] at hs
    exact absurd hs (Option.some_ne_none s).symm
  · exact h.exec_bounded j hle s hs

/-! ### Arithmetic operations and comparisons -/

/-- The four arithmetic operations of the machine. -/
inductive Op
  | add
  | sub
  | mul
  | div

/-- The result of an arithmetic operation. -/
def Op.eval : Op → ℤ → ℤ → ℤ
  | Op.add => fun x y => x + y
  | Op.sub => fun x y => x - y
  | Op.mul => fun x y => x * y
  | Op.div => fun x y => Int.fdiv x y

/-- Whether an arithmetic operation is defined: a division needs a divisor other than zero. -/
def Op.defined : Op → ℤ → ℤ → Bool
  | Op.add => fun _ _ => true
  | Op.sub => fun _ _ => true
  | Op.mul => fun _ _ => true
  | Op.div => fun _ y => decide (y ≠ 0)

/-- The instruction of an arithmetic operation. -/
def Op.instr (o : Op) (γ : ℕ × Bool) (α β : ℤ ⊕ ℕ × Bool) : Σ f, Instruction f :=
  match o with
  | Op.add => ⟨_, Instruction.add γ α β⟩
  | Op.sub => ⟨_, Instruction.sub γ α β⟩
  | Op.mul => ⟨_, Instruction.mul γ α β⟩
  | Op.div => ⟨_, Instruction.div γ α β⟩

/-- The effect of the instruction of an arithmetic operation. -/
theorem Op.instr_fst (o : Op) (γ : ℕ × Bool) (α β : ℤ ⊕ ℕ × Bool) :
    (o.instr γ α β).1 = arith o.eval o.defined γ α β := by
  cases o <;> rfl

/-- The six comparisons of the machine. -/
inductive Cmp
  | eq
  | ne
  | lt
  | gt
  | le
  | ge

/-- The truth value of a comparison. -/
def Cmp.eval : Cmp → ℤ → ℤ → Bool
  | Cmp.eq => fun x y => decide (x = y)
  | Cmp.ne => fun x y => decide (x ≠ y)
  | Cmp.lt => fun x y => decide (x < y)
  | Cmp.gt => fun x y => decide (y < x)
  | Cmp.le => fun x y => decide (x ≤ y)
  | Cmp.ge => fun x y => decide (y ≤ x)

/-- The branching instruction of a comparison. -/
def Cmp.instr (c : Cmp) (α β : ℤ ⊕ ℕ × Bool) (i : ℕ) : Σ f, Instruction f :=
  match c with
  | Cmp.eq => ⟨_, Instruction.ifEq α β i⟩
  | Cmp.ne => ⟨_, Instruction.ifNe α β i⟩
  | Cmp.lt => ⟨_, Instruction.ifLt α β i⟩
  | Cmp.gt => ⟨_, Instruction.ifGt α β i⟩
  | Cmp.le => ⟨_, Instruction.ifLe α β i⟩
  | Cmp.ge => ⟨_, Instruction.ifGe α β i⟩

/-- The effect of the branching instruction of a comparison. -/
theorem Cmp.instr_fst (c : Cmp) (α β : ℤ ⊕ ℕ × Bool) (i : ℕ) :
    (c.instr α β i).1 = branch c.eval α β i := by
  cases c <;> rfl

/-- The opposite comparison. -/
def Cmp.neg : Cmp → Cmp
  | Cmp.eq => Cmp.ne
  | Cmp.ne => Cmp.eq
  | Cmp.lt => Cmp.ge
  | Cmp.gt => Cmp.le
  | Cmp.le => Cmp.gt
  | Cmp.ge => Cmp.lt

/-- The opposite comparison has the opposite truth value. -/
theorem Cmp.neg_eval (c : Cmp) (x y : ℤ) : c.neg.eval x y = !c.eval x y := by
  cases c
  · simp [Cmp.neg, Cmp.eval]
  · simp [Cmp.neg, Cmp.eval]
  · change decide (y ≤ x) = !decide (x < y)
    rw [← decide_not]
    exact decide_eq_decide.mpr not_lt.symm
  · change decide (x ≤ y) = !decide (y < x)
    rw [← decide_not]
    exact decide_eq_decide.mpr not_lt.symm
  · change decide (y < x) = !decide (x ≤ y)
    rw [← decide_not]
    exact decide_eq_decide.mpr not_le.symm
  · change decide (x < y) = !decide (y ≤ x)
    rw [← decide_not]
    exact decide_eq_decide.mpr not_le.symm

/-- The unconditional jump to the instruction `i`. -/
def goto (i : ℕ) : Σ f, Instruction f :=
  ⟨_, Instruction.ifEq (Sum.inl 0) (Sum.inl 0) i⟩

/-! ### Structured code -/

/-- Structured code: an arithmetic instruction, a sequence, a conditional, a loop that runs
while a comparison holds, or nothing. -/
inductive Code
  | op (o : Op) (γ : ℕ × Bool) (α β : ℤ ⊕ ℕ × Bool)
  | seq (c₁ c₂ : Code)
  | ite (c : Cmp) (α β : ℤ ⊕ ℕ × Bool) (c₁ c₂ : Code)
  | loop (c : Cmp) (α β : ℤ ⊕ ℕ × Bool) (body : Code)
  | skip

namespace Code

/-- The number of instructions of the translation of a piece of code. -/
def size : Code → ℕ
  | op _ _ _ _ => 1
  | seq c₁ c₂ => c₁.size + c₂.size
  | ite _ _ _ c₁ c₂ => c₁.size + c₂.size + 2
  | loop _ _ _ b => b.size + 2
  | skip => 0

/-- The translation of a piece of code into instructions, when its first instruction has the
number `base`.  A conditional tests the opposite comparison and jumps to the second branch;
the first branch ends with a jump behind the second.  A loop tests the opposite comparison
and jumps behind the loop; the body ends with a jump back to the test. -/
def compile : Code → ℕ → List (Σ f, Instruction f)
  | op o γ α β, _ => [o.instr γ α β]
  | seq c₁ c₂, base => c₁.compile base ++ c₂.compile (base + c₁.size)
  | ite c α β c₁ c₂, base =>
    c.neg.instr α β (base + c₁.size + 2) :: (c₁.compile (base + 1) ++
      goto (base + c₁.size + c₂.size + 2) :: c₂.compile (base + c₁.size + 2))
  | loop c α β b, base =>
    c.neg.instr α β (base + b.size + 2) :: (b.compile (base + 1) ++ [goto base])
  | skip, _ => []

/-- The translation has `size` instructions. -/
theorem length_compile (c : Code) (base : ℕ) : (c.compile base).length = c.size := by
  induction c generalizing base with
  | op o γ α β => rfl
  | seq c₁ c₂ ih₁ ih₂ => simp [compile, size, ih₁, ih₂]
  | ite c α β c₁ c₂ ih₁ ih₂ => simp [compile, size, ih₁, ih₂]; ring
  | loop c α β b ih => simp [compile, size, ih]
  | skip => rfl

end Code

/-- The big-step semantics of structured code: `Exec B c m t m'` says that the code `c`,
started on the memory `m`, runs to its end in exactly `t` instructions of its translation and
leaves the memory `m'`, and that every number it stores is at most `B` in absolute value. -/
inductive Exec (B : ℕ) : Code → (ℕ → ℤ) → ℕ → (ℕ → ℤ) → Prop
  | op {o : Op} {γ : ℕ × Bool} {α β : ℤ ⊕ ℕ × Bool} {m : ℕ → ℤ} {x y : ℤ} {a : ℕ}
      (hx : value m α = some x) (hy : value m β = some y) (ha : address m γ = some a)
      (hdef : o.defined x y = true) (hB : (o.eval x y).natAbs ≤ B) :
      Exec B (Code.op o γ α β) m 1 (write m a (o.eval x y))
  | seq {c₁ c₂ : Code} {m m₁ m₂ : ℕ → ℤ} {t₁ t₂ : ℕ} (h₁ : Exec B c₁ m t₁ m₁)
      (h₂ : Exec B c₂ m₁ t₂ m₂) : Exec B (Code.seq c₁ c₂) m (t₁ + t₂) m₂
  | ite_true {c : Cmp} {α β : ℤ ⊕ ℕ × Bool} {c₁ c₂ : Code} {m m' : ℕ → ℤ} {x y : ℤ} {t : ℕ}
      (hx : value m α = some x) (hy : value m β = some y) (hc : c.eval x y = true)
      (h : Exec B c₁ m t m') : Exec B (Code.ite c α β c₁ c₂) m (t + 2) m'
  | ite_false {c : Cmp} {α β : ℤ ⊕ ℕ × Bool} {c₁ c₂ : Code} {m m' : ℕ → ℤ} {x y : ℤ} {t : ℕ}
      (hx : value m α = some x) (hy : value m β = some y) (hc : c.eval x y = false)
      (h : Exec B c₂ m t m') : Exec B (Code.ite c α β c₁ c₂) m (t + 1) m'
  | loop_false {c : Cmp} {α β : ℤ ⊕ ℕ × Bool} {b : Code} {m : ℕ → ℤ} {x y : ℤ}
      (hx : value m α = some x) (hy : value m β = some y) (hc : c.eval x y = false) :
      Exec B (Code.loop c α β b) m 1 m
  | loop_true {c : Cmp} {α β : ℤ ⊕ ℕ × Bool} {b : Code} {m m₁ m₂ : ℕ → ℤ} {x y : ℤ}
      {t₁ t₂ : ℕ} (hx : value m α = some x) (hy : value m β = some y)
      (hc : c.eval x y = true) (h₁ : Exec B b m t₁ m₁)
      (h₂ : Exec B (Code.loop c α β b) m₁ t₂ m₂) :
      Exec B (Code.loop c α β b) m (t₁ + t₂ + 2) m₂
  | skip {m : ℕ → ℤ} : Exec B Code.skip m 0 m

/-- The program `P` contains the list `l` of instructions from the position `base` on. -/
def Holds (P : List (Σ f, Instruction f)) (base : ℕ) (l : List (Σ f, Instruction f)) : Prop :=
  ∀ i : ℕ, i < l.length → P[base + i]? = l[i]?

namespace Holds

variable {P : List (Σ f, Instruction f)} {base : ℕ}

/-- The first part of a contained list is contained. -/
theorem left {l₁ l₂ : List (Σ f, Instruction f)} (h : Holds P base (l₁ ++ l₂)) :
    Holds P base l₁ := by
  intro i hi
  rw [h i (by rw [List.length_append]; omega), List.getElem?_append_left hi]

/-- The second part of a contained list is contained, further on. -/
theorem right {l₁ l₂ : List (Σ f, Instruction f)} (h : Holds P base (l₁ ++ l₂)) :
    Holds P (base + l₁.length) l₂ := by
  intro i hi
  have := h (l₁.length + i) (by rw [List.length_append]; omega)
  rw [List.getElem?_append_right (by omega)] at this
  rw [add_assoc, this]
  congr 1
  omega

/-- The first instruction of a contained list. -/
theorem head {I : Σ f, Instruction f} {l : List (Σ f, Instruction f)}
    (h : Holds P base (I :: l)) : P[base]? = some I := by
  have := h 0 (by simp)
  simpa using this

/-- The tail of a contained list is contained, one position further. -/
theorem tail {I : Σ f, Instruction f} {l : List (Σ f, Instruction f)}
    (h : Holds P base (I :: l)) : Holds P (base + 1) l := by
  have := Holds.right (l₁ := [I]) (l₂ := l) (by simpa using h)
  simpa using this

/-- A program contains itself from the position `0` on. -/
theorem self (P : List (Σ f, Instruction f)) : Holds P 0 P := by
  intro i _
  rw [zero_add]

end Holds

/-- The step of an arithmetic instruction. -/
theorem step_op {P : List (Σ f, Instruction f)} {pc : ℕ} {o : Op} {γ : ℕ × Bool}
    {α β : ℤ ⊕ ℕ × Bool} {m : ℕ → ℤ} {x y : ℤ} {a : ℕ} (hP : P[pc]? = some (o.instr γ α β))
    (hx : value m α = some x) (hy : value m β = some y) (ha : address m γ = some a)
    (hdef : o.defined x y = true) :
    step P (pc, m) = some (pc + 1, write m a (o.eval x y)) := by
  unfold step
  simp only [hP, Option.bind_some, Op.instr_fst, arith, hx, hy, ha, hdef, if_true]

/-- The step of a branching instruction. -/
theorem step_cmp {P : List (Σ f, Instruction f)} {pc : ℕ} {c : Cmp} {α β : ℤ ⊕ ℕ × Bool}
    {i : ℕ} {m : ℕ → ℤ} {x y : ℤ} (hP : P[pc]? = some (c.instr α β i))
    (hx : value m α = some x) (hy : value m β = some y) :
    step P (pc, m) = some (if c.eval x y = true then i else pc + 1, m) := by
  unfold step
  simp only [hP, Option.bind_some, Cmp.instr_fst, branch, hx, hy]

/-- The step of an unconditional jump. -/
theorem step_goto {P : List (Σ f, Instruction f)} {pc i : ℕ} {m : ℕ → ℤ}
    (hP : P[pc]? = some (goto i)) : step P (pc, m) = some (i, m) := by
  have := step_cmp (c := Cmp.eq) (α := Sum.inl 0) (β := Sum.inl 0) (i := i) (m := m)
    (x := 0) (y := 0) hP rfl rfl
  simpa [Cmp.eval] using this

/-- An execution of a piece of code is a run of every program that contains its translation:
from the first instruction of the translation to the position just behind it. -/
theorem Exec.steps {B : ℕ} {c : Code} {m m' : ℕ → ℤ} {t : ℕ} (h : Exec B c m t m') :
    ∀ (P : List (Σ f, Instruction f)) (base : ℕ), Holds P base (c.compile base) →
      Bounded B m → Steps P B (base, m) t (base + c.size, m') := by
  induction h with
  | @op o γ α β m x y a hx hy ha hdef hB =>
    intro P base hP hm
    exact Steps.single hm (step_op hP.head hx hy ha hdef) (hm.write a hB)
  | @seq c₁ c₂ m m₁ m₂ t₁ t₂ h₁ h₂ ih₁ ih₂ =>
    intro P base hP hm
    have s₁ := ih₁ P base hP.left hm
    have hP₂ : Holds P (base + c₁.size) (c₂.compile (base + c₁.size)) := by
      have := hP.right
      rwa [Code.length_compile] at this
    have s₂ := ih₂ P (base + c₁.size) hP₂ s₁.bounded_right
    have := s₁.trans s₂
    rwa [add_assoc] at this
  | @ite_true c α β c₁ c₂ m m' x y t hx hy hc h ih =>
    intro P base hP hm
    have hneg : c.neg.eval x y = false := by rw [Cmp.neg_eval, hc]; rfl
    have s₀ : Steps P B (base, m) 1 (base + 1, m) := by
      refine Steps.single hm ?_ hm
      rw [step_cmp hP.head hx hy, hneg]
      rfl
    have hP₁ := hP.tail.left
    have s₁ := ih P (base + 1) hP₁ hm
    have hP₂ := hP.tail.right
    rw [Code.length_compile] at hP₂
    have s₂ : Steps P B (base + 1 + c₁.size, m') 1 (base + c₁.size + c₂.size + 2, m') :=
      Steps.single s₁.bounded_right (step_goto hP₂.head) s₁.bounded_right
    have := (s₀.trans s₁).trans s₂
    have e₁ : 1 + t + 1 = t + 2 := by ring
    have e₂ : base + (Code.ite c α β c₁ c₂).size = base + c₁.size + c₂.size + 2 := by
      simp only [Code.size]; ring
    rw [e₁] at this
    rw [e₂]
    exact this
  | @ite_false c α β c₁ c₂ m m' x y t hx hy hc h ih =>
    intro P base hP hm
    have hneg : c.neg.eval x y = true := by rw [Cmp.neg_eval, hc]; rfl
    have s₀ : Steps P B (base, m) 1 (base + c₁.size + 2, m) := by
      refine Steps.single hm ?_ hm
      rw [step_cmp hP.head hx hy, hneg]
      rfl
    have hP₂ := hP.tail.right
    rw [Code.length_compile] at hP₂
    have hP₃ : Holds P (base + c₁.size + 2) (c₂.compile (base + c₁.size + 2)) := by
      have := hP₂.tail
      have e : base + 1 + c₁.size + 1 = base + c₁.size + 2 := by ring
      rwa [e] at this
    have s₁ := ih P (base + c₁.size + 2) hP₃ hm
    have := s₀.trans s₁
    have e₁ : 1 + t = t + 1 := by ring
    have e₂ : base + (Code.ite c α β c₁ c₂).size = base + c₁.size + 2 + c₂.size := by
      simp only [Code.size]; ring
    rw [e₁] at this
    rw [e₂]
    exact this
  | @loop_false c α β b m x y hx hy hc =>
    intro P base hP hm
    have hneg : c.neg.eval x y = true := by rw [Cmp.neg_eval, hc]; rfl
    refine Steps.single hm ?_ hm
    rw [step_cmp hP.head hx hy, hneg]
    simp only [Code.size, if_true]
    congr 1
  | @loop_true c α β b m m₁ m₂ x y t₁ t₂ hx hy hc h₁ h₂ ih₁ ih₂ =>
    intro P base hP hm
    have hneg : c.neg.eval x y = false := by rw [Cmp.neg_eval, hc]; rfl
    have s₀ : Steps P B (base, m) 1 (base + 1, m) := by
      refine Steps.single hm ?_ hm
      rw [step_cmp hP.head hx hy, hneg]
      rfl
    have s₁ := ih₁ P (base + 1) hP.tail.left hm
    have hP₂ := hP.tail.right
    rw [Code.length_compile] at hP₂
    have s₂ : Steps P B (base + 1 + b.size, m₁) 1 (base, m₁) :=
      Steps.single s₁.bounded_right (step_goto hP₂.head) s₁.bounded_right
    have s₃ := ih₂ P base hP s₁.bounded_right
    have := ((s₀.trans s₁).trans s₂).trans s₃
    have e₁ : 1 + t₁ + 1 + t₂ = t₁ + t₂ + 2 := by ring
    rw [e₁] at this
    exact this
  | @skip m =>
    intro P base hP hm
    exact Steps.refl _ hm

/-- An execution of the code `c` on a bounded memory makes the program that consists of the
translation of `c` and a final halt instruction halt, one instruction later. -/
theorem Exec.haltsIn {B : ℕ} {c : Code} {m m' : ℕ → ℤ} {t : ℕ} (h : Exec B c m t m')
    (hm : Bounded B m) :
    HaltsWithin (c.compile 0 ++ [⟨_, Instruction.halt⟩]) B m (t + 1) m' := by
  have hP : Holds (c.compile 0 ++ [⟨_, Instruction.halt⟩]) 0 (c.compile 0) :=
    (Holds.self _).left
  have s := h.steps _ 0 hP hm
  rw [zero_add] at s
  refine s.haltsIn ?_
  rw [List.getElem?_append_right (by rw [Code.length_compile])]
  simp [Code.length_compile]

end RAM


end

section

/-!
## A language with variables and arrays for random access machines

Programs are easier to write and to verify in a language whose state consists of finitely
many integer variables and finitely many arrays that do not overlap.  This part defines such
a language (`RAM.Stmt`), its big-step semantics `RAM.Run` with exact running times, its
translation `RAM.Stmt.compile` to the structured code of the first part, and proves
that the translation is faithful (`RAM.Run.exec`) for every memory that represents the state
(`RAM.Rep`).

The cell `0` of the machine is used for address computations, the cells `1, …, V` hold the
variables, the cells `V + 1, …, V + R` hold the addresses at which the arrays begin, and the
array `r` occupies the cells `base r, …, base r + cap r - 1`.  Reading or writing an entry of
an array takes two instructions; the other statements take as many instructions as their
translations to structured code.
-/

namespace RAM

/-- An operand of the language: a constant or a variable. -/
inductive Atom
  | const (c : ℤ)
  | var (v : ℕ)

/-- A state of the language: the values of the variables and the contents of the arrays. -/
structure Store where
  /-- The values of the variables. -/
  var : ℕ → ℤ
  /-- The contents of the arrays. -/
  arr : ℕ → ℕ → ℤ

/-- The value of an operand. -/
def Atom.eval (s : Store) : Atom → ℤ
  | Atom.const c => c
  | Atom.var v => s.var v

/-- The state after the variable `x` has received the value `v`. -/
def Store.setVar (s : Store) (x : ℕ) (v : ℤ) : Store :=
  ⟨fun y => if y = x then v else s.var y, s.arr⟩

/-- The state after the entry `i` of the array `r` has received the value `v`. -/
def Store.setArr (s : Store) (r i : ℕ) (v : ℤ) : Store :=
  ⟨s.var, fun r' i' => if r' = r ∧ i' = i then v else s.arr r' i'⟩

@[simp]
theorem Store.setVar_var_same (s : Store) (x : ℕ) (v : ℤ) : (s.setVar x v).var x = v := by
  simp [Store.setVar]

@[simp]
theorem Store.setVar_var_ne (s : Store) {x y : ℕ} (v : ℤ) (h : y ≠ x) :
    (s.setVar x v).var y = s.var y := by
  simp [Store.setVar, h]

@[simp]
theorem Store.setVar_arr (s : Store) (x : ℕ) (v : ℤ) : (s.setVar x v).arr = s.arr :=
  rfl

@[simp]
theorem Store.setArr_var (s : Store) (r i : ℕ) (v : ℤ) : (s.setArr r i v).var = s.var :=
  rfl

@[simp]
theorem Store.setArr_arr_same (s : Store) (r i : ℕ) (v : ℤ) : (s.setArr r i v).arr r i = v := by
  simp [Store.setArr]

theorem Store.setArr_arr_ne (s : Store) {r r' i i' : ℕ} (v : ℤ) (h : ¬(r' = r ∧ i' = i)) :
    (s.setArr r i v).arr r' i' = s.arr r' i' := by
  simp [Store.setArr, h]

@[simp]
theorem Store.setArr_arr_ne_arr (s : Store) {r r' : ℕ} (i i' : ℕ) (v : ℤ) (h : r' ≠ r) :
    (s.setArr r i v).arr r' i' = s.arr r' i' :=
  s.setArr_arr_ne v fun h' => h h'.1

@[simp]
theorem Store.setArr_arr_ne_idx (s : Store) (r : ℕ) {i i' : ℕ} (v : ℤ) (h : i' ≠ i) :
    (s.setArr r i v).arr r i' = s.arr r i' :=
  s.setArr_arr_ne v fun h' => h h'.2

/-- The statements of the language: an arithmetic assignment `x := a o b`, a read `x := r[i]`
of an array, a write `r[i] := a`, a sequence, a conditional, a loop that runs while a
comparison holds, and the empty statement. -/
inductive Stmt
  | op (x : ℕ) (o : Op) (a b : Atom)
  | load (x : ℕ) (r : ℕ) (i : Atom)
  | store (r : ℕ) (i : Atom) (a : Atom)
  | seq (c₁ c₂ : Stmt)
  | ite (c : Cmp) (a b : Atom) (c₁ c₂ : Stmt)
  | loop (c : Cmp) (a b : Atom) (body : Stmt)
  | skip

/-- The big-step semantics of the language: `Run B cap c s t s'` says that the statement `c`,
started in the state `s`, ends in the state `s'` after `t` instructions of the machine, that
every index of an array `r` that it uses is below `cap r`, and that every number it stores
is at most `B` in absolute value. -/
inductive Run (B : ℕ) (cap : ℕ → ℕ) : Stmt → Store → ℕ → Store → Prop
  | op {x : ℕ} {o : Op} {a b : Atom} {s : Store}
      (hdef : o.defined (a.eval s) (b.eval s) = true)
      (hB : (o.eval (a.eval s) (b.eval s)).natAbs ≤ B) :
      Run B cap (Stmt.op x o a b) s 1 (s.setVar x (o.eval (a.eval s) (b.eval s)))
  | load {x r : ℕ} {i : Atom} {s : Store} {j : ℕ} (hj : i.eval s = (j : ℤ)) (hcap : j < cap r) :
      Run B cap (Stmt.load x r i) s 2 (s.setVar x (s.arr r j))
  | store {r : ℕ} {i a : Atom} {s : Store} {j : ℕ} (hj : i.eval s = (j : ℤ)) (hcap : j < cap r)
      (hB : (a.eval s).natAbs ≤ B) :
      Run B cap (Stmt.store r i a) s 2 (s.setArr r j (a.eval s))
  | seq {c₁ c₂ : Stmt} {s s₁ s₂ : Store} {t₁ t₂ : ℕ} (h₁ : Run B cap c₁ s t₁ s₁)
      (h₂ : Run B cap c₂ s₁ t₂ s₂) : Run B cap (Stmt.seq c₁ c₂) s (t₁ + t₂) s₂
  | ite_true {c : Cmp} {a b : Atom} {c₁ c₂ : Stmt} {s s' : Store} {t : ℕ}
      (hc : c.eval (a.eval s) (b.eval s) = true) (h : Run B cap c₁ s t s') :
      Run B cap (Stmt.ite c a b c₁ c₂) s (t + 2) s'
  | ite_false {c : Cmp} {a b : Atom} {c₁ c₂ : Stmt} {s s' : Store} {t : ℕ}
      (hc : c.eval (a.eval s) (b.eval s) = false) (h : Run B cap c₂ s t s') :
      Run B cap (Stmt.ite c a b c₁ c₂) s (t + 1) s'
  | loop_false {c : Cmp} {a b : Atom} {body : Stmt} {s : Store}
      (hc : c.eval (a.eval s) (b.eval s) = false) : Run B cap (Stmt.loop c a b body) s 1 s
  | loop_true {c : Cmp} {a b : Atom} {body : Stmt} {s s₁ s₂ : Store} {t₁ t₂ : ℕ}
      (hc : c.eval (a.eval s) (b.eval s) = true) (h₁ : Run B cap body s t₁ s₁)
      (h₂ : Run B cap (Stmt.loop c a b body) s₁ t₂ s₂) :
      Run B cap (Stmt.loop c a b body) s (t₁ + t₂ + 2) s₂
  | skip {s : Store} : Run B cap Stmt.skip s 0 s

/-! ### Translation to structured code -/

/-- The operand of the machine for an operand of the language: the variable `v` lives in the
cell `v + 1`. -/
def Atom.operand : Atom → ℤ ⊕ ℕ × Bool
  | Atom.const c => Sum.inl c
  | Atom.var v => Sum.inr (v + 1, false)

/-- The translation of a statement into structured code, for `V` variables.  An access to the
entry `i` of the array `r` first puts its address into the cell `0`. -/
def Stmt.compile (V : ℕ) : Stmt → Code
  | Stmt.op x o a b => Code.op o (x + 1, false) a.operand b.operand
  | Stmt.load x r i =>
    Code.seq (Code.op Op.add (0, false) (Sum.inr (V + 1 + r, false)) i.operand)
      (Code.op Op.add (x + 1, false) (Sum.inr (0, true)) (Sum.inl 0))
  | Stmt.store r i a =>
    Code.seq (Code.op Op.add (0, false) (Sum.inr (V + 1 + r, false)) i.operand)
      (Code.op Op.add (0, true) a.operand (Sum.inl 0))
  | Stmt.seq c₁ c₂ => Code.seq (c₁.compile V) (c₂.compile V)
  | Stmt.ite c a b c₁ c₂ => Code.ite c a.operand b.operand (c₁.compile V) (c₂.compile V)
  | Stmt.loop c a b body => Code.loop c a.operand b.operand (body.compile V)
  | Stmt.skip => Code.skip

/-- Whether an operand only uses variables below `V`. -/
def Atom.wf (V : ℕ) : Atom → Bool
  | Atom.const _ => true
  | Atom.var v => decide (v < V)

/-- Whether a statement only uses variables below `V` and arrays below `R`. -/
def Stmt.wf (V R : ℕ) : Stmt → Bool
  | Stmt.op x _ a b => decide (x < V) && a.wf V && b.wf V
  | Stmt.load x r i => decide (x < V) && decide (r < R) && i.wf V
  | Stmt.store r i a => decide (r < R) && i.wf V && a.wf V
  | Stmt.seq c₁ c₂ => c₁.wf V R && c₂.wf V R
  | Stmt.ite _ a b c₁ c₂ => a.wf V && b.wf V && c₁.wf V R && c₂.wf V R
  | Stmt.loop _ a b body => a.wf V && b.wf V && body.wf V R
  | Stmt.skip => true

/-- The layout of a state in the memory of the machine: `V` variables in the cells
`1, …, V`, and `R` arrays, the array `r` in the cells `base r, …, base r + cap r - 1`, whose
addresses `base r` are kept in the cells `V + 1, …, V + R`. -/
structure Layout where
  /-- The number of variables. -/
  V : ℕ
  /-- The number of arrays. -/
  R : ℕ
  /-- The first cell of each array. -/
  base : ℕ → ℕ
  /-- The number of cells of each array. -/
  cap : ℕ → ℕ

/-- A layout is valid for the bound `B`: the arrays lie behind the cells of the variables and
of the addresses, they do not overlap, and their cells have numbers at most `B`. -/
structure Layout.Valid (L : Layout) (B : ℕ) : Prop where
  above : ∀ r, r < L.R → L.V + L.R < L.base r
  disjoint : ∀ r r', r < L.R → r' < L.R → r ≠ r' →
    L.base r + L.cap r ≤ L.base r' ∨ L.base r' + L.cap r' ≤ L.base r
  le : ∀ r, r < L.R → L.base r + L.cap r ≤ B

/-- The memory `m` represents the state `s` in the layout `L`. -/
structure Rep (L : Layout) (s : Store) (m : ℕ → ℤ) : Prop where
  var : ∀ v, v < L.V → m (v + 1) = s.var v
  ptr : ∀ r, r < L.R → m (L.V + 1 + r) = (L.base r : ℤ)
  arr : ∀ r, r < L.R → ∀ i, i < L.cap r → m (L.base r + i) = s.arr r i

/-- The cell that was written holds the new value. -/
theorem write_apply_same (m : ℕ → ℤ) (a : ℕ) (v : ℤ) : write m a v a = v := by
  simp [write]

/-- The other cells are unchanged by a write. -/
theorem write_apply_ne (m : ℕ → ℤ) {a b : ℕ} (v : ℤ) (h : b ≠ a) : write m a v b = m b := by
  simp [write, h]

/-- An execution of structured code keeps the memory bounded. -/
theorem Exec.bounded {B : ℕ} {c : Code} {m m' : ℕ → ℤ} {t : ℕ} (h : Exec B c m t m')
    (hm : Bounded B m) : Bounded B m' := by
  induction h with
  | op hx hy ha hdef hB => exact hm.write _ hB
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ hm)
  | ite_true _ _ _ _ ih => exact ih hm
  | ite_false _ _ _ _ ih => exact ih hm
  | loop_false _ _ _ => exact hm
  | loop_true _ _ _ _ _ ih₁ ih₂ => exact ih₂ (ih₁ hm)
  | skip => exact hm

/-- The value of the operand of the machine is the value of the operand of the language. -/
theorem Rep.value_operand {L : Layout} {s : Store} {m : ℕ → ℤ} (h : Rep L s m) {a : Atom}
    (ha : a.wf L.V = true) : value m a.operand = some (a.eval s) := by
  cases a with
  | const c => rfl
  | var v =>
    have hv : v < L.V := by simpa [Atom.wf] using ha
    simp [Atom.operand, value, address, Atom.eval, h.var v hv]

/-- Writing to the cell `0` does not change the state that a memory represents. -/
theorem Rep.write_zero {L : Layout} {B : ℕ} (hL : L.Valid B) {s : Store} {m : ℕ → ℤ}
    (h : Rep L s m) (v : ℤ) : Rep L s (write m 0 v) := by
  refine ⟨fun x hx => ?_, fun r hr => ?_, fun r hr i hi => ?_⟩
  · rw [write_apply_ne _ _ (by omega), h.var x hx]
  · rw [write_apply_ne _ _ (by omega), h.ptr r hr]
  · have := hL.above r hr
    rw [write_apply_ne _ _ (by omega), h.arr r hr i hi]

/-- Writing to the cell of a variable represents the assignment to the variable. -/
theorem Rep.write_var {L : Layout} {B : ℕ} (hL : L.Valid B) {s : Store} {m : ℕ → ℤ}
    (h : Rep L s m) {x : ℕ} (hx : x < L.V) (v : ℤ) :
    Rep L (s.setVar x v) (write m (x + 1) v) := by
  refine ⟨fun y hy => ?_, fun r hr => ?_, fun r hr i hi => ?_⟩
  · by_cases hyx : y = x
    · subst hyx
      rw [write_apply_same, Store.setVar_var_same]
    · rw [write_apply_ne _ _ (by omega), Store.setVar_var_ne _ _ hyx, h.var y hy]
  · rw [write_apply_ne _ _ (by omega), h.ptr r hr]
  · have := hL.above r hr
    rw [write_apply_ne _ _ (by omega), Store.setVar_arr, h.arr r hr i hi]

/-- Writing to a cell of an array represents the assignment to the entry of the array. -/
theorem Rep.write_arr {L : Layout} {B : ℕ} (hL : L.Valid B) {s : Store} {m : ℕ → ℤ}
    (h : Rep L s m) {r j : ℕ} (hr : r < L.R) (hj : j < L.cap r) (v : ℤ) :
    Rep L (s.setArr r j v) (write m (L.base r + j) v) := by
  have hab := hL.above r hr
  refine ⟨fun y hy => ?_, fun r' hr' => ?_, fun r' hr' i hi => ?_⟩
  · rw [write_apply_ne _ _ (by omega), Store.setArr_var, h.var y hy]
  · rw [write_apply_ne _ _ (by omega), h.ptr r' hr']
  · by_cases hrr : r' = r
    · subst hrr
      by_cases hij : i = j
      · subst hij
        rw [write_apply_same, Store.setArr_arr_same]
      · rw [write_apply_ne _ _ (by omega), Store.setArr_arr_ne_idx _ _ _ hij, h.arr r' hr' i hi]
    · have hd := hL.disjoint r' r hr' hr hrr
      rw [write_apply_ne _ _ (by omega), Store.setArr_arr_ne_arr _ _ _ _ hrr, h.arr r' hr' i hi]

/-- The translation is faithful: a run of a well formed statement is an execution of its
translation, with the same number of instructions, on every bounded memory that represents
the state. -/
theorem Run.exec {L : Layout} {B : ℕ} (hL : L.Valid B) {c : Stmt} {s s' : Store} {t : ℕ}
    (h : Run B L.cap c s t s') :
    c.wf L.V L.R = true → ∀ m : ℕ → ℤ, Rep L s m → Bounded B m →
      ∃ m' : ℕ → ℤ, Exec B (c.compile L.V) m t m' ∧ Rep L s' m' := by
  induction h with
  | @op x o a b s hdef hB =>
    intro hwf m hm _
    simp only [Stmt.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    obtain ⟨⟨hx, ha⟩, hb⟩ := hwf
    exact ⟨_, Exec.op (hm.value_operand ha) (hm.value_operand hb) rfl hdef hB,
      hm.write_var hL hx _⟩
  | @load x r i s j hj hcap =>
    intro hwf m hm hbd
    simp only [Stmt.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    obtain ⟨⟨hx, hr⟩, hi⟩ := hwf
    have hptr : value m (Sum.inr (L.V + 1 + r, false)) = some (L.base r : ℤ) := by
      simp [value, address, hm.ptr r hr]
    have hle := hL.le r hr
    have e₁ : Exec B (Code.op Op.add (0, false) (Sum.inr (L.V + 1 + r, false)) i.operand) m 1
        (write m 0 ((L.base r : ℤ) + i.eval s)) :=
      Exec.op hptr (hm.value_operand hi) rfl rfl (by
        change ((L.base r : ℤ) + i.eval s).natAbs ≤ B
        rw [hj]
        have : ((L.base r : ℤ) + (j : ℤ)).natAbs = L.base r + j := by
          rw [← Nat.cast_add, Int.natAbs_natCast]
        omega)
    have hm₁ := hm.write_zero hL ((L.base r : ℤ) + i.eval s)
    have haddr : address (write m 0 ((L.base r : ℤ) + i.eval s)) (0, true) =
        some (L.base r + j) := by
      have h0 : write m 0 ((L.base r : ℤ) + i.eval s) 0 = ((L.base r + j : ℕ) : ℤ) := by
        rw [write_apply_same, hj, Nat.cast_add]
      unfold address
      rw [if_pos rfl, h0, if_pos (Int.natCast_nonneg _), Int.toNat_natCast]
    have hval : value (write m 0 ((L.base r : ℤ) + i.eval s)) (Sum.inr (0, true)) =
        some (s.arr r j) := by
      simp only [value, Sum.elim_inr, haddr, Option.map_some]
      rw [hm₁.arr r hr j hcap]
    have e₂ := Exec.op (B := B) (o := Op.add) (γ := (x + 1, false)) (β := Sum.inl 0) hval rfl rfl
      rfl (by
        change (s.arr r j + 0).natAbs ≤ B
        rw [add_zero, ← hm.arr r hr j hcap]
        exact hbd _)
    refine ⟨_, Exec.seq e₁ e₂, ?_⟩
    have := hm₁.write_var hL hx (s.arr r j + 0)
    simpa [Op.eval] using this
  | @store r i a s j hj hcap hB =>
    intro hwf m hm hbd
    simp only [Stmt.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    obtain ⟨⟨hr, hi⟩, ha⟩ := hwf
    have hptr : value m (Sum.inr (L.V + 1 + r, false)) = some (L.base r : ℤ) := by
      simp [value, address, hm.ptr r hr]
    have hle := hL.le r hr
    have e₁ : Exec B (Code.op Op.add (0, false) (Sum.inr (L.V + 1 + r, false)) i.operand) m 1
        (write m 0 ((L.base r : ℤ) + i.eval s)) :=
      Exec.op hptr (hm.value_operand hi) rfl rfl (by
        change ((L.base r : ℤ) + i.eval s).natAbs ≤ B
        rw [hj]
        have : ((L.base r : ℤ) + (j : ℤ)).natAbs = L.base r + j := by
          rw [← Nat.cast_add, Int.natAbs_natCast]
        omega)
    have hm₁ := hm.write_zero hL ((L.base r : ℤ) + i.eval s)
    have haddr : address (write m 0 ((L.base r : ℤ) + i.eval s)) (0, true) =
        some (L.base r + j) := by
      have h0 : write m 0 ((L.base r : ℤ) + i.eval s) 0 = ((L.base r + j : ℕ) : ℤ) := by
        rw [write_apply_same, hj, Nat.cast_add]
      unfold address
      rw [if_pos rfl, h0, if_pos (Int.natCast_nonneg _), Int.toNat_natCast]
    have e₂ := Exec.op (B := B) (o := Op.add) (γ := (0, true)) (β := Sum.inl 0)
      (hm₁.value_operand ha) rfl haddr rfl (by
        change (a.eval s + 0).natAbs ≤ B
        rw [add_zero]
        exact hB)
    refine ⟨_, Exec.seq e₁ e₂, ?_⟩
    have := hm₁.write_arr hL hr hcap (a.eval s + 0)
    simpa [Op.eval] using this
  | @seq c₁ c₂ s s₁ s₂ t₁ t₂ h₁ h₂ ih₁ ih₂ =>
    intro hwf m hm hbd
    simp only [Stmt.wf, Bool.and_eq_true] at hwf
    obtain ⟨m₁, e₁, hm₁⟩ := ih₁ hwf.1 m hm hbd
    obtain ⟨m₂, e₂, hm₂⟩ := ih₂ hwf.2 m₁ hm₁ (e₁.bounded hbd)
    exact ⟨m₂, Exec.seq e₁ e₂, hm₂⟩
  | @ite_true c a b c₁ c₂ s s' t hc h ih =>
    intro hwf m hm hbd
    simp only [Stmt.wf, Bool.and_eq_true] at hwf
    obtain ⟨⟨⟨ha, hb⟩, hc₁⟩, hc₂⟩ := hwf
    obtain ⟨m', e, hm'⟩ := ih hc₁ m hm hbd
    exact ⟨m', Exec.ite_true (hm.value_operand ha) (hm.value_operand hb) hc e, hm'⟩
  | @ite_false c a b c₁ c₂ s s' t hc h ih =>
    intro hwf m hm hbd
    simp only [Stmt.wf, Bool.and_eq_true] at hwf
    obtain ⟨⟨⟨ha, hb⟩, hc₁⟩, hc₂⟩ := hwf
    obtain ⟨m', e, hm'⟩ := ih hc₂ m hm hbd
    exact ⟨m', Exec.ite_false (hm.value_operand ha) (hm.value_operand hb) hc e, hm'⟩
  | @loop_false c a b body s hc =>
    intro hwf m hm _
    simp only [Stmt.wf, Bool.and_eq_true] at hwf
    obtain ⟨⟨ha, hb⟩, _⟩ := hwf
    exact ⟨m, Exec.loop_false (hm.value_operand ha) (hm.value_operand hb) hc, hm⟩
  | @loop_true c a b body s s₁ s₂ t₁ t₂ hc h₁ h₂ ih₁ ih₂ =>
    intro hwf m hm hbd
    have hwf' := hwf
    simp only [Stmt.wf, Bool.and_eq_true] at hwf'
    obtain ⟨⟨ha, hb⟩, hbody⟩ := hwf'
    obtain ⟨m₁, e₁, hm₁⟩ := ih₁ hbody m hm hbd
    obtain ⟨m₂, e₂, hm₂⟩ := ih₂ hwf m₁ hm₁ (e₁.bounded hbd)
    exact ⟨m₂, Exec.loop_true (hm.value_operand ha) (hm.value_operand hb) hc e₁ e₂, hm₂⟩
  | @skip s =>
    intro _ m hm _
    exact ⟨m, Exec.skip, hm⟩

end RAM


end

section

/-!
## Verification rules for the language with variables and arrays

Tools for proving that a program of the language `RAM.Stmt` runs as intended within a given
number of instructions:

* `RAM.Stmt.block`: the sequence of a list of statements;
* `RAM.Stmt.post`, `RAM.Stmt.cost`, `RAM.Stmt.ok`, `RAM.Stmt.runs_of_ok`: a statement without
  loops runs to the state `c.post s` in `c.cost s` instructions as soon as the side
  conditions `c.ok B cap s` hold, and `c.cost s ≤ c.maxCost`;
* `RAM.Run.loop_count`: a loop that is known to make `N` rounds, with an invariant indexed
  by the number of rounds made;
* `RAM.Exec.loop_count`: the same rule for the structured code `RAM.Code`.
-/

namespace RAM

/-- The sequence of a list of statements. -/
def Stmt.block : List Stmt → Stmt
  | [] => Stmt.skip
  | c :: cs => Stmt.seq c (Stmt.block cs)

/-- The sequence of no statement does nothing. -/
theorem Stmt.block_nil : Stmt.block [] = Stmt.skip := by
  rw [Stmt.block]

/-- The assignment `x := a`. -/
def Stmt.set (x : ℕ) (a : Atom) : Stmt :=
  Stmt.op x Op.add a (Atom.const 0)

/-! ### Statements without loops -/

/-- The state after a statement without loops.  (A loop is treated as the empty statement;
`Stmt.ok` excludes it.) -/
def Stmt.post : Stmt → Store → Store
  | Stmt.op x o a b, s => s.setVar x (o.eval (a.eval s) (b.eval s))
  | Stmt.load x r i, s => s.setVar x (s.arr r (i.eval s).toNat)
  | Stmt.store r i a, s => s.setArr r (i.eval s).toNat (a.eval s)
  | Stmt.seq c₁ c₂, s => c₂.post (c₁.post s)
  | Stmt.ite c a b c₁ c₂, s =>
    if c.eval (a.eval s) (b.eval s) = true then c₁.post s else c₂.post s
  | Stmt.loop _ _ _ _, s => s
  | Stmt.skip, s => s

/-- The number of instructions that a statement without loops executes. -/
def Stmt.cost : Stmt → Store → ℕ
  | Stmt.op _ _ _ _, _ => 1
  | Stmt.load _ _ _, _ => 2
  | Stmt.store _ _ _, _ => 2
  | Stmt.seq c₁ c₂, s => c₁.cost s + c₂.cost (c₁.post s)
  | Stmt.ite c a b c₁ c₂, s =>
    if c.eval (a.eval s) (b.eval s) = true then c₁.cost s + 2 else c₂.cost s + 1
  | Stmt.loop _ _ _ _, _ => 0
  | Stmt.skip, _ => 0

/-- A bound, independent of the state, for the number of instructions that a statement
without loops executes. -/
def Stmt.maxCost : Stmt → ℕ
  | Stmt.op _ _ _ _ => 1
  | Stmt.load _ _ _ => 2
  | Stmt.store _ _ _ => 2
  | Stmt.seq c₁ c₂ => c₁.maxCost + c₂.maxCost
  | Stmt.ite _ _ _ c₁ c₂ => max (c₁.maxCost + 2) (c₂.maxCost + 1)
  | Stmt.loop _ _ _ _ => 0
  | Stmt.skip => 0

/-- The side conditions under which a statement without loops runs: divisors are not zero,
indices are within the arrays, the numbers stored are bounded.  It fails on loops. -/
def Stmt.ok (B : ℕ) (cap : ℕ → ℕ) : Stmt → Store → Prop
  | Stmt.op _ o a b, s =>
    o.defined (a.eval s) (b.eval s) = true ∧ (o.eval (a.eval s) (b.eval s)).natAbs ≤ B
  | Stmt.load _ r i, s => 0 ≤ i.eval s ∧ (i.eval s).toNat < cap r
  | Stmt.store r i a, s => 0 ≤ i.eval s ∧ (i.eval s).toNat < cap r ∧ (a.eval s).natAbs ≤ B
  | Stmt.seq c₁ c₂, s => c₁.ok B cap s ∧ c₂.ok B cap (c₁.post s)
  | Stmt.ite c a b c₁ c₂, s =>
    if c.eval (a.eval s) (b.eval s) = true then c₁.ok B cap s else c₂.ok B cap s
  | Stmt.loop _ _ _ _, _ => False
  | Stmt.skip, _ => True

/-- A statement without loops whose side conditions hold runs to `c.post s` in `c.cost s`
instructions. -/
theorem Stmt.runs_of_ok {B : ℕ} {cap : ℕ → ℕ} (c : Stmt) :
    ∀ s : Store, c.ok B cap s → Run B cap c s (c.cost s) (c.post s) := by
  induction c with
  | op x o a b =>
    intro s h
    exact Run.op h.1 h.2
  | load x r i =>
    intro s h
    exact Run.load (Int.toNat_of_nonneg h.1).symm h.2
  | store r i a =>
    intro s h
    exact Run.store (Int.toNat_of_nonneg h.1).symm h.2.1 h.2.2
  | seq c₁ c₂ ih₁ ih₂ =>
    intro s h
    exact Run.seq (ih₁ s h.1) (ih₂ _ h.2)
  | ite c a b c₁ c₂ ih₁ ih₂ =>
    intro s h
    by_cases hc : c.eval (a.eval s) (b.eval s) = true
    · simp only [Stmt.ok, hc, if_true] at h
      simp only [Stmt.cost, Stmt.post, hc, if_true]
      exact Run.ite_true hc (ih₁ s h)
    · simp only [Stmt.ok, hc] at h
      simp only [Stmt.cost, Stmt.post, hc]
      exact Run.ite_false (by simpa using hc) (ih₂ s h)
  | loop c a b body _ =>
    intro s h
    exact absurd h (by simp [Stmt.ok])
  | skip =>
    intro s _
    exact Run.skip

/-- The number of instructions of a statement without loops is at most `maxCost`. -/
theorem Stmt.cost_le_maxCost (c : Stmt) : ∀ s : Store, c.cost s ≤ c.maxCost := by
  induction c with
  | op x o a b => intro s; exact le_rfl
  | load x r i => intro s; exact le_rfl
  | store r i a => intro s; exact le_rfl
  | seq c₁ c₂ ih₁ ih₂ =>
    intro s
    exact Nat.add_le_add (ih₁ s) (ih₂ _)
  | ite c a b c₁ c₂ ih₁ ih₂ =>
    intro s
    simp only [Stmt.cost, Stmt.maxCost]
    split
    · exact le_trans (Nat.add_le_add_right (ih₁ s) 2) (le_max_left _ _)
    · exact le_trans (Nat.add_le_add_right (ih₂ s) 1) (le_max_right _ _)
  | loop c a b body _ => intro s; exact le_rfl
  | skip => intro s; exact le_rfl

/-- A statement without loops whose side conditions hold runs to `c.post s` within
`c.maxCost` instructions. -/
theorem Stmt.exists_runs_of_ok {B : ℕ} {cap : ℕ → ℕ} (c : Stmt) (s : Store)
    (h : c.ok B cap s) : ∃ t, Run B cap c s t (c.post s) ∧ t ≤ c.maxCost :=
  ⟨c.cost s, c.runs_of_ok s h, c.cost_le_maxCost s⟩

/-! ### Loops -/

/-- The rule for a loop that makes `N` rounds.  `Inv i` describes the states after `i`
rounds; in such a state with `i < N` the test holds and the body leads, within `cost i`
instructions, to a state that satisfies `Inv (i + 1)`; in a state that satisfies `Inv N` the
test fails.  Then the loop, started in a state that satisfies `Inv 0`, ends in a state that
satisfies `Inv N` within `∑ i < N, (cost i + 2) + 1` instructions. -/
theorem Run.loop_count {B : ℕ} {cap : ℕ → ℕ} {c : Cmp} {a b : Atom} {body : Stmt}
    (Inv : ℕ → Store → Prop) (N : ℕ) (cost : ℕ → ℕ)
    (hbody : ∀ i, i < N → ∀ s, Inv i s → c.eval (a.eval s) (b.eval s) = true ∧
      ∃ s' t, Run B cap body s t s' ∧ t ≤ cost i ∧ Inv (i + 1) s')
    (hexit : ∀ s, Inv N s → c.eval (a.eval s) (b.eval s) = false) (s : Store) (h0 : Inv 0 s) :
    ∃ s' t, Run B cap (Stmt.loop c a b body) s t s' ∧
      t ≤ (∑ i ∈ Finset.range N, (cost i + 2)) + 1 ∧ Inv N s' := by
  have key : ∀ k, k ≤ N → ∀ s, Inv (N - k) s → ∃ s' t, Run B cap (Stmt.loop c a b body) s t s' ∧
      t ≤ (∑ i ∈ Finset.Ico (N - k) N, (cost i + 2)) + 1 ∧ Inv N s' := by
    intro k
    induction k with
    | zero =>
      intro _ s hs
      exact ⟨s, 1, Run.loop_false (hexit s hs), by simp, hs⟩
    | succ k ih =>
      intro hk s hs
      have hi : N - (k + 1) < N := by omega
      obtain ⟨hc, s₁, t₁, h₁, ht₁, hs₁⟩ := hbody _ hi s hs
      have e : N - (k + 1) + 1 = N - k := by omega
      rw [e] at hs₁
      obtain ⟨s₂, t₂, h₂, ht₂, hs₂⟩ := ih (by omega) s₁ hs₁
      refine ⟨s₂, t₁ + t₂ + 2, Run.loop_true hc h₁ h₂, ?_, hs₂⟩
      rw [Finset.sum_eq_sum_Ico_succ_bot hi, e]
      omega
  have := key N le_rfl s (by rw [Nat.sub_self]; exact h0)
  rw [Nat.sub_self, ← Finset.range_eq_Ico] at this
  exact this

/-- The rule for a loop that makes `N` rounds of at most `T` instructions each: it ends
within `N * (T + 2) + 1` instructions. -/
theorem Run.loop_count_le {B : ℕ} {cap : ℕ → ℕ} {c : Cmp} {a b : Atom} {body : Stmt}
    (Inv : ℕ → Store → Prop) (N T : ℕ)
    (hbody : ∀ i, i < N → ∀ s, Inv i s → c.eval (a.eval s) (b.eval s) = true ∧
      ∃ s' t, Run B cap body s t s' ∧ t ≤ T ∧ Inv (i + 1) s')
    (hexit : ∀ s, Inv N s → c.eval (a.eval s) (b.eval s) = false) (s : Store) (h0 : Inv 0 s) :
    ∃ s' t, Run B cap (Stmt.loop c a b body) s t s' ∧ t ≤ N * (T + 2) + 1 ∧ Inv N s' := by
  obtain ⟨s', t, h, ht, hs'⟩ := Run.loop_count Inv N (fun _ => T) hbody hexit s h0
  refine ⟨s', t, h, ?_, hs'⟩
  simpa using ht

/-- The rule for a loop of structured code that makes `N` rounds, with an invariant indexed
by the number of rounds made. -/
theorem Exec.loop_count {B : ℕ} {c : Cmp} {α β : ℤ ⊕ ℕ × Bool} {body : Code}
    (Inv : ℕ → (ℕ → ℤ) → Prop) (N T : ℕ)
    (hbody : ∀ i, i < N → ∀ m, Inv i m → ∃ x y, value m α = some x ∧ value m β = some y ∧
      c.eval x y = true ∧ ∃ m' t, Exec B body m t m' ∧ t ≤ T ∧ Inv (i + 1) m')
    (hexit : ∀ m, Inv N m → ∃ x y, value m α = some x ∧ value m β = some y ∧
      c.eval x y = false) (m : ℕ → ℤ) (h0 : Inv 0 m) :
    ∃ m' t, Exec B (Code.loop c α β body) m t m' ∧ t ≤ N * (T + 2) + 1 ∧ Inv N m' := by
  have key : ∀ k, k ≤ N → ∀ m, Inv (N - k) m → ∃ m' t, Exec B (Code.loop c α β body) m t m' ∧
      t ≤ k * (T + 2) + 1 ∧ Inv N m' := by
    intro k
    induction k with
    | zero =>
      intro _ m hm
      obtain ⟨x, y, hx, hy, hc⟩ := hexit m hm
      exact ⟨m, 1, Exec.loop_false hx hy hc, by simp, hm⟩
    | succ k ih =>
      intro hk m hm
      have hi : N - (k + 1) < N := by omega
      obtain ⟨x, y, hx, hy, hc, m₁, t₁, h₁, ht₁, hm₁⟩ := hbody _ hi m hm
      have e : N - (k + 1) + 1 = N - k := by omega
      rw [e] at hm₁
      obtain ⟨m₂, t₂, h₂, ht₂, hm₂⟩ := ih (by omega) m₁ hm₁
      refine ⟨m₂, t₁ + t₂ + 2, Exec.loop_true hx hy hc h₁ h₂, ?_, hm₂⟩
      have : (k + 1) * (T + 2) + 1 = k * (T + 2) + 1 + (T + 2) := by ring
      omega
  exact key N le_rfl m (by rw [Nat.sub_self]; exact h0)

end RAM


end

section

/-!
## From a program with variables and arrays to a halting machine

A program of the language `RAM.Stmt` expects its input in variables and
arrays.  A machine that is started on the memory `n, L, x₀, …, x_{L-1}, 0, 0, …` (with all
`xᵢ ≠ 0`) first has to move the numbers `xᵢ` out of the way and to set up the addresses of the
arrays.  This part provides that prologue, as structured code, and proves that the complete
program

`prologue ; main ; cell 0 := variable 2 ; halt`

halts with the answer of `main` in the cell `0` (`RAM.haltsIn_program`, and
`RAM.haltsIn_program_of_list` for a memory given as a list), and that one constant bounds
its running time and the numbers it stores for all inputs
(`RAM.exists_const_haltsIn_program`).  After the prologue
the variable `0` holds `n`, the variable `1` holds `L`, and the entries `0, …, L - 1` of the
array `0` hold the numbers `xᵢ`; every array has `(L + 2) * (n + 2)` cells.
-/

namespace RAM

/-- An arithmetic instruction with a stated result. -/
theorem Exec.op' {B : ℕ} {o : Op} {γ : ℕ × Bool} {α β : ℤ ⊕ ℕ × Bool} {m : ℕ → ℤ} {x y v : ℤ}
    {a : ℕ} (hx : value m α = some x) (hy : value m β = some y) (ha : address m γ = some a)
    (hdef : o.defined x y = true) (hv : o.eval x y = v) (hB : v.natAbs ≤ B) :
    Exec B (Code.op o γ α β) m 1 (write m a v) := by
  subst hv
  exact Exec.op hx hy ha hdef hB

/-- The value of a direct reference. -/
theorem value_direct (m : ℕ → ℤ) (a : ℕ) : value m (Sum.inr (a, false)) = some (m a) := by
  simp [value, address]

/-- The value of an indirect reference through a cell that holds a natural number. -/
theorem value_indirect (m : ℕ → ℤ) (a : ℕ) {j : ℕ} (h : m a = (j : ℤ)) :
    value m (Sum.inr (a, true)) = some (m j) := by
  simp [value, address, h]

/-- A direct target. -/
theorem address_direct (m : ℕ → ℤ) (a : ℕ) : address m (a, false) = some a := by
  simp [address]

/-- An indirect target through a cell that holds a natural number. -/
theorem address_indirect (m : ℕ → ℤ) (a : ℕ) {j : ℕ} (h : m a = (j : ℤ)) :
    address m (a, true) = some j := by
  simp [address, h]

/-- The absolute value of a natural number. -/
theorem natAbs_natCast_le {j B : ℕ} (h : j ≤ B) : ((j : ℕ) : ℤ).natAbs ≤ B := by
  rw [Int.natAbs_natCast]
  exact h

/-! ### The code of the prologue -/

/-- The first part of the prologue: the number `n` is saved in the cell `L + V + R + 2`, the
cell `0` becomes the address `2` of the first input number and the cell `1` the address
`L + V + R + 3` of the array `0`. -/
def proInit (V R : ℕ) : Code :=
  Code.seq (Code.op Op.add (1, false) (Sum.inr (1, false)) (Sum.inl ((V + R + 2 : ℕ) : ℤ)))
    (Code.seq (Code.op Op.add (1, true) (Sum.inr (0, false)) (Sum.inl 0))
      (Code.seq (Code.op Op.add (0, false) (Sum.inl 2) (Sum.inl 0))
        (Code.op Op.add (1, false) (Sum.inr (1, false)) (Sum.inl 1))))

/-- One round of the copy loop: copy one number and advance both addresses. -/
def proCopyBody : Code :=
  Code.seq (Code.op Op.add (1, true) (Sum.inr (0, true)) (Sum.inl 0))
    (Code.seq (Code.op Op.add (0, false) (Sum.inr (0, false)) (Sum.inl 1))
      (Code.op Op.add (1, false) (Sum.inr (1, false)) (Sum.inl 1)))

/-- The copy loop: the input numbers are copied to the array `0` until a zero is met. -/
def proCopy : Code :=
  Code.loop Cmp.ne (Sum.inr (0, true)) (Sum.inl 0) proCopyBody

/-- The third part of the prologue: the variables `0` and `1` receive `n` and `L`, the
address of the array `0` is stored, and the cell `0` receives the size `(L + 2) * (n + 2)` of
the arrays. -/
def proFix (V R : ℕ) : Code :=
  Code.seq (Code.op Op.sub (2, false) (Sum.inr (0, false)) (Sum.inl 2))
    (Code.seq (Code.op Op.add (0, false) (Sum.inr (0, false)) (Sum.inl ((V + R : ℕ) : ℤ)))
      (Code.seq (Code.op Op.add (1, false) (Sum.inr (0, true)) (Sum.inl 0))
        (Code.seq
          (Code.op Op.add (V + 1, false) (Sum.inr (2, false)) (Sum.inl ((V + R + 3 : ℕ) : ℤ)))
          (Code.seq (Code.op Op.add (0, false) (Sum.inr (2, false)) (Sum.inl 2))
            (Code.seq (Code.op Op.add (3, false) (Sum.inr (1, false)) (Sum.inl 2))
              (Code.op Op.mul (0, false) (Sum.inr (0, false)) (Sum.inr (3, false))))))))

/-- The last part of the prologue: the addresses of the arrays `1, …, r`, each the previous
address plus the size in the cell `0`. -/
def proPtrs (V : ℕ) : ℕ → Code
  | 0 => Code.skip
  | r + 1 =>
    Code.seq (proPtrs V r)
      (Code.op Op.add (V + 2 + r, false) (Sum.inr (V + 1 + r, false)) (Sum.inr (0, false)))

/-- The prologue for `V` variables and `R` arrays. -/
def prologue (V R : ℕ) : Code :=
  Code.seq (proInit V R) (Code.seq proCopy (Code.seq (proFix V R) (proPtrs V (R - 1))))

/-- The complete program of a statement `main`: the prologue, the translation of `main`, the
copy of the variable `2` to the cell `0`, and the halt instruction. -/
def program (V R : ℕ) (main : Stmt) : List (Σ f, Instruction f) :=
  (Code.seq (prologue V R) (Code.seq (main.compile V)
    (Code.op Op.add (0, false) (Sum.inr (3, false)) (Sum.inl 0)))).compile 0 ++
      [⟨_, Instruction.halt⟩]

/-- The layout of the state after the prologue: every array has `(L + 2) * (n + 2)` cells,
and the array `0` begins at the cell `L + V + R + 3`. -/
def inputLayout (V R n L : ℕ) : Layout :=
  ⟨V, R, fun r => L + V + R + 3 + r * ((L + 2) * (n + 2)), fun _ => (L + 2) * (n + 2)⟩

/-- The layout after the prologue is valid for every bound that exceeds its last cell. -/
theorem inputLayout_valid (V R n L B : ℕ)
    (hB : L + V + R + 3 + R * ((L + 2) * (n + 2)) ≤ B) : (inputLayout V R n L).Valid B := by
  refine ⟨fun r _ => ?_, fun r r' hr hr' hne => ?_, fun r hr => ?_⟩
  · change V + R < L + V + R + 3 + r * ((L + 2) * (n + 2))
    omega
  · change L + V + R + 3 + r * ((L + 2) * (n + 2)) + (L + 2) * (n + 2) ≤
        L + V + R + 3 + r' * ((L + 2) * (n + 2)) ∨
      L + V + R + 3 + r' * ((L + 2) * (n + 2)) + (L + 2) * (n + 2) ≤
        L + V + R + 3 + r * ((L + 2) * (n + 2))
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · left
      have := Nat.mul_le_mul_right ((L + 2) * (n + 2)) (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      omega
    · right
      have := Nat.mul_le_mul_right ((L + 2) * (n + 2)) (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      omega
  · change L + V + R + 3 + r * ((L + 2) * (n + 2)) + (L + 2) * (n + 2) ≤ B
    have hr' : r < R := hr
    have := Nat.mul_le_mul_right ((L + 2) * (n + 2)) (Nat.succ_le_of_lt hr')
    rw [Nat.succ_mul] at this
    omega

/-! ### The execution of the prologue -/

/-- The first part of the prologue, on a memory that begins with `n, L`. -/
theorem exec_proInit {B V R n L : ℕ} {m₀ : ℕ → ℤ} (h0 : m₀ 0 = n) (h1 : m₀ 1 = L)
    (hn : n ≤ B) (hB : L + V + R + 3 ≤ B) :
    ∃ m, Exec B (proInit V R) m₀ 4 m ∧ m 0 = 2 ∧ m 1 = ((L + V + R + 3 : ℕ) : ℤ) ∧
      m (L + V + R + 2) = n ∧ ∀ a, a ≠ 0 → a ≠ 1 → a ≠ L + V + R + 2 → m a = m₀ a := by
  have e₁ : Exec B (Code.op Op.add (1, false) (Sum.inr (1, false))
      (Sum.inl ((V + R + 2 : ℕ) : ℤ))) m₀ 1 (write m₀ 1 ((L + V + R + 2 : ℕ) : ℤ)) :=
    Exec.op' (value_direct m₀ 1) rfl (address_direct m₀ 1) rfl
      (by change m₀ 1 + ((V + R + 2 : ℕ) : ℤ) = _; rw [h1]; push_cast; ring)
      (natAbs_natCast_le (by omega))
  have e₂ : Exec B (Code.op Op.add (1, true) (Sum.inr (0, false)) (Sum.inl 0))
      (write m₀ 1 ((L + V + R + 2 : ℕ) : ℤ)) 1
      (write (write m₀ 1 ((L + V + R + 2 : ℕ) : ℤ)) (L + V + R + 2) (n : ℤ)) :=
    Exec.op' (value_direct _ 0) rfl (address_indirect _ 1 (write_apply_same _ _ _)) rfl
      (by
        change write m₀ 1 _ 0 + 0 = _
        rw [write_apply_ne _ _ (by omega), h0, add_zero])
      (natAbs_natCast_le hn)
  have e₃ : Exec B (Code.op Op.add (0, false) (Sum.inl 2) (Sum.inl 0))
      (write (write m₀ 1 ((L + V + R + 2 : ℕ) : ℤ)) (L + V + R + 2) (n : ℤ)) 1
      (write (write (write m₀ 1 ((L + V + R + 2 : ℕ) : ℤ)) (L + V + R + 2) (n : ℤ)) 0
        ((2 : ℕ) : ℤ)) :=
    Exec.op' rfl rfl (address_direct _ 0) rfl rfl (natAbs_natCast_le (by omega))
  have e₄ : Exec B (Code.op Op.add (1, false) (Sum.inr (1, false)) (Sum.inl 1))
      (write (write (write m₀ 1 ((L + V + R + 2 : ℕ) : ℤ)) (L + V + R + 2) (n : ℤ)) 0
        ((2 : ℕ) : ℤ)) 1
      (write (write (write (write m₀ 1 ((L + V + R + 2 : ℕ) : ℤ)) (L + V + R + 2) (n : ℤ)) 0
        ((2 : ℕ) : ℤ)) 1 ((L + V + R + 3 : ℕ) : ℤ)) :=
    Exec.op' (value_direct _ 1) rfl (address_direct _ 1) rfl
      (by
        change write (write (write m₀ 1 _) _ _) 0 _ 1 + 1 = _
        rw [write_apply_ne _ _ (by omega), write_apply_ne _ _ (by omega), write_apply_same]
        push_cast
        ring)
      (natAbs_natCast_le (by omega))
  refine ⟨_, Exec.seq e₁ (Exec.seq e₂ (Exec.seq e₃ e₄)), ?_, ?_, ?_, fun a ha0 ha1 haA => ?_⟩
  · rw [write_apply_ne _ _ (by omega), write_apply_same]
    rfl
  · rw [write_apply_same]
  · rw [write_apply_ne _ _ (by omega), write_apply_ne _ _ (by omega), write_apply_same]
  · rw [write_apply_ne _ _ ha1, write_apply_ne _ _ ha0, write_apply_ne _ _ haA,
      write_apply_ne _ _ ha1]

/-- The copy loop moves the numbers `m₀ 2, …, m₀ (L + 1)` behind the cell `L + V + R + 2`. -/
theorem exec_proCopy {B V R L : ℕ} {m₀ m : ℕ → ℤ} (hV : 3 ≤ V)
    (hx : ∀ i, i < L → m₀ (2 + i) ≠ 0) (hz : m₀ (L + 2) = 0) (hm₀ : Bounded B m₀)
    (hB : L + V + R + 3 + L ≤ B) (hm0 : m 0 = 2) (hm1 : m 1 = ((L + V + R + 3 : ℕ) : ℤ))
    (hm : ∀ a, a ≠ 0 → a ≠ 1 → a ≠ L + V + R + 2 → m a = m₀ a) :
    ∃ m' t, Exec B proCopy m t m' ∧ t ≤ 5 * L + 1 ∧ m' 0 = ((L + 2 : ℕ) : ℤ) ∧
      (∀ j, j < L → m' (L + V + R + 3 + j) = m₀ (2 + j)) ∧
      ∀ a, a ≠ 0 → a ≠ 1 → ¬(L + V + R + 3 ≤ a ∧ a < L + V + R + 3 + L) → m' a = m a := by
  obtain ⟨m', t, he, ht, h0', -, hcopy, hrest⟩ := Exec.loop_count (B := B) (c := Cmp.ne)
    (α := Sum.inr (0, true)) (β := Sum.inl 0) (body := proCopyBody)
    (fun i m' => m' 0 = ((2 + i : ℕ) : ℤ) ∧ m' 1 = ((L + V + R + 3 + i : ℕ) : ℤ) ∧
      (∀ j, j < i → m' (L + V + R + 3 + j) = m₀ (2 + j)) ∧
      ∀ a, a ≠ 0 → a ≠ 1 → ¬(L + V + R + 3 ≤ a ∧ a < L + V + R + 3 + i) → m' a = m a) L 3
    (by
      rintro i hi m' ⟨h0', h1', hcopy, hrest⟩
      have hcell : m' (2 + i) = m₀ (2 + i) := by
        rw [hrest _ (by omega) (by omega) (by omega), hm _ (by omega) (by omega) (by omega)]
      refine ⟨m' (2 + i), 0, value_indirect m' 0 h0', rfl, ?_, ?_⟩
      · rw [hcell]
        simpa [Cmp.eval] using hx i hi
      have e₁ : Exec B (Code.op Op.add (1, true) (Sum.inr (0, true)) (Sum.inl 0)) m' 1
          (write m' (L + V + R + 3 + i) (m₀ (2 + i))) :=
        Exec.op' (value_indirect m' 0 h0') rfl (address_indirect m' 1 h1') rfl
          (by change m' (2 + i) + 0 = _; rw [add_zero, hcell]) (hm₀ _)
      have e₂ : Exec B (Code.op Op.add (0, false) (Sum.inr (0, false)) (Sum.inl 1))
          (write m' (L + V + R + 3 + i) (m₀ (2 + i))) 1
          (write (write m' (L + V + R + 3 + i) (m₀ (2 + i))) 0 ((2 + (i + 1) : ℕ) : ℤ)) :=
        Exec.op' (value_direct _ 0) rfl (address_direct _ 0) rfl
          (by
            change write m' _ _ 0 + 1 = _
            rw [write_apply_ne _ _ (by omega), h0']
            push_cast
            ring)
          (natAbs_natCast_le (by omega))
      have e₃ : Exec B (Code.op Op.add (1, false) (Sum.inr (1, false)) (Sum.inl 1))
          (write (write m' (L + V + R + 3 + i) (m₀ (2 + i))) 0 ((2 + (i + 1) : ℕ) : ℤ)) 1
          (write (write (write m' (L + V + R + 3 + i) (m₀ (2 + i))) 0 ((2 + (i + 1) : ℕ) : ℤ))
            1 ((L + V + R + 3 + (i + 1) : ℕ) : ℤ)) :=
        Exec.op' (value_direct _ 1) rfl (address_direct _ 1) rfl
          (by
            change write (write m' _ _) 0 _ 1 + 1 = _
            rw [write_apply_ne _ _ (by omega), write_apply_ne _ _ (by omega), h1']
            push_cast
            ring)
          (natAbs_natCast_le (by omega))
      refine ⟨_, 3, Exec.seq e₁ (Exec.seq e₂ e₃), le_rfl, ?_, ?_, fun j hj => ?_,
        fun a ha0 ha1 ha => ?_⟩
      · rw [write_apply_ne _ _ (by omega), write_apply_same]
      · rw [write_apply_same]
      · rw [write_apply_ne _ _ (by omega), write_apply_ne _ _ (by omega)]
        by_cases hji : j = i
        · subst hji
          rw [write_apply_same]
        · rw [write_apply_ne _ _ (by omega), hcopy j (by omega)]
      · rw [write_apply_ne _ _ ha1, write_apply_ne _ _ ha0, write_apply_ne _ _ (by omega),
          hrest a ha0 ha1 (by omega)])
    (by
      rintro m' ⟨h0', h1', hcopy, hrest⟩
      refine ⟨m' (2 + L), 0, value_indirect m' 0 h0', rfl, ?_⟩
      rw [hrest _ (by omega) (by omega) (by omega), hm _ (by omega) (by omega) (by omega),
        add_comm 2 L, hz]
      rfl)
    m ⟨by rw [hm0]; rfl, by rw [hm1], fun j hj => absurd hj (Nat.not_lt_zero j),
      fun a _ _ _ => rfl⟩
  refine ⟨m', t, he, by omega, ?_, hcopy, hrest⟩
  rw [h0', add_comm 2 L]

/-- The third part of the prologue. -/
theorem exec_proFix {B V R n L : ℕ} {m : ℕ → ℤ} (hV : 3 ≤ V)
    (hm0 : m 0 = ((L + 2 : ℕ) : ℤ)) (hmA : m (L + V + R + 2) = n)
    (hB : L + V + R + 3 + (L + 2) * (n + 2) ≤ B) :
    ∃ m', Exec B (proFix V R) m 7 m' ∧ m' 0 = (((L + 2) * (n + 2) : ℕ) : ℤ) ∧ m' 1 = n ∧
      m' 2 = L ∧ m' (V + 1) = ((L + V + R + 3 : ℕ) : ℤ) ∧ ∀ a, V + 1 < a → m' a = m a := by
  have hK₁ : n + 2 ≤ (L + 2) * (n + 2) := Nat.le_mul_of_pos_left _ (by omega)
  have hK₂ : L + 2 ≤ (L + 2) * (n + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have e₁ : Exec B (Code.op Op.sub (2, false) (Sum.inr (0, false)) (Sum.inl 2)) m 1
      (write m 2 (L : ℤ)) :=
    Exec.op' (value_direct m 0) rfl (address_direct m 2) rfl
      (by change m 0 - 2 = _; rw [hm0]; push_cast; ring) (natAbs_natCast_le (by omega))
  set m₁ := write m 2 (L : ℤ) with hm₁
  have e₂ : Exec B (Code.op Op.add (0, false) (Sum.inr (0, false))
      (Sum.inl ((V + R : ℕ) : ℤ))) m₁ 1 (write m₁ 0 ((L + V + R + 2 : ℕ) : ℤ)) :=
    Exec.op' (value_direct m₁ 0) rfl (address_direct m₁ 0) rfl
      (by
        change m₁ 0 + ((V + R : ℕ) : ℤ) = _
        rw [hm₁, write_apply_ne _ _ (by omega), hm0]
        push_cast
        ring)
      (natAbs_natCast_le (by omega))
  set m₂ := write m₁ 0 ((L + V + R + 2 : ℕ) : ℤ) with hm₂
  have e₃ : Exec B (Code.op Op.add (1, false) (Sum.inr (0, true)) (Sum.inl 0)) m₂ 1
      (write m₂ 1 (n : ℤ)) :=
    Exec.op' (value_indirect m₂ 0 (write_apply_same _ _ _)) rfl (address_direct m₂ 1) rfl
      (by
        change m₂ (L + V + R + 2) + 0 = _
        rw [hm₂, write_apply_ne _ _ (by omega), hm₁, write_apply_ne _ _ (by omega), hmA,
          add_zero])
      (natAbs_natCast_le (by omega))
  set m₃ := write m₂ 1 (n : ℤ) with hm₃
  have e₄ : Exec B (Code.op Op.add (V + 1, false) (Sum.inr (2, false))
      (Sum.inl ((V + R + 3 : ℕ) : ℤ))) m₃ 1 (write m₃ (V + 1) ((L + V + R + 3 : ℕ) : ℤ)) :=
    Exec.op' (value_direct m₃ 2) rfl (address_direct m₃ (V + 1)) rfl
      (by
        change m₃ 2 + ((V + R + 3 : ℕ) : ℤ) = _
        rw [hm₃, write_apply_ne _ _ (by omega), hm₂, write_apply_ne _ _ (by omega), hm₁,
          write_apply_same]
        push_cast
        ring)
      (natAbs_natCast_le (by omega))
  set m₄ := write m₃ (V + 1) ((L + V + R + 3 : ℕ) : ℤ) with hm₄
  have e₅ : Exec B (Code.op Op.add (0, false) (Sum.inr (2, false)) (Sum.inl 2)) m₄ 1
      (write m₄ 0 ((L + 2 : ℕ) : ℤ)) :=
    Exec.op' (value_direct m₄ 2) rfl (address_direct m₄ 0) rfl
      (by
        change m₄ 2 + 2 = _
        rw [hm₄, write_apply_ne _ _ (by omega), hm₃, write_apply_ne _ _ (by omega), hm₂,
          write_apply_ne _ _ (by omega), hm₁, write_apply_same]
        push_cast
        ring)
      (natAbs_natCast_le (by omega))
  set m₅ := write m₄ 0 ((L + 2 : ℕ) : ℤ) with hm₅
  have e₆ : Exec B (Code.op Op.add (3, false) (Sum.inr (1, false)) (Sum.inl 2)) m₅ 1
      (write m₅ 3 ((n + 2 : ℕ) : ℤ)) :=
    Exec.op' (value_direct m₅ 1) rfl (address_direct m₅ 3) rfl
      (by
        change m₅ 1 + 2 = _
        rw [hm₅, write_apply_ne _ _ (by omega), hm₄, write_apply_ne _ _ (by omega), hm₃,
          write_apply_same]
        push_cast
        ring)
      (natAbs_natCast_le (by omega))
  set m₆ := write m₅ 3 ((n + 2 : ℕ) : ℤ) with hm₆
  have e₇ : Exec B (Code.op Op.mul (0, false) (Sum.inr (0, false)) (Sum.inr (3, false))) m₆ 1
      (write m₆ 0 (((L + 2) * (n + 2) : ℕ) : ℤ)) :=
    Exec.op' (value_direct m₆ 0) (value_direct m₆ 3) (address_direct m₆ 0) rfl
      (by
        change m₆ 0 * m₆ 3 = _
        rw [hm₆, write_apply_same, write_apply_ne _ _ (by omega), hm₅, write_apply_same]
        push_cast
        ring)
      (natAbs_natCast_le (by omega))
  refine ⟨_, Exec.seq e₁ (Exec.seq e₂ (Exec.seq e₃ (Exec.seq e₄ (Exec.seq e₅
    (Exec.seq e₆ e₇))))), ?_, ?_, ?_, ?_, fun a ha => ?_⟩
  · rw [write_apply_same]
  · rw [write_apply_ne _ _ (by omega), hm₆, write_apply_ne _ _ (by omega), hm₅,
      write_apply_ne _ _ (by omega), hm₄, write_apply_ne _ _ (by omega), hm₃, write_apply_same]
  · rw [write_apply_ne _ _ (by omega), hm₆, write_apply_ne _ _ (by omega), hm₅,
      write_apply_ne _ _ (by omega), hm₄, write_apply_ne _ _ (by omega), hm₃,
      write_apply_ne _ _ (by omega), hm₂, write_apply_ne _ _ (by omega), hm₁, write_apply_same]
  · rw [write_apply_ne _ _ (by omega), hm₆, write_apply_ne _ _ (by omega), hm₅,
      write_apply_ne _ _ (by omega), hm₄, write_apply_same]
  · rw [write_apply_ne _ _ (by omega), hm₆, write_apply_ne _ _ (by omega), hm₅,
      write_apply_ne _ _ (by omega), hm₄, write_apply_ne _ _ (by omega), hm₃,
      write_apply_ne _ _ (by omega), hm₂, write_apply_ne _ _ (by omega), hm₁,
      write_apply_ne _ _ (by omega)]

/-- The last part of the prologue stores the addresses `b + j * K` of the arrays. -/
theorem exec_proPtrs {B V K b : ℕ} (r : ℕ) {m : ℕ → ℤ} (hm0 : m 0 = K) (hmb : m (V + 1) = b)
    (hB : b + r * K ≤ B) :
    ∃ m', Exec B (proPtrs V r) m r m' ∧ (∀ j, j ≤ r → m' (V + 1 + j) = ((b + j * K : ℕ) : ℤ)) ∧
      ∀ a, ¬(V + 2 ≤ a ∧ a < V + 2 + r) → m' a = m a := by
  induction r with
  | zero =>
    refine ⟨m, Exec.skip, fun j hj => ?_, fun a _ => rfl⟩
    have : j = 0 := Nat.le_zero.mp hj
    subst this
    rw [add_zero, hmb, zero_mul, add_zero]
  | succ r ih =>
    have hle : b + r * K ≤ b + (r + 1) * K := by
      rw [Nat.succ_mul]
      omega
    obtain ⟨m₁, e₁, hptr, hrest⟩ := ih (le_trans hle hB)
    have e₂ : Exec B (Code.op Op.add (V + 2 + r, false) (Sum.inr (V + 1 + r, false))
        (Sum.inr (0, false))) m₁ 1 (write m₁ (V + 2 + r) ((b + (r + 1) * K : ℕ) : ℤ)) :=
      Exec.op' (value_direct m₁ (V + 1 + r)) (value_direct m₁ 0) (address_direct m₁ _) rfl
        (by
          change m₁ (V + 1 + r) + m₁ 0 = _
          rw [hptr r le_rfl, hrest 0 (by omega), hm0]
          push_cast
          ring)
        (natAbs_natCast_le hB)
    refine ⟨_, Exec.seq e₁ e₂, fun j hj => ?_, fun a ha => ?_⟩
    · by_cases hjr : j = r + 1
      · subst hjr
        have : V + 1 + (r + 1) = V + 2 + r := by omega
        rw [this, write_apply_same]
      · rw [write_apply_ne _ _ (by omega), hptr j (by omega)]
    · rw [write_apply_ne _ _ (by omega), hrest a (by omega)]

/-- The prologue, started on the memory `n, L, x₀, …, x_{L-1}, 0, …` with all `xᵢ ≠ 0`, puts
`n` and `L` into the variables `0` and `1`, stores the addresses of the arrays, and copies
the numbers `xᵢ` to the array `0`. -/
theorem exec_prologue {B V R n L : ℕ} {m₀ : ℕ → ℤ} (hV : 3 ≤ V) (hR : 1 ≤ R)
    (h0 : m₀ 0 = n) (h1 : m₀ 1 = L) (hx : ∀ i, i < L → m₀ (2 + i) ≠ 0) (hz : m₀ (L + 2) = 0)
    (hm₀ : Bounded B m₀) (hB : L + V + R + 3 + R * ((L + 2) * (n + 2)) ≤ B) :
    ∃ m t, Exec B (prologue V R) m₀ t m ∧ t ≤ 5 * L + R + 11 ∧ m 1 = n ∧ m 2 = L ∧
      (∀ r, r < R → m (V + 1 + r) = ((L + V + R + 3 + r * ((L + 2) * (n + 2)) : ℕ) : ℤ)) ∧
      ∀ i, i < L → m (L + V + R + 3 + i) = m₀ (2 + i) := by
  have hK₁ : n + 2 ≤ (L + 2) * (n + 2) := Nat.le_mul_of_pos_left _ (by omega)
  have hK₂ : L + 2 ≤ (L + 2) * (n + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hK₃ : (L + 2) * (n + 2) ≤ R * ((L + 2) * (n + 2)) := Nat.le_mul_of_pos_left _ (by omega)
  have hK₄ : (R - 1) * ((L + 2) * (n + 2)) ≤ R * ((L + 2) * (n + 2)) :=
    Nat.mul_le_mul_right _ (by omega)
  obtain ⟨mA, eA, hA0, hA1, hAn, hArest⟩ := exec_proInit (B := B) (V := V) (R := R) h0 h1
    (by omega) (by omega)
  obtain ⟨mB, tB, eB, htB, hB0, hBcopy, hBrest⟩ := exec_proCopy (B := B) (V := V) (R := R) hV hx
    hz hm₀ (by omega) hA0 hA1 hArest
  obtain ⟨mC, eC, hC0, hC1, hC2, hCb, hCrest⟩ := exec_proFix (B := B) (V := V) (R := R) (n := n)
    hV hB0 (by rw [hBrest _ (by omega) (by omega) (by omega), hAn]) (by omega)
  obtain ⟨mD, eD, hDptr, hDrest⟩ := exec_proPtrs (B := B) (V := V) (R - 1) hC0 hCb (by omega)
  refine ⟨mD, 4 + (tB + (7 + (R - 1))), Exec.seq eA (Exec.seq eB (Exec.seq eC eD)), by omega,
    ?_, ?_, fun r hr => hDptr r (by omega), fun i hi => ?_⟩
  · rw [hDrest 1 (by omega), hC1]
  · rw [hDrest 2 (by omega), hC2]
  · rw [hDrest _ (by omega), hCrest _ (by omega), hBcopy i hi]

/-! ### The complete program -/

/-- **The complete program halts with the answer of its main part.**  Let the memory begin
with `n, L, x₀, …, x_{L-1}, 0` where all `xᵢ ≠ 0`, and let `main` be a statement with at most
`V ≥ 3` variables and `R ≥ 1` arrays that, from every state in which the variable `0` is `n`,
the variable `1` is `L` and the array `0` begins with `x₀, …, x_{L-1}`, runs within `T`
instructions to a state whose variable `2` satisfies `Q`, when every array has
`(L + 2) * (n + 2)` cells.  Then `program V R main` halts within `T + 5 * L + R + 16`
instructions, and the cell `0` satisfies `Q`. -/
theorem haltsIn_program {B V R n L T : ℕ} {m₀ : ℕ → ℤ} {main : Stmt} {Q : ℤ → Prop}
    (hV : 3 ≤ V) (hR : 1 ≤ R) (hwf : main.wf V R = true) (h0 : m₀ 0 = n) (h1 : m₀ 1 = L)
    (hx : ∀ i, i < L → m₀ (2 + i) ≠ 0) (hz : m₀ (L + 2) = 0) (hm₀ : Bounded B m₀)
    (hB : L + V + R + 3 + R * ((L + 2) * (n + 2)) ≤ B)
    (hmain : ∀ s : Store, s.var 0 = n → s.var 1 = L → (∀ i, i < L → s.arr 0 i = m₀ (2 + i)) →
      ∃ s' t, Run B (fun _ => (L + 2) * (n + 2)) main s t s' ∧ t ≤ T ∧ Q (s'.var 2)) :
    ∃ t m', HaltsWithin (program V R main) B m₀ t m' ∧ t ≤ T + 5 * L + R + 16 ∧ Q (m' 0) := by
  obtain ⟨m₁, t₁, e₁, ht₁, hn, hL, hptr, hcopy⟩ := exec_prologue hV hR h0 h1 hx hz hm₀ hB
  have hm₁ : Bounded B m₁ := e₁.bounded hm₀
  have hvalid := inputLayout_valid V R n L B hB
  have hrep : Rep (inputLayout V R n L)
      ⟨fun v => m₁ (v + 1), fun r i => m₁ (L + V + R + 3 + r * ((L + 2) * (n + 2)) + i)⟩ m₁ :=
    ⟨fun v _ => rfl, fun r hr => hptr r hr, fun r _ i _ => rfl⟩
  obtain ⟨s₂, t₂, hrun, ht₂, hQ⟩ := hmain
    ⟨fun v => m₁ (v + 1), fun r i => m₁ (L + V + R + 3 + r * ((L + 2) * (n + 2)) + i)⟩ hn hL
    (fun i hi => by
    change m₁ (L + V + R + 3 + 0 * ((L + 2) * (n + 2)) + i) = _
    rw [zero_mul, add_zero, hcopy i hi])
  obtain ⟨m₂, e₂, hrep₂⟩ := Run.exec hvalid hrun hwf m₁ hrep hm₁
  have hm₂ : Bounded B m₂ := e₂.bounded hm₁
  have hvar : m₂ 3 = s₂.var 2 := hrep₂.var 2 (by change 2 < V; omega)
  have e₃ : Exec B (Code.op Op.add (0, false) (Sum.inr (3, false)) (Sum.inl 0)) m₂ 1
      (write m₂ 0 (s₂.var 2)) :=
    Exec.op' (value_direct m₂ 3) rfl (address_direct m₂ 0) rfl
      (by change m₂ 3 + 0 = _; rw [add_zero, hvar]) (by rw [← hvar]; exact hm₂ 3)
  refine ⟨t₁ + (t₂ + 1) + 1, _, (Exec.seq e₁ (Exec.seq e₂ e₃)).haltsIn hm₀, by omega, ?_⟩
  rw [write_apply_same]
  exact hQ

/-- **The complete program on a list of numbers.**  Started on the memory that holds `n`, the
length of the list `w` and then the entries of `w`, none of which is zero, the program
`program V R main` halts with the answer of `main` in the cell `0`, if `main` runs from every
state in which the variable `0` is `n`, the variable `1` is the length of `w` and the array
`0` begins with the entries of `w`. -/
theorem haltsIn_program_of_list {B V R n T : ℕ} {w : List ℤ} {main : Stmt} {Q : ℤ → Prop}
    (hV : 3 ≤ V) (hR : 1 ≤ R) (hwf : main.wf V R = true) (hw : ∀ x ∈ w, x ≠ 0)
    (hwB : ∀ x ∈ w, x.natAbs ≤ B)
    (hB : w.length + V + R + 3 + R * ((w.length + 2) * (n + 2)) ≤ B)
    (hmain : ∀ s : Store, s.var 0 = n → s.var 1 = w.length →
      (∀ (i : ℕ) (hi : i < w.length), s.arr 0 i = w[i]) →
      ∃ s' t, Run B (fun _ => (w.length + 2) * (n + 2)) main s t s' ∧ t ≤ T ∧ Q (s'.var 2)) :
    ∃ t m', HaltsWithin (program V R main) B
        (fun a => ((n : ℤ) :: (w.length : ℤ) :: w).getD a 0) t m' ∧
      t ≤ T + 5 * w.length + R + 16 ∧ Q (m' 0) := by
  have hK₁ : n + 2 ≤ (w.length + 2) * (n + 2) := Nat.le_mul_of_pos_left _ (by omega)
  have hK₂ : (w.length + 2) * (n + 2) ≤ R * ((w.length + 2) * (n + 2)) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hcell : ∀ i, ((n : ℤ) :: (w.length : ℤ) :: w).getD (2 + i) 0 = w.getD i 0 := by
    intro i
    rw [add_comm 2 i]
    rfl
  refine haltsIn_program hV hR hwf rfl rfl (fun i hi => ?_) ?_ (fun a => ?_) hB
    (fun s h0 h1 h => hmain s h0 h1 fun i hi => ?_)
  · rw [hcell, List.getD_eq_getElem _ _ hi]
    exact hw _ (List.getElem_mem hi)
  · rw [add_comm, hcell, List.getD_eq_default _ _ le_rfl]
  · match a with
    | 0 => exact natAbs_natCast_le (by omega)
    | 1 => exact natAbs_natCast_le (by omega)
    | a + 2 =>
      rw [add_comm a 2, hcell]
      by_cases ha : a < w.length
      · rw [List.getD_eq_getElem _ _ ha]
        exact hwB _ (List.getElem_mem ha)
      · rw [List.getD_eq_default _ _ (not_lt.mp ha)]
        exact Nat.zero_le B
  · have := h i hi
    change s.arr 0 i = ((n : ℤ) :: (w.length : ℤ) :: w).getD (2 + i) 0 at this
    rw [this, hcell, List.getD_eq_getElem _ _ hi]

/-! ### One constant for all inputs -/

/-- The cells that the complete program needs are polynomially many: for `n ≥ 2` and `L ≥ 1`
their number is at most `(n + L) ^ (V + R + 4)`. -/
theorem cells_le_pow {V R n L : ℕ} (hn : 2 ≤ n) (hL : 1 ≤ L) :
    L + V + R + 3 + R * ((L + 2) * (n + 2)) ≤ (n + L) ^ (V + R + 4) := by
  have hx : 3 ≤ n + L := by omega
  have h₁ : L ≤ (n + L) ^ (V + R + 3) :=
    le_trans (by omega) (Nat.le_self_pow (by omega) (n + L))
  have h₂ : V + R + 3 ≤ (n + L) ^ (V + R + 3) :=
    le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left (by omega) _)
  have h₃ : R ≤ (n + L) ^ R :=
    le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left (by omega) _)
  have h₄ : (L + 2) * (n + 2) ≤ (n + L) ^ 3 := by
    have h₅ : n + 2 ≤ (n + L) * (n + L) := by nlinarith
    calc (L + 2) * (n + 2) ≤ (n + L) * ((n + L) * (n + L)) := Nat.mul_le_mul (by omega) h₅
      _ = (n + L) ^ 3 := by ring
  have h₆ : R * ((L + 2) * (n + 2)) ≤ (n + L) ^ (V + R + 3) :=
    calc R * ((L + 2) * (n + 2)) ≤ (n + L) ^ R * (n + L) ^ 3 := Nat.mul_le_mul h₃ h₄
      _ = (n + L) ^ (R + 3) := by rw [pow_add]
      _ ≤ (n + L) ^ (V + R + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  calc L + V + R + 3 + R * ((L + 2) * (n + 2)) ≤ 3 * (n + L) ^ (V + R + 3) := by omega
    _ ≤ (n + L) * (n + L) ^ (V + R + 3) := Nat.mul_le_mul_right _ hx
    _ = (n + L) ^ (V + R + 4) := by rw [← pow_succ']

/-- **One program and one constant for all inputs.**  Let `main` be a statement with at most
`V ≥ 3` variables and `R ≥ 1` arrays such that, for all `n ≥ 2` and all admissible non-empty
lists `w`, from every state in which the variable `0` is `n`, the variable `1` is the length
of `w` and the array `0` begins with `w`, the statement runs within `c * time n |w|`
instructions to a state whose variable `2` is `ans n w`, with arrays of `(|w| + 2) * (n + 2)`
cells and numbers bounded by any `B ≥ (n + |w|) ^ k`.  If `time n L ≥ L`, there is a constant
`C` such that the complete program, started on the memory `n, |w|, w, 0, …`, halts within
`C * time n |w|` instructions with `ans n w` in the cell `0`, and never stores a number
larger than `(n + |w|) ^ C`, provided the entries of `w` are not zero and at most `n` in
absolute value. -/
theorem exists_const_haltsIn_program {main : Stmt} {V R k c : ℕ} (hV : 3 ≤ V) (hR : 1 ≤ R)
    (hwf : main.wf V R = true) (ok : ℕ → List ℤ → Prop) (ans : ℕ → List ℤ → ℤ)
    (time : ℕ → ℕ → ℕ) (htime : ∀ n L, 2 ≤ n → 1 ≤ L → L ≤ time n L)
    (hmain : ∀ (n : ℕ) (w : List ℤ) (B : ℕ), 2 ≤ n → w ≠ [] → ok n w →
      (n + w.length) ^ k ≤ B → ∀ s : Store, s.var 0 = n → s.var 1 = w.length →
      (∀ (i : ℕ) (hi : i < w.length), s.arr 0 i = w[i]) →
      ∃ s' t, Run B (fun _ => (w.length + 2) * (n + 2)) main s t s' ∧
        t ≤ c * time n w.length ∧ s'.var 2 = ans n w) :
    ∃ C, ∀ (n : ℕ) (w : List ℤ), 2 ≤ n → w ≠ [] → ok n w → (∀ x ∈ w, x ≠ 0 ∧ x.natAbs ≤ n) →
      ∃ t m', HaltsWithin (program V R main) ((n + w.length) ^ C)
          (fun a => ((n : ℤ) :: (w.length : ℤ) :: w).getD a 0) t m' ∧
        t ≤ C * time n w.length ∧ m' 0 = ans n w := by
  refine ⟨k + (V + R + 4) + (c + R + 21), fun n w hn hw hok hletters => ?_⟩
  have hL : 1 ≤ w.length := List.length_pos_iff.mpr hw
  have hx : 0 < n + w.length := by omega
  have hT := htime n w.length hn hL
  have hpow : ∀ j, j ≤ k + (V + R + 4) + (c + R + 21) →
      (n + w.length) ^ j ≤ (n + w.length) ^ (k + (V + R + 4) + (c + R + 21)) :=
    fun j hj => Nat.pow_le_pow_right hx hj
  have hself : n + w.length ≤ (n + w.length) ^ (k + (V + R + 4) + (c + R + 21)) :=
    Nat.le_self_pow (by omega) _
  obtain ⟨t, m', hhalt, ht, hans⟩ := haltsIn_program_of_list (n := n) (T := c * time n w.length)
    (Q := fun v => v = ans n w) hV hR hwf (fun x hx => (hletters x hx).1)
    (fun x hx => le_trans (hletters x hx).2 (le_trans (by omega) hself))
    (le_trans (cells_le_pow hn hL) (hpow _ (by omega)))
    (fun s h0 h1 h => hmain n w _ hn hw hok (hpow k (by omega)) s h0 h1 h)
  refine ⟨t, m', hhalt, le_trans ht ?_, hans⟩
  have e : (k + (V + R + 4) + (c + R + 21)) * time n w.length =
      c * time n w.length + (k + (V + R + 4) + R + 21) * time n w.length := by ring
  rw [e]
  have h₁ : 5 * w.length + R + 16 ≤ (R + 21) * time n w.length := by
    have h₂ : (R + 21) * 1 ≤ (R + 21) * time n w.length :=
      Nat.mul_le_mul_left _ (le_trans hL hT)
    have h₃ : (R + 21) * time n w.length = R * time n w.length + 21 * time n w.length := by
      ring
    have h₄ : R * 1 ≤ R * time n w.length := Nat.mul_le_mul_left _ (le_trans hL hT)
    omega
  have h₅ : (R + 21) * time n w.length ≤ (k + (V + R + 4) + R + 21) * time n w.length :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- A running time of the shape
`L * (L * ((lg + 1) * (a * n + b) + c * n + d) + e * n + f) + g`, as two nested loops around
`lg + 1` rounds of linear cost give, is at most a constant times `L ^ 2 * n * lg`, when `L`,
`n` and `lg` are positive. -/
theorem nested_time_le {a b c d e f g n L lg : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L)
    (hlg : 1 ≤ lg) :
    L * (L * ((lg + 1) * (a * n + b) + c * n + d) + e * n + f) + g ≤
      (2 * (a + b) + c + d + e + f + g) * (L ^ 2 * n * lg) := by
  have hX : 1 ≤ L ^ 2 * n * lg := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hL) hn) hlg
  have h₁ : (lg + 1) * (a * n + b) ≤ 2 * (a + b) * (n * lg) := by
    have h₁₁ : a * n + b ≤ (a + b) * n := by nlinarith
    calc (lg + 1) * (a * n + b) ≤ (2 * lg) * ((a + b) * n) := Nat.mul_le_mul (by omega) h₁₁
      _ = 2 * (a + b) * (n * lg) := by ring
  have h₂ : c * n + d ≤ (c + d) * (n * lg) := by
    have h₂₁ : n ≤ n * lg := Nat.le_mul_of_pos_right _ hlg
    calc c * n + d ≤ (c + d) * n := by nlinarith
      _ ≤ (c + d) * (n * lg) := Nat.mul_le_mul_left _ h₂₁
  have h₃ : e * n + f ≤ (e + f) * (L * (n * lg)) := by
    have h₃₁ : n ≤ L * (n * lg) :=
      le_trans (Nat.le_mul_of_pos_right _ hlg) (Nat.le_mul_of_pos_left _ hL)
    calc e * n + f ≤ (e + f) * n := by nlinarith
      _ ≤ (e + f) * (L * (n * lg)) := Nat.mul_le_mul_left _ h₃₁
  have h₄ : g ≤ g * (L ^ 2 * n * lg) := Nat.le_mul_of_pos_right _ hX
  have hin : (lg + 1) * (a * n + b) + c * n + d ≤ (2 * (a + b) + c + d) * (n * lg) :=
    calc (lg + 1) * (a * n + b) + c * n + d = (lg + 1) * (a * n + b) + (c * n + d) := by ring
      _ ≤ 2 * (a + b) * (n * lg) + (c + d) * (n * lg) := Nat.add_le_add h₁ h₂
      _ = (2 * (a + b) + c + d) * (n * lg) := by ring
  have hmid : L * ((lg + 1) * (a * n + b) + c * n + d) + e * n + f ≤
      (2 * (a + b) + c + d + e + f) * (L * (n * lg)) :=
    calc L * ((lg + 1) * (a * n + b) + c * n + d) + e * n + f
        = L * ((lg + 1) * (a * n + b) + c * n + d) + (e * n + f) := by ring
      _ ≤ L * ((2 * (a + b) + c + d) * (n * lg)) + (e + f) * (L * (n * lg)) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hin) h₃
      _ = (2 * (a + b) + c + d + e + f) * (L * (n * lg)) := by ring
  calc L * (L * ((lg + 1) * (a * n + b) + c * n + d) + e * n + f) + g
      ≤ L * ((2 * (a + b) + c + d + e + f) * (L * (n * lg))) + g * (L ^ 2 * n * lg) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hmid) h₄
    _ = (2 * (a + b) + c + d + e + f + g) * (L ^ 2 * n * lg) := by ring

end RAM


end

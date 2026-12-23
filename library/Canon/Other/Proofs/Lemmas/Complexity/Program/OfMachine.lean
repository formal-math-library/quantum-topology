import Canon.Other.Proofs.Lemmas.Complexity.Program.Closure
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Machines as programs

Every function that a machine of Mathlib computes in polynomial time is computed by a structured
program at polynomial cost: a symbol that can occur on a stack is written as a block of bits, the
control state lies on a register of its own, and a loop that a clock drives makes the steps.

## Main results

* `Canon.Complexity.ProgramComputable.of_polyTimeComputable`.
* `Canon.Complexity.polyTimeComputable_iff_programComputable`.
-/

noncomputable section

namespace Canon.Complexity

open Turing StateTransition Function

namespace Program

variable {R : Type}

/-- A program without loops. -/
def LoopFree : Program R → Prop
  | .skip => True
  | .push _ _ => True
  | .seq p q => p.LoopFree ∧ q.LoopFree
  | .branch _ p q₀ q₁ => p.LoopFree ∧ q₀.LoopFree ∧ q₁.LoopFree
  | .loop _ _ _ => False

/-- A bound on the cost of a program without loops. -/
def size : Program R → ℕ
  | .skip => 1
  | .push _ _ => 1
  | .seq p q => p.size + q.size
  | .branch _ p q₀ q₁ => p.size + q₀.size + q₁.size + 1
  | .loop _ _ _ => 0

/-- Push a word, so that its first letter comes to lie on top. -/
def pushWord (r : R) : List Bool → Program R
  | [] => .skip
  | b :: w => .seq (pushWord r w) (.push r b)

/-- The block of bits that stands for a member of a list: as many `true` as its position and one
more, then `false`. -/
def block {α : Type} [DecidableEq α] (l : List α) (a : α) : List Bool :=
  true :: (List.replicate (l.idxOf a) true ++ [false])

/-- After the first bit of a block, read the rest and continue for the member that it stands
for. -/
def readRest (r : R) {α : Type} : List α → (α → Program R) → Program R
  | [], _ => .skip
  | a :: l, h => .branch r .skip (h a) (readRest r l h)

/-- Read a block, if there is one, and continue for what it stands for. -/
def readBlock (r : R) {α : Type} (l : List α) (h : Option α → Program R) : Program R :=
  .branch r (h none) .skip (readRest r l fun a => h (some a))

variable {α : Type}

/-- Words are pushed without loops. -/
theorem loopFree_pushWord (r : R) (w : List Bool) : (pushWord r w).LoopFree := by
  induction w with
  | nil => trivial
  | cons b w ih => exact ⟨ih, trivial⟩

/-- Reading the rest of a block needs no loop. -/
theorem loopFree_readRest (r : R) (l : List α) {h : α → Program R} (hh : ∀ a, (h a).LoopFree) :
    (readRest r l h).LoopFree := by
  induction l with
  | nil => trivial
  | cons a l ih => exact ⟨trivial, hh a, ih⟩

/-- Reading a block needs no loop. -/
theorem loopFree_readBlock (r : R) (l : List α) {h : Option α → Program R}
    (hh : ∀ a, (h a).LoopFree) : (readBlock r l h).LoopFree :=
  ⟨hh none, trivial, loopFree_readRest r l fun _ => hh _⟩

variable [DecidableEq R]

/-- A program without loops costs at most its size. -/
theorem Exec.le_size {p : Program R} {S T : R → List Bool} {t : ℕ} (h : Exec p S T t)
    (hp : p.LoopFree) : t ≤ p.size := by
  induction h with
  | skip S => simp [size]
  | push r b S => simp [size]
  | seq _ _ ih₁ ih₂ => exact Nat.add_le_add (ih₁ hp.1) (ih₂ hp.2)
  | branchNil _ _ ih => have := ih hp.1; simp only [size]; omega
  | @branchCons r p q₀ q₁ S T a c l _ _ ih =>
    cases c <;> simp only [select, cond, size] at ih ⊢
    · have := ih hp.2.1; omega
    · have := ih hp.2.2; omega
  | loopNil _ => exact absurd hp id
  | loopCons _ _ _ _ _ => exact absurd hp id

/-- The program `p` leads from `S` to `T`, at some cost. -/
def Leads (p : Program R) (S T : R → List Bool) : Prop :=
  ∃ n, Runs p S T n

/-- What a program without loops does, it does within its size. -/
theorem Leads.runs_size {p : Program R} {S T : R → List Bool} (h : Leads p S T)
    (hp : p.LoopFree) : Runs p S T p.size :=
  let ⟨_, t, _, e⟩ := h
  ⟨t, e.le_size hp, e⟩

/-- Leading is transitive along sequencing. -/
theorem Leads.seq {p q : Program R} {S T U : R → List Bool} :
    Leads p S T → Leads q T U → Leads (.seq p q) S U :=
  fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.seq h'⟩

/-- Pushing a word puts it on top. -/
theorem leads_pushWord (r : R) (w : List Bool) (S : R → List Bool) :
    Leads (pushWord r w) S (update S r (w ++ S r)) := by
  induction w with
  | nil => exact ⟨1, by simpa [pushWord] using runs_skip S⟩
  | cons b w ih =>
    refine ih.seq ⟨1, ?_⟩
    have := runs_push r b (update S r (w ++ S r))
    simpa using this

variable [DecidableEq α]

/-- The rest of a block is read as the member that it stands for. -/
theorem leads_readRest {r : R} {l : List α} {a : α} (ha : a ∈ l) {h : α → Program R}
    {S T : R → List Bool} {rest : List Bool}
    (hS : S r = List.replicate (l.idxOf a) true ++ false :: rest)
    (hT : Leads (h a) (update S r rest) T) : Leads (readRest r l h) S T := by
  induction l generalizing S with
  | nil => simp at ha
  | cons b l ih =>
    rcases eq_or_ne b a with rfl | hba
    · obtain ⟨n, hn⟩ := hT
      exact ⟨n + 1, runs_branch_cons (b := false) (l := rest) (by simpa using hS) hn⟩
    · rw [List.idxOf_cons_ne _ hba, List.replicate_succ, List.cons_append] at hS
      obtain ⟨n, hn⟩ := ih (S := update S r (List.replicate (l.idxOf a) true ++ false :: rest))
        ((List.mem_cons.1 ha).resolve_left (Ne.symm hba)) (update_self _ _ _)
        (by rwa [update_idem])
      exact ⟨n + 1, runs_branch_cons (b := true) hS hn⟩

/-- The top block of a register of blocks is read as what it stands for. -/
theorem leads_readBlock {r : R} {l : List α} {as : List α} (has : ∀ a ∈ as, a ∈ l)
    {h : Option α → Program R} {S T : R → List Bool} (hS : S r = as.flatMap (block l))
    (hT : Leads (h as.head?) (update S r (as.tail.flatMap (block l))) T) :
    Leads (readBlock r l h) S T := by
  cases as with
  | nil =>
    obtain ⟨n, hn⟩ := hT
    refine ⟨n + 1, runs_branch_nil (by simpa using hS) ?_⟩
    rwa [List.tail_nil, List.flatMap_nil,
      show update S r [] = S by funext k; rcases eq_or_ne k r with rfl | hk <;> simp_all] at hn
  | cons a as =>
    obtain ⟨n, hn⟩ := leads_readRest (r := r) (has a List.mem_cons_self)
      (h := fun a => h (some a))
      (S := update S r (List.replicate (l.idxOf a) true ++ false :: as.flatMap (block l)))
      (update_self _ _ _) (by simpa using hT)
    exact ⟨n + 1, runs_branch_cons (b := true) (by simpa [block] using hS) hn⟩

end Program

section simulate

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

open scoped Classical in
/-- The symbols that a statement can push on the stack `k`. -/
def pushSymbols [Fintype σ] (k : K) : TM2.Stmt Γ Λ σ → Finset (Γ k)
  | .push j f q =>
    (if h : j = k then Finset.univ.image (fun v => cast (congrArg Γ h) (f v)) else ∅) ∪
      pushSymbols k q
  | .peek _ _ q => pushSymbols k q
  | .pop _ _ q => pushSymbols k q
  | .load _ q => pushSymbols k q
  | .branch _ q₁ q₂ => pushSymbols k q₁ ∪ pushSymbols k q₂
  | .goto _ => ∅
  | .halt => ∅

variable {R : Type} (sym : ∀ k, List (Γ k)) (states : List (Option Λ × σ)) (ρ : K → R) (st : R)

open scoped Classical in
/-- The program for a statement in a given state: the register `ρ k` holds the blocks of the
stack `k`, and the new control state is written on `st`. -/
def stmtProgram : TM2.Stmt Γ Λ σ → σ → Program R
  | .push k f q, v => .seq (Program.pushWord (ρ k) (Program.block (sym k) (f v))) (stmtProgram q v)
  | .peek k f q, v => Program.readBlock (ρ k) (sym k) fun o =>
      .seq (Program.pushWord (ρ k) (o.elim [] (Program.block (sym k)))) (stmtProgram q (f v o))
  | .pop k f q, v => Program.readBlock (ρ k) (sym k) fun o => stmtProgram q (f v o)
  | .load a q, v => stmtProgram q (a v)
  | .branch f q₁ q₂, v => cond (f v) (stmtProgram q₁ v) (stmtProgram q₂ v)
  | .goto f, v => Program.pushWord st (Program.block states (some (f v), v))
  | .halt, v => Program.pushWord st (Program.block states (none, v))

open scoped Classical in
/-- The program for one step: read the control state and carry out its statement. -/
def stepProgram (M : Λ → TM2.Stmt Γ Λ σ) : Program R :=
  Program.readBlock st states fun o =>
    match o with
    | none => .skip
    | some (none, v) => Program.pushWord st (Program.block states (none, v))
    | some (some l, v) => stmtProgram sym states ρ st (M l) v

/-- The program for a statement has no loop. -/
theorem loopFree_stmtProgram (q : TM2.Stmt Γ Λ σ) (v : σ) :
    (stmtProgram sym states ρ st q v).LoopFree := by
  induction q generalizing v with
  | push k f q ih => exact ⟨Program.loopFree_pushWord _ _, ih v⟩
  | peek k f q ih =>
    exact Program.loopFree_readBlock _ _ fun o => ⟨Program.loopFree_pushWord _ _, ih _⟩
  | pop k f q ih => exact Program.loopFree_readBlock _ _ fun o => ih _
  | load a q ih => exact ih _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [stmtProgram]
    cases f v
    exacts [ih₂ v, ih₁ v]
  | goto f => exact Program.loopFree_pushWord _ _
  | halt => exact Program.loopFree_pushWord _ _

/-- The program for a step has no loop. -/
theorem loopFree_stepProgram (M : Λ → TM2.Stmt Γ Λ σ) :
    (stepProgram sym states ρ st M).LoopFree :=
  Program.loopFree_readBlock _ _ fun o => by
    rcases o with _ | ⟨_ | l, v⟩
    exacts [trivial, Program.loopFree_pushWord _ _, loopFree_stmtProgram _ _ _ _ _ _]

open scoped Classical in
/-- The registers that show the stacks `S` and the control state `s`, the others as in `T`. -/
def showRegisters [DecidableEq R] (T : R → List Bool) (S : ∀ k, List (Γ k))
    (s : List Bool) : R → List Bool :=
  update (extend ρ (fun k => (S k).flatMap (Program.block (sym k))) T) st s

variable {sym states ρ st} (hρ : Injective ρ) (hst : ∀ k, ρ k ≠ st) [DecidableEq R]

include hρ hst

/-- The registers of stacks can be read off. -/
theorem showRegisters_stack (T : R → List Bool) (S : ∀ k, List (Γ k)) (s : List Bool) (k : K) :
    open scoped Classical in
    showRegisters sym ρ st T S s (ρ k) = (S k).flatMap (Program.block (sym k)) := by
  classical
  simp [showRegisters, hρ.extend_apply, hst k]

/-- Changing a stack changes its register. -/
theorem update_showRegisters [DecidableEq K] (T : R → List Bool) (S : ∀ k, List (Γ k))
    (s : List Bool) (k : K) (l : List (Γ k)) :
    open scoped Classical in
    update (showRegisters sym ρ st T S s) (ρ k) (l.flatMap (Program.block (sym k))) =
      showRegisters sym ρ st T (update S k l) s := by
  classical
  funext x
  rcases eq_or_ne x st with rfl | hx
  · simp [showRegisters, Ne.symm (hst k)]
  by_cases hk : ∃ j, ρ j = x
  · obtain ⟨j, rfl⟩ := hk
    rcases eq_or_ne j k with rfl | hj
    · simp [showRegisters, hρ.extend_apply, hst j]
    · simp [showRegisters, hρ.extend_apply, hρ.ne hj, hj, hx]
  · have : x ≠ ρ k := fun e => hk ⟨k, e.symm⟩
    simp [showRegisters, this, hx, extend_apply' _ _ _ hk]

/-- The program for a statement does what the statement does, on stacks of known symbols, and
keeps the symbols known. -/
theorem leads_stmtProgram [DecidableEq K] [Fintype σ] (T : R → List Bool) (q : TM2.Stmt Γ Λ σ)
    (v : σ) (S : ∀ k, List (Γ k)) (hq : ∀ k, ∀ a ∈ pushSymbols k q, a ∈ sym k)
    (hS : ∀ k, ∀ a ∈ S k, a ∈ sym k) :
    open scoped Classical in
    Program.Leads (stmtProgram sym states ρ st q v) (showRegisters sym ρ st T S [])
        (showRegisters sym ρ st T (TM2.stepAux q v S).stk
          (Program.block states ((TM2.stepAux q v S).l, (TM2.stepAux q v S).var))) ∧
      ∀ k, ∀ a ∈ (TM2.stepAux q v S).stk k, a ∈ sym k := by
  classical
  induction q generalizing v S with
  | push k f q ih =>
    have hS' : ∀ j, ∀ a ∈ update S k (f v :: S k) j, a ∈ sym j := fun j a ha => by
      rcases eq_or_ne j k with rfl | hj
      · rw [update_self, List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact hq j _ (by simp [pushSymbols])
        · exact hS j a ha
      · rw [update_of_ne hj] at ha
        exact hS j a ha
    obtain ⟨h₁, h₂⟩ := ih v (update S k (f v :: S k))
      (fun j a ha => hq j a (by simp [pushSymbols, ha])) hS'
    refine ⟨Program.Leads.seq ?_ h₁, h₂⟩
    convert Program.leads_pushWord (ρ k) (Program.block (sym k) (f v))
      (showRegisters sym ρ st T S []) using 1
    rw [showRegisters_stack hρ hst, ← update_showRegisters hρ hst]
    simp
  | peek k f q ih =>
    obtain ⟨h₁, h₂⟩ := ih (f v (S k).head?) S (fun j a ha => hq j a
        (by simpa [pushSymbols] using ha))
      hS
    refine ⟨Program.leads_readBlock (as := S k) (hS k) (showRegisters_stack hρ hst ..) ?_, h₂⟩
    refine Program.Leads.seq ?_ h₁
    convert Program.leads_pushWord (ρ k) _ _ using 1
    rw [update_idem, update_self]
    cases hk : S k with
    | nil =>
      rw [show [] = (S k).flatMap (Program.block (sym k)) by simp [hk]] 
      conv_rhs => rw [← showRegisters_stack hρ hst T S [] k]
      simp [hk, showRegisters_stack hρ hst T S []]
    | cons a l =>
      simp only [List.head?_cons, Option.elim, List.tail_cons]
      rw [← List.flatMap_cons, ← hk, update_showRegisters hρ hst, update_eq_self]
  | pop k f q ih =>
    obtain ⟨h₁, h₂⟩ := ih (f v (S k).head?) (update S k (S k).tail)
      (fun j a ha => hq j a (by simpa [pushSymbols] using ha)) fun j a ha => by
        rcases eq_or_ne j k with rfl | hj
        · rw [update_self] at ha
          exact hS j a (List.mem_of_mem_tail ha)
        · rw [update_of_ne hj] at ha
          exact hS j a ha
    refine ⟨Program.leads_readBlock (as := S k) (hS k) (showRegisters_stack hρ hst ..) ?_, h₂⟩
    rw [update_showRegisters hρ hst]
    exact h₁
  | load a q ih => exact ih (a v) S (fun j x hx => hq j x (by simpa [pushSymbols] using hx)) hS
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [stmtProgram, TM2.stepAux]
    cases f v
    · exact ih₂ v S (fun j x hx => hq j x (by simp [pushSymbols, hx])) hS
    · exact ih₁ v S (fun j x hx => hq j x (by simp [pushSymbols, hx])) hS
  | goto f =>
    refine ⟨?_, hS⟩
    convert Program.leads_pushWord st (Program.block states (some (f v), v))
      (showRegisters sym ρ st T S []) using 1
    · rw [stmtProgram]
    · simp [showRegisters]
  | halt =>
    refine ⟨?_, hS⟩
    convert Program.leads_pushWord st (Program.block states (none, v))
      (showRegisters sym ρ st T S []) using 1
    · rw [stmtProgram]
    · simp [showRegisters]

/-- The program for a step makes one step, and nothing once the machine has halted. -/
theorem leads_stepProgram [DecidableEq K] [Fintype σ] (hstates : ∀ s, s ∈ states)
    (T : R → List Bool) (M : Λ → TM2.Stmt Γ Λ σ)
    (hM : ∀ l k, ∀ a ∈ pushSymbols k (M l), a ∈ sym k) (c : TM2.Cfg Γ Λ σ)
    (hc : ∀ k, ∀ a ∈ c.stk k, a ∈ sym k) :
    open scoped Classical in
    Program.Leads (stepProgram sym states ρ st M)
        (showRegisters sym ρ st T c.stk (Program.block states (c.l, c.var)))
        (showRegisters sym ρ st T ((TM2.step M c).getD c).stk
          (Program.block states (((TM2.step M c).getD c).l, ((TM2.step M c).getD c).var))) ∧
      ∀ k, ∀ a ∈ ((TM2.step M c).getD c).stk k, a ∈ sym k := by
  classical
  obtain ⟨l, v, S⟩ := c
  have h₀ : update (showRegisters sym ρ st T S (Program.block states (l, v))) st [] =
      showRegisters sym ρ st T S [] := by simp [showRegisters]
  cases l with
  | none =>
    refine ⟨Program.leads_readBlock (as := [((none : Option Λ), v)]) (fun a _ => hstates a)
      (by simp [showRegisters]) ?_, hc⟩
    simp only [List.head?_cons, List.tail_cons, List.flatMap_nil, h₀]
    convert Program.leads_pushWord st (Program.block states (none, v))
      (showRegisters sym ρ st T S []) using 1
    simp [showRegisters]
  | some l =>
    obtain ⟨h₁, h₂⟩ := leads_stmtProgram hρ hst T (M l) v S (hM l) hc
    refine ⟨Program.leads_readBlock (as := [(some l, v)]) (fun a _ => hstates a)
      (by simp [showRegisters]) ?_, h₂⟩
    simp only [List.head?_cons, List.tail_cons, List.flatMap_nil, h₀]
    exact h₁

/-- A register that holds neither a stack nor the control state is changed in the rest. -/
theorem update_showRegisters_other (T : R → List Bool) (S : ∀ k, List (Γ k)) (s w : List Bool)
    {r : R} (hr : ∀ k, ρ k ≠ r) (hr' : r ≠ st) :
    update (showRegisters sym ρ st T S s) r w = showRegisters sym ρ st (update T r w) S s := by
  classical
  funext x
  rcases eq_or_ne x st with rfl | hx
  · simp [showRegisters, hr'.symm]
  by_cases hk : ∃ j, ρ j = x
  · obtain ⟨j, rfl⟩ := hk
    simp [showRegisters, hρ.extend_apply, hst j, hr j]
  · rcases eq_or_ne x r with rfl | hxr
    · simp [showRegisters, hx, extend_apply' _ _ _ hk]
    · simp [showRegisters, hx, hxr, extend_apply' _ _ _ hk]

omit hρ hst in
/-- A register that holds neither a stack nor the control state is read in the rest. -/
theorem showRegisters_other (T : R → List Bool) (S : ∀ k, List (Γ k)) (s : List Bool)
    {r : R} (hr : ∀ k, ρ k ≠ r) (hr' : r ≠ st) : showRegisters sym ρ st T S s r = T r := by
  classical
  have hk : ¬∃ j, ρ j = r := fun ⟨j, hj⟩ => hr j hj
  simp [showRegisters, hr', extend_apply' _ _ _ hk]

end simulate

section clock

open Program

/-- A program that computes a word of the length squared. -/
theorem ProgramComputable.square :
    ProgramComputable fun y => (List.replicate y.length y).flatten := by
  let io : Fin 4 := 0
  let a : Fin 4 := 1
  let t : Fin 4 := 2
  let u : Fin 4 := 3
  let body : Program (Fin 4) := .seq (move io t) (moveTwo t io u)
  refine ⟨Fin 4, inferInstance, inferInstance,
    .seq (.seq (move io t) (moveTwo t a io)) (.seq (.loop a body body)
      (.seq (clear io) (.seq (move u t) (move t io)))), io,
    Polynomial.C 20 * (Polynomial.X + 1) ^ 2, fun y => ?_⟩
  let w : ℕ → List Bool := fun m => (List.replicate m y).flatten
  let I : List Bool → Fin 4 → List Bool := fun l => ![y, l, [], w (y.length - l.length)]
  have h₁ : Runs (.seq (move io t) (moveTwo t a io)) (single io y) (I y)
      (5 * y.length + 2) := by
    have h := runs_copy (a := a) (o := io) (t := t) ⟨by decide, by decide, by decide⟩ y
    refine runs_congr h fun k => ?_
    fin_cases k <;> simp [fill, I, io, a, t, w]
  have h₂ : Runs (.loop a body body) (I y) (I []) (y.length * (5 * y.length + 2 + 1) + 1) := by
    refine runs_loop _ I (fun l => rfl) y fun b l' hs => ?_
    have hsel : select body body b = body := by cases b <;> rfl
    rw [hsel]
    have hl : l'.length + 1 ≤ y.length := hs.length_le
    have h₃ := runs_move (r := io) (s := t) (by decide) (update (I (b :: l')) a l')
    have h₄ := runs_moveTwo (r := t) (s := io) (s' := u) (by decide) (by decide) (by decide)
      (update (update (update (I (b :: l')) a l') io []) t
        ((update (I (b :: l')) a l' io).reverse ++ update (I (b :: l')) a l' t))
    have e : y.length - l'.length = y.length - (b :: l').length + 1 := by simp; omega
    refine (runs_congr (h₃.seq h₄) fun k => ?_).mono ?_
    · fin_cases k <;>
        simp [I, w, io, a, t, u, List.replicate_succ, e]
    · simp [I, io, a, t]
      omega
  have h₅ : Runs (.seq (clear io) (.seq (move u t) (move t io))) (I [])
      (single io (w y.length)) (2 * y.length + 1 + ((w y.length).length * 2 + 1 +
        ((w y.length).length * 2 + 1))) := by
    have h₆ := runs_clear io (I [])
    have h₇ := runs_move (r := u) (s := t) (by decide) (update (I []) io [])
    have h₈ := runs_move (r := t) (s := io) (by decide)
      (update (update (update (I []) io []) u []) t
        ((update (I []) io [] u).reverse ++ update (I []) io [] t))
    refine (runs_congr (h₆.seq (h₇.seq h₈)) fun k => ?_).mono ?_
    · fin_cases k <;> simp [single, I, w, io, t, u]
    · simp [I, io, t, u]
      omega
  refine (h₁.seq (h₂.seq h₅)).mono ?_
  have hw : (w y.length).length = y.length * y.length := by simp [w]
  simp only [hw, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  nlinarith

/-- Some computed word is at least as long as a polynomial in the length of the input. -/
theorem ProgramComputable.exists_length_ge (p : Polynomial ℕ) :
    ∃ g, ProgramComputable g ∧ ∀ x, p.eval x.length ≤ (g x).length := by
  induction p using Polynomial.induction_on with
  | C c => exact ⟨_, .const (List.replicate c true), fun x => by simp⟩
  | add p q hp hq =>
    obtain ⟨g, hg, hg'⟩ := hp
    obtain ⟨h, hh, hh'⟩ := hq
    exact ⟨_, hg.append hh, fun x => by simpa using Nat.add_le_add (hg' x) (hh' x)⟩
  | monomial n c ih =>
    obtain ⟨g, hg, hg'⟩ := ih
    refine ⟨_, square.comp (hg.append .id), fun x => ?_⟩
    have := hg' x
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X] at this ⊢
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate, List.length_append,
      smul_eq_mul]
    rw [pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul (by omega) (by omega)

end clock

section main

open Program

variable {R α : Type} [DecidableEq R] [DecidableEq α]

/-- A loop over blocks, from a description of the registers when some are still to be read. -/
theorem runs_loopBlocks {r : R} {l : List α} {h : α → Program R} (hh : ∀ a, (h a).LoopFree)
    (I : List α → R → List Bool) (hI : ∀ as, I as r = as.flatMap (block l)) :
    ∀ as : List α, (∀ a ∈ as, a ∈ l) →
      (∀ a as', a :: as' <:+ as →
        Leads (h a) (update (I (a :: as')) r (as'.flatMap (block l))) (I as')) →
      Runs (.loop r .skip (readRest r l h)) (I as) (I [])
        (as.length * ((readRest r l h).size + 1) + 1)
  | [], _, _ => ⟨1, by simp, .loopNil (by simp [hI])⟩
  | a :: as, hl, hstep => by
    have hr : I (a :: as) r =
        true :: (List.replicate (l.idxOf a) true ++ false :: as.flatMap (block l)) := by
      simp [hI, block]
    have hn := leads_readRest (r := r) (hl a List.mem_cons_self)
      (S := update (I (a :: as)) r
        (List.replicate (l.idxOf a) true ++ false :: as.flatMap (block l)))
      (update_self _ _ _) (by
        rw [update_idem]
        exact hstep a as (List.suffix_refl _))
    obtain ⟨t, ht, e⟩ := hn.runs_size (loopFree_readRest r l hh)
    obtain ⟨t', ht', e'⟩ := runs_loopBlocks hh I hI as
      (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      (fun x as' hs => hstep x as' (hs.trans (List.suffix_cons a as)))
    refine ⟨t + t' + 1, ?_, .loopCons (q₀ := .skip) hr e e'⟩
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- The registers of a list are emptied. -/
def clearAll {R : Type} : List R → Program R
  | [] => .skip
  | r :: rs => .seq (clear r) (clearAll rs)

/-- Emptying a list of registers costs what they hold. -/
theorem runs_clearAll (B : ℕ) : ∀ (rs : List R) (S : R → List Bool),
    (∀ r, (S r).length ≤ B) → ∃ T, Runs (clearAll rs) S T (rs.length * (2 * B + 1) + 1) ∧
      (∀ r ∈ rs, T r = []) ∧ ∀ r, r ∉ rs → T r = S r
  | [], S, _ => ⟨S, (runs_skip S).mono (by simp), by simp, fun _ _ => rfl⟩
  | r :: rs, S, hB => by
    obtain ⟨T, h, h₁, h₂⟩ := runs_clearAll B rs (update S r []) fun i => by
      rcases eq_or_ne i r with rfl | hi
      · simp
      · simpa [hi] using hB i
    refine ⟨T, ((runs_clear r S).seq h).mono ?_, fun i hi => ?_, fun i hi => ?_⟩
    · have := hB r
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · by_cases hi' : i ∈ rs
      · exact h₁ i hi'
      · obtain rfl := (List.mem_cons.1 hi).resolve_right hi'
        simp [h₂ i hi']
    · simp only [List.mem_cons, not_or] at hi
      simp [h₂ i hi.2, hi.1]

/-- A run that halts stays at its end. -/
theorem iterate_getD_of_halts {τ : Type*} {f : τ → Option τ} {b : τ} (hb : f b = none) :
    ∀ {n : ℕ} {a : τ}, (flip bind f)^[n] (some a) = some b →
      ∀ N, n ≤ N → (fun x => (f x).getD x)^[N] a = b := by
  intro n
  induction n with
  | zero =>
    intro a h N _
    obtain rfl : a = b := by simpa using h
    exact Function.iterate_fixed (by simp [hb]) N
  | succ n ih =>
    intro a h N hN
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ N)
    rw [Function.iterate_succ_apply] at h ⊢
    cases hfa : f a with
    | none =>
      rw [flip_bind_some, hfa, iterate_bind_none] at h
      exact absurd h (by simp)
    | some a' =>
      rw [flip_bind_some, hfa] at h
      simpa using ih h N (by omega)

/-- For a machine and a polynomial there is a function that a program computes at polynomial cost
and that agrees with the machine wherever this halts within the polynomial. -/
theorem ProgramComputable.exists_of_machine (M : TM2ComputableAux Bool Bool)
    (time : Polynomial ℕ) :
    ∃ F, ProgramComputable F ∧ ∀ x y, Nonempty (TM2OutputsInTime M.tm
      (x.map M.inputAlphabet.invFun) (some (y.map M.outputAlphabet.invFun))
      (time.eval x.length)) → F x = y := by
  classical
  obtain ⟨tm, eIn, eOut⟩ := M
  let _ := tm.kFin
  let _ := tm.ΛFin
  let _ := tm.σFin
  let sym : ∀ k, List (tm.Γ k) := fun k =>
    ((Finset.univ : Finset tm.Λ).biUnion fun l => pushSymbols k (tm.m l)).toList ++
      (if h : k = tm.k₀ then [true, false].map (fun b => cast (congrArg tm.Γ h.symm) (eIn.symm b))
        else []) ++
      (if h : k = tm.k₁ then [true, false].map (fun b => cast (congrArg tm.Γ h.symm) (eOut.symm b))
        else [])
  have hsym : ∀ l k, ∀ a ∈ pushSymbols k (tm.m l), a ∈ sym k := fun l k a ha => by
    simp only [sym, List.mem_append, Finset.mem_toList, Finset.mem_biUnion]
    exact Or.inl (Or.inl ⟨l, Finset.mem_univ l, ha⟩)
  have hsymIn : ∀ b, eIn.symm b ∈ sym tm.k₀ := fun b => by cases b <;> simp [sym]
  have hsymOut : ∀ b, eOut.symm b ∈ sym tm.k₁ := fun b => by cases b <;> simp [sym]
  let states : List (Option tm.Λ × tm.σ) := Finset.univ.toList
  have hstates : ∀ s, s ∈ states := fun s => Finset.mem_toList.2 (Finset.mem_univ s)
  obtain ⟨g, hg, hgT⟩ := ProgramComputable.exists_length_ge time
  let _ := tm.Γk₀Fin
  obtain ⟨m, hm⟩ := hg.exists_length_le
  obtain ⟨Rc, _, _, pc, rc, dc, hpc⟩ := hg
  let c₁ : ℕ := Finset.univ.sup fun l => pushes (tm.m l)
  let ρ : tm.K → tm.K ⊕ Rc ⊕ Bool := .inl
  let io : tm.K ⊕ Rc ⊕ Bool := .inr (.inl rc)
  let tmp : tm.K ⊕ Rc ⊕ Bool := .inr (.inr true)
  let st : tm.K ⊕ Rc ⊕ Bool := .inr (.inr false)
  have hρ : Injective ρ := Sum.inl_injective
  have hst : ∀ k, ρ k ≠ st := fun k => by simp [ρ, st]
  have hio : ∀ k, ρ k ≠ io := fun k => by simp [ρ, io]
  have htmp : ∀ k, ρ k ≠ tmp := fun k => by simp [ρ, tmp]
  have hne : io ≠ tmp := by simp [io, tmp]
  have hne' : io ≠ st := by simp [io, st]
  have hne'' : tmp ≠ st := by simp [tmp, st]
  let load : Bool → Program (tm.K ⊕ Rc ⊕ Bool) := fun b =>
    .seq (.push io b) (pushWord (ρ tm.k₀) (block (sym tm.k₀) (eIn.symm b)))
  let s₀ : List Bool := block states (some tm.main, tm.initialState)
  let stepP : Program (tm.K ⊕ Rc ⊕ Bool) := stepProgram sym states ρ st tm.m
  let emit : tm.Γ tm.k₁ → Program (tm.K ⊕ Rc ⊕ Bool) := fun a => .push tmp (eOut a)
  let C₀ : ℕ := (load false).size + (load true).size
  let C₂ : ℕ := (readRest (ρ tm.k₁) (sym tm.k₁) emit).size
  let allStacks : List (tm.K ⊕ Rc ⊕ Bool) := (Finset.univ : Finset tm.K).toList.map ρ
  -- the width of a block, on a stack or for a state
  let L : ℕ := (Finset.univ.sup fun k => (sym k).length) + states.length + 2
  have hblock : ∀ (k : tm.K) (a : tm.Γ k), (block (sym k) a).length ≤ L := fun k a => by
    have h₁ := Finset.le_sup (f := fun k => (sym k).length) (Finset.mem_univ k)
    have h₂ := List.idxOf_le_length (a := a) (l := sym k)
    simp [block, L]
    omega
  have hblock' : ∀ a, (block states a).length ≤ L := fun a => by
    have h₂ : (block states a).length ≤ states.length + 2 := by
      simp [block]
      unfold List.idxOf; exact List.findIdx_le_length
    exact h₂.trans (by simp [L])
  let run : tm.Cfg → tm.Cfg := fun c => (TM2.step tm.m c).getD c
  let cEndOf : List Bool → tm.Cfg := fun x =>
    run^[(g x).length] (initList tm (x.map eIn.invFun))
  refine ⟨fun x => ((cEndOf x).stk tm.k₁).map eOut, ?_, fun x y hy => ?_⟩
  swap
  · obtain ⟨⟨⟨steps, hev⟩, hsteps⟩⟩ := hy
    have := iterate_getD_of_halts (f := TM2.step tm.m) (b := haltList tm (y.map eOut.invFun))
      rfl hev (g x).length (hsteps.trans (hgT x))
    change ((cEndOf x).stk tm.k₁).map eOut = y
    rw [show cEndOf x = haltList tm (y.map eOut.invFun) from this]
    simp [haltList, Function.comp_def]
  refine ⟨tm.K ⊕ Rc ⊕ Bool, inferInstance, inferInstance,
    .seq (move io tmp) (.seq (.loop tmp (load false) (load true)) (.seq (pushWord st s₀)
      (.seq (pc.rename (.inr ∘ .inl)) (.seq (.loop io stepP stepP)
        (.seq (clear st) (.seq (.loop (ρ tm.k₁) .skip (readRest (ρ tm.k₁) (sym tm.k₁) emit))
          (.seq (clearAll allStacks) (move tmp io)))))))), io,
    Polynomial.C (C₀ + C₂ + stepP.size + (pushWord st s₀).size + 16 + 2 * L +
        2 * (allStacks.length * (2 * L + 1))) *
      ((Polynomial.X + Polynomial.C c₁ * m + m + dc + 1) ^ 2), fun x => ?_⟩
  -- the machine
  let c₀ : tm.Cfg := initList tm (x.map eIn.invFun)
  let cEnd : tm.Cfg := cEndOf x
  let out : List Bool := (cEnd.stk tm.k₁).map eOut
  have hlens : ∀ N k, ((run^[N] c₀).stk k).length ≤ x.length + c₁ * N := by
    intro N
    induction N with
    | zero =>
      intro k
      rcases eq_or_ne k tm.k₀ with rfl | hk
      · simp only [Function.iterate_zero_apply]
        simp [c₀, initList]
      · simp only [Function.iterate_zero_apply]
        simp [c₀, initList, hk]
    | succ N ih =>
      intro k
      rw [Function.iterate_succ_apply', Nat.mul_succ]
      have h := ih k
      generalize run^[N] c₀ = c at h ⊢
      obtain ⟨_ | l, v, S⟩ := c
      · exact le_trans h (by omega)
      · have h₂ := length_stk_stepAux_le (tm.m l) v S k
        have h₃ : pushes (tm.m l) ≤ c₁ :=
          Finset.le_sup (f := fun l => pushes (tm.m l)) (Finset.mem_univ l)
        change ((TM2.stepAux (tm.m l) v S).stk k).length ≤ _
        change (S k).length ≤ _ at h
        omega
  have hstk₀ : ∀ k, ∀ a ∈ c₀.stk k, a ∈ sym k := fun k a ha => by
    rcases eq_or_ne k tm.k₀ with rfl | hk
    · simp [c₀, initList] at ha
      rcases ha with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [hsymIn false, hsymIn true]
    · simp [c₀, initList, hk] at ha
  have hinv : ∀ N, ∀ k, ∀ a ∈ (run^[N] c₀).stk k, a ∈ sym k := by
    intro N
    induction N with
    | zero => exact hstk₀
    | succ N ih =>
      rw [Function.iterate_succ_apply']
      exact (leads_stepProgram hρ hst hstates (fun _ => []) tm.m hsym _ ih).2
  -- the registers
  let base : List Bool → List Bool → tm.K ⊕ Rc ⊕ Bool → List Bool :=
    fun u v => update (single io u) tmp v
  let present : List Bool → tm.Cfg → tm.K ⊕ Rc ⊕ Bool → List Bool := fun u c =>
    showRegisters sym ρ st (base u []) c.stk (block states (c.l, c.var))
  let empties : ∀ k, List (tm.Γ k) := fun _ => []
  let loaded : List Bool → tm.K ⊕ Rc ⊕ Bool → List Bool := fun l =>
    showRegisters sym ρ st (base (x.drop l.length) l)
      (update empties tm.k₀ ((x.drop l.length).map eIn.invFun)) []
  have hsingle : ∀ u, single io u = showRegisters sym ρ st (base u []) empties [] := fun u => by
    funext r
    rcases r with k | r | b
    · simp [showRegisters, single, base, empties, io, st, ρ, Sum.inl_injective.extend_apply]
    · rw [showRegisters_other _ _ _ (by simp [ρ]) (by simp [st])]
      simp [single, base, tmp]
    · cases b
      · simp [showRegisters, single, io, st]
      · rw [showRegisters_other _ _ _ (by simp [ρ]) (by simp [st])]
        simp [single, base, io, tmp]
  have h₁ : Runs (move io tmp) (single io x) (loaded x.reverse) (x.length * 2 + 1) := by
    have := runs_move hne (single io x)
    have e : update (update (single io x) io []) tmp ((single io x io).reverse ++ single io x tmp) =
        loaded x.reverse := by
      have hio' : single io x io = x := by simp [single]
      have htmp' : single io x tmp = [] := by simp [single, hne.symm]
      rw [hio', htmp', List.append_nil, hsingle, update_showRegisters_other hρ hst _ _ _ _ hio hne',
        update_showRegisters_other hρ hst _ _ _ _ htmp hne'']
      simp only [loaded, List.length_reverse, List.drop_length, List.map_nil]
      simp [base, single, empties, update_comm hne]
      congr 1
      funext r
      rcases eq_or_ne r io with rfl | hr <;> simp [*]
    rw [e] at this
    simpa [single] using this
  have h₂ : Runs (.loop tmp (load false) (load true)) (loaded x.reverse) (loaded [])
      (x.reverse.length * (C₀ + 1) + 1) := by
    refine runs_loop C₀ loaded
      (fun l => by simp [loaded, showRegisters_other _ _ _ htmp hne'', base])
      x.reverse fun b l' hs => ?_
    obtain ⟨u, hu⟩ := hs
    have hx : x = l'.reverse ++ b :: u.reverse := by
      have := congrArg List.reverse hu
      simpa using this.symm
    have hdrop : x.drop l'.length = b :: x.drop (b :: l').length := by
      rw [hx, List.drop_left' (by simp), List.length_cons, ← List.drop_drop,
        List.drop_left' (by simp)]
      simp
    have hsel : select (load false) (load true) b = load b := by cases b <;> rfl
    rw [hsel]
    have hfree : (load b).LoopFree := ⟨trivial, loopFree_pushWord _ _⟩
    have hn : Leads (load b) (update (loaded (b :: l')) tmp l') (loaded l') := by
      refine Leads.seq ⟨1, runs_push io b _⟩ ?_
      convert leads_pushWord (ρ tm.k₀) (block (sym tm.k₀) (eIn.symm b)) _ using 1
      have e₁ : update (loaded (b :: l')) tmp l' = showRegisters sym ρ st
          (base (x.drop (b :: l').length) l')
          (update empties tm.k₀ ((x.drop (b :: l').length).map eIn.invFun)) [] := by
        simp [loaded, update_showRegisters_other hρ hst _ _ _ _ htmp hne'', base]
      rw [e₁, update_showRegisters_other hρ hst _ _ _ _ hio hne',
        showRegisters_other _ _ _ hio hne', showRegisters_stack hρ hst, update_self,
        ← List.flatMap_cons, update_showRegisters hρ hst, update_idem]
      simp only [loaded, hdrop, List.map_cons]
      congr 1
      simp [base, single, update_comm hne]
    exact (hn.runs_size hfree).mono (by cases b <;> simp [C₀])
  have h₃ : Runs (pushWord st s₀) (loaded []) (present x c₀) (pushWord st s₀).size := by
    refine Leads.runs_size ?_ (loopFree_pushWord _ _)
    convert leads_pushWord st s₀ (loaded []) using 1
    have : c₀.stk = update empties tm.k₀ (x.map eIn.invFun) := by
      funext k
      rcases eq_or_ne k tm.k₀ with rfl | hk
      · simp [c₀, initList]
      · simp [c₀, initList, hk, empties]
    simp only [present, this, loaded, List.length_nil, List.drop_zero]
    simp [showRegisters, s₀, c₀, initList]
  have h₄ : Runs (pc.rename (.inr ∘ .inl)) (present x c₀) (present (g x) c₀)
      (dc.eval x.length) := by
    have := (hpc x).call (ρ := (.inr ∘ .inl : Rc → tm.K ⊕ Rc ⊕ Bool))
      (Sum.inr_injective.comp Sum.inl_injective) (T := present x c₀)
      (by simp [present, showRegisters_other _ _ _ hio hne', base, hne, io, single, tmp])
      fun r hr => by
        simp only [present, comp_apply]
        rw [showRegisters_other _ _ _ (by simp [ρ]) (by simp [st])]
        simp [base, single, io, tmp, hr]
    erw [update_showRegisters_other hρ hst _ _ _ _ hio hne'] at this
    simpa [present, base, single, update_comm hne] using this
  have h₅ : Runs (.loop io stepP stepP) (present (g x) c₀) (present [] cEnd)
      ((g x).length * (stepP.size + 1) + 1) := by
    have := runs_loop (r := io) (q₀ := stepP) (q₁ := stepP) stepP.size
      (fun l => present l (run^[(g x).length - l.length] c₀))
      (fun l => by simp [present, showRegisters_other _ _ _ hio hne', base, hne, single])
      (g x) ?_
    · simpa [cEnd, cEndOf, c₀] using this
    · intro b l' hs
      have hl : l'.length + 1 ≤ (g x).length := hs.length_le
      obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hl
      have e₁ : (g x).length - (b :: l').length = i := by simp; omega
      have e₂ : (g x).length - l'.length = i + 1 := by omega
      have hsel : select stepP stepP b = stepP := by cases b <;> rfl
      obtain ⟨hn, -⟩ :=
        leads_stepProgram hρ hst hstates (base l' []) tm.m hsym (run^[i] c₀) (hinv i)
      rw [hsel, e₁, e₂, iterate_succ_apply']
      refine Leads.runs_size ?_ (loopFree_stepProgram _ _ _ _ _)
      convert hn using 1
      simp [present, update_showRegisters_other hρ hst _ _ _ _ hio hne', base, single,
        update_comm hne]
  let shown : List (tm.Γ tm.k₁) → tm.K ⊕ Rc ⊕ Bool → List Bool := fun as =>
    showRegisters sym ρ st
      (base [] ((out.take (out.length - as.length)).reverse)) (update cEnd.stk tm.k₁ as) []
  have h₆ : Runs (clear st) (present [] cEnd) (shown (cEnd.stk tm.k₁)) (L * 2 + 1) := by
    have := runs_clear st (present [] cEnd)
    have hs : present [] cEnd st = block states (cEnd.l, cEnd.var) := by
      simp [present, showRegisters]
    rw [hs] at this
    refine (runs_congr this fun k => ?_).mono
      (by have := hblock' (cEnd.l, cEnd.var); omega)
    simp [present, shown, showRegisters, out]
  have hemit : ∀ a, (emit a).LoopFree := fun a => trivial
  have h₇ : Runs (.loop (ρ tm.k₁) .skip (readRest (ρ tm.k₁) (sym tm.k₁) emit))
      (shown (cEnd.stk tm.k₁)) (shown []) (out.length * (C₂ + 1) + 1) := by
    have := runs_loopBlocks (r := ρ tm.k₁) (l := sym tm.k₁) hemit shown (fun as => by
      simp [shown, showRegisters_stack hρ hst]) (cEnd.stk tm.k₁)
      (fun a _ => by simpa using hsymOut (eOut a)) fun a as' hs => ?_
    · simpa [out] using this
    obtain ⟨u, hu⟩ := hs
    refine ⟨1, runs_congr (runs_push tmp (eOut a) _) fun r => ?_⟩
    have hfx : out = u.map eOut ++ eOut a :: as'.map eOut := by
      have := congrArg (List.map eOut) hu
      simpa [out] using this.symm
    have e₁ : out.take (out.length - (a :: as').length) = u.map eOut := by
      rw [hfx, List.take_left' (by simp)]
    have e₂ : out.take (out.length - as'.length) = u.map eOut ++ [eOut a] := by
      rw [show out = (u.map eOut ++ [eOut a]) ++ as'.map eOut by simp [hfx],
        List.take_left' (by simp; omega)]
    refine congrFun ?_ r
    simp only [shown, update_showRegisters hρ hst, update_idem, e₁, e₂,
      update_showRegisters_other hρ hst _ _ _ _ htmp hne'',
      showRegisters_other _ _ _ htmp hne'']
    simp [base]
  set B : ℕ := L * (x.length + c₁ * (g x).length) + out.length
  have hB : ∀ r, (shown [] r).length ≤ B := by
    intro r
    rcases r with k | j | b
    · simp only [shown]
      rw [showRegisters_stack hρ hst]
      have h₁ : (update cEnd.stk tm.k₁ [] k).length ≤ x.length + c₁ * (g x).length := by
        rcases eq_or_ne k tm.k₁ with rfl | hk
        · simp
        · simpa [hk, cEnd, cEndOf, c₀] using hlens (g x).length k
      have h₂ : ∀ l : List (tm.Γ k), (l.flatMap (block (sym k))).length ≤ L * l.length := by
        intro l
        induction l with
        | nil => simp
        | cons a l ih =>
          have := hblock k a
          simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_add,
            Nat.mul_one]
          omega
      exact ((h₂ _).trans (Nat.mul_le_mul_left _ h₁)).trans (Nat.le_add_right _ _)
    · simp only [shown]
      rw [showRegisters_other _ _ _ (by simp [ρ]) (by simp [st])]
      simp [base, single, tmp, io, Function.update_apply]
    · cases b
      · simp [shown, showRegisters, st]
      · simp [shown, showRegisters_other _ _ _ htmp hne'', base, tmp, B]
  obtain ⟨S, h₈, hS₁, hS₂⟩ := runs_clearAll B allStacks (shown []) hB
  have hS : S = update (fun _ => []) tmp out.reverse := by
    funext r
    rcases r with k | j | b
    · rw [hS₁ _ (List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ k)))]
      simp [tmp]
    · rw [hS₂ _ (by simp [allStacks, ρ])]
      simp only [shown]
      rw [showRegisters_other _ _ _ (by simp [ρ]) (by simp [st])]
      simp [base, single, tmp, io, Function.update_apply]
    · rw [hS₂ _ (by simp [allStacks, ρ])]
      cases b
      · simp [shown, showRegisters, st, tmp]
      · simp [shown, showRegisters_other _ _ _ htmp hne'', base, tmp]
  subst hS
  have h₉ : Runs (move tmp io) (update (fun _ => []) tmp out.reverse) (single io out)
      (out.length * 2 + 1) := by
    have := runs_move hne.symm (update (fun _ => []) tmp out.reverse)
    rw [update_self, update_of_ne hne, List.reverse_reverse, List.append_nil,
      List.length_reverse] at this
    refine runs_congr this fun r => ?_
    rcases eq_or_ne r io with rfl | hr
    · simp [single]
    · simp [single, hr]
  change Runs _ (single io x) (single io out) _
  refine (h₁.seq (h₂.seq (h₃.seq (h₄.seq (h₅.seq (h₆.seq (h₇.seq (h₈.seq h₉)))))))).mono ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, List.length_reverse]
  have hgm := hm x
  have hout' : out.length ≤ x.length + c₁ * (g x).length := by
    simpa [out, cEnd, cEndOf, c₀] using hlens (g x).length tm.k₁
  set n := x.length
  set G := (g x).length
  set W := n + c₁ * m.eval n + m.eval n + dc.eval n + 1
  have hW : 1 ≤ W := by omega
  have hG : c₁ * G ≤ c₁ * m.eval n := Nat.mul_le_mul_left _ hgm
  have e1 : n * (C₀ + 1) ≤ W * (C₀ + 1) := Nat.mul_le_mul_right _ (by omega)
  have e2 : G * (stepP.size + 1) ≤ W * (stepP.size + 1) := Nat.mul_le_mul_right _ (by omega)
  have e3 : out.length * (C₂ + 1) ≤ W * (C₂ + 1) := Nat.mul_le_mul_right _ (by omega)
  have e4 : W ≤ W ^ 2 := by nlinarith
  have e5 : out.length ≤ W := by omega
  have e6 : n ≤ W := by omega
  have e7 : dc.eval n ≤ W := by omega
  have e10 : allStacks.length * (2 * B + 1) ≤ allStacks.length * (2 * L + 1) * (2 * W) := by
    rw [Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    have : L * (n + c₁ * G) ≤ L * W := Nat.mul_le_mul_left _ (by omega)
    have hL : 2 ≤ L := by simp [L]
    have : 2 * W ≤ L * W := Nat.mul_le_mul_right _ hL
    simp only [B]
    nlinarith
  generalize stepP.size = P at *
  generalize (pushWord st s₀).size = P₀ at *
  generalize allStacks.length * (2 * L + 1) = Q at *
  generalize allStacks.length * (2 * B + 1) = Q' at *
  have e8 : P₀ ≤ P₀ * W := Nat.le_mul_of_pos_right _ (by omega)
  have e9 : 2 * L ≤ 2 * L * W := Nat.le_mul_of_pos_right _ (by omega)
  calc _ ≤ (C₀ + C₂ + P + P₀ + 16 + 2 * L + 2 * Q) * W := by
        simp only [Nat.add_mul, Nat.mul_comm W, Nat.mul_left_comm Q 2,
            ← Nat.mul_assoc] at e1 e2 e3 e9 e10 ⊢
        omega
    _ ≤ _ := Nat.mul_le_mul_left _ e4

/-- What a machine computes in polynomial time, a program computes at polynomial cost. -/
theorem ProgramComputable.of_polyTimeComputable {f : List Bool → List Bool}
    (hf : PolyTimeComputable f) : ProgramComputable f := by
  obtain ⟨⟨M, time, hout⟩⟩ := hf
  obtain ⟨F, hF, hFf⟩ := ProgramComputable.exists_of_machine M time
  have : F = f := funext fun x => hFf x (f x) ⟨hout x⟩
  exact this ▸ hF

/-- The polynomial-time functions are those that programs compute at polynomial cost. -/
theorem polyTimeComputable_iff_programComputable {f : List Bool → List Bool} :
    PolyTimeComputable f ↔ ProgramComputable f :=
  ⟨.of_polyTimeComputable, ProgramComputable.polyTimeComputable⟩

end main

end Canon.Complexity

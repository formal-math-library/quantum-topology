import Canon.Other.Proofs.Complexity.Basic
import Canon.Other.Proofs.Lemmas.Complexity.Machine
import Mathlib.Data.Finite.Sum

/-!
# Structured programs on stacks of bits

A small programming language for proving that functions on bit strings are computable in
polynomial time: the registers are stacks of bits, and a program is built from pushing a bit,
sequencing, a branch that pops a register and a loop that pops a register until it is empty.
Every program is carried out by a machine of Mathlib step for step.

## Main results

* `Canon.Complexity.Program.eval_code`: the compiled code makes one step for each unit of cost.
* `Canon.Complexity.Program.polyTimeComputable`: a function computed by a program at polynomial
  cost is computable in polynomial time.
-/

namespace Canon.Complexity

open Turing StateTransition Function

/-- Programs on registers `R` that hold stacks of bits. -/
inductive Program (R : Type) : Type where
  /-- Do nothing. -/
  | skip
  /-- Push a bit on a register. -/
  | push (r : R) (b : Bool)
  /-- Do the one, then the other. -/
  | seq (p q : Program R)
  /-- Pop a register and continue according to what came: nothing, `false` or `true`. -/
  | branch (r : R) (onEmpty onFalse onTrue : Program R)
  /-- While a register is not empty, pop it and run the body for the bit that came. -/
  | loop (r : R) (onFalse onTrue : Program R)

namespace Program

variable {R R' : Type}

/-- The body that a popped bit selects. -/
def select (onFalse onTrue : Program R) (b : Bool) : Program R :=
  cond b onTrue onFalse

section semantics

variable [DecidableEq R]

/-- `Exec p S S' t`: the program `p` turns the registers `S` into `S'` at cost `t`. -/
inductive Exec : Program R → (R → List Bool) → (R → List Bool) → ℕ → Prop
  | skip (S) : Exec .skip S S 1
  | push (r b S) : Exec (.push r b) S (update S r (b :: S r)) 1
  | seq {p q S T U a b} : Exec p S T a → Exec q T U b → Exec (.seq p q) S U (a + b)
  | branchNil {r p q₀ q₁ S T a} : S r = [] → Exec p S T a →
      Exec (.branch r p q₀ q₁) S T (a + 1)
  | branchCons {r p q₀ q₁ S T a c l} : S r = c :: l →
      Exec (select q₀ q₁ c) (update S r l) T a → Exec (.branch r p q₀ q₁) S T (a + 1)
  | loopNil {r q₀ q₁ S} : S r = [] → Exec (.loop r q₀ q₁) S S 1
  | loopCons {r q₀ q₁ S T U a b c l} : S r = c :: l →
      Exec (select q₀ q₁ c) (update S r l) T a → Exec (.loop r q₀ q₁) T U b →
      Exec (.loop r q₀ q₁) S U (a + b + 1)

/-- The registers of `R` in which `r` holds `x` and every other one is empty. -/
def single (r : R) (x : List Bool) : R → List Bool :=
  update (fun _ => []) r x

end semantics

section compile

/-- The labels of the code of a program. -/
def Label : Program R → Type
  | .skip => Unit
  | .push _ _ => Unit
  | .seq p q => Label p ⊕ Label q
  | .branch _ p q₀ q₁ => Unit ⊕ Label p ⊕ Label q₀ ⊕ Label q₁
  | .loop _ q₀ q₁ => Unit ⊕ Label q₀ ⊕ Label q₁

/-- The label at which a program starts. -/
def entry : (p : Program R) → p.Label
  | .skip => ()
  | .push _ _ => ()
  | .seq p _ => .inl p.entry
  | .branch _ _ _ _ => .inl ()
  | .loop _ _ _ => .inl ()

instance finite_label : ∀ p : Program R, Finite p.Label
  | .skip => inferInstanceAs (Finite Unit)
  | .push _ _ => inferInstanceAs (Finite Unit)
  | .seq p q =>
    have := finite_label p; have := finite_label q
    inferInstanceAs (Finite (_ ⊕ _))
  | .branch _ p q₀ q₁ =>
    have := finite_label p; have := finite_label q₀; have := finite_label q₁
    inferInstanceAs (Finite (_ ⊕ _ ⊕ _ ⊕ _))
  | .loop _ q₀ q₁ =>
    have := finite_label q₀; have := finite_label q₁
    inferInstanceAs (Finite (_ ⊕ _ ⊕ _))

variable {Λ : Type}

/-- Forget the bit read last and go to a label, or halt if there is none. -/
def jump : Option Λ → TM2.Stmt (fun _ : R => Bool) Λ (Option Bool)
  | none => .load (fun _ => none) .halt
  | some l => .load (fun _ => none) (.goto fun _ => l)

/-- The code of a program inside a machine with labels `Λ`: `e` places its labels and `k` is the
label that follows it. -/
def code : (p : Program R) → (p.Label → Λ) → Option Λ → p.Label →
    TM2.Stmt (fun _ : R => Bool) Λ (Option Bool)
  | .skip, _, k, _ => jump k
  | .push r b, _, k, _ => .push r (fun _ => b) (jump k)
  | .seq p q, e, _, .inl l => p.code (e ∘ .inl) (some (e (.inr q.entry))) l
  | .seq _ q, e, k, .inr l => q.code (e ∘ .inr) k l
  | .branch r p q₀ q₁, e, _, .inl _ =>
    .pop r (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.branch (fun v => v.getD false) (jump (some (e (.inr (.inr (.inr q₁.entry))))))
          (jump (some (e (.inr (.inr (.inl q₀.entry)))))))
        (jump (some (e (.inr (.inl p.entry))))))
  | .branch _ p _ _, e, k, .inr (.inl l) => p.code (e ∘ .inr ∘ .inl) k l
  | .branch _ _ q₀ _, e, k, .inr (.inr (.inl l)) => q₀.code (e ∘ .inr ∘ .inr ∘ .inl) k l
  | .branch _ _ _ q₁, e, k, .inr (.inr (.inr l)) => q₁.code (e ∘ .inr ∘ .inr ∘ .inr) k l
  | .loop r q₀ q₁, e, k, .inl _ =>
    .pop r (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.branch (fun v => v.getD false) (jump (some (e (.inr (.inr q₁.entry)))))
          (jump (some (e (.inr (.inl q₀.entry))))))
        (jump k))
  | .loop _ q₀ _, e, _, .inr (.inl l) => q₀.code (e ∘ .inr ∘ .inl) (some (e (.inl ()))) l
  | .loop _ _ q₁, e, _, .inr (.inr l) => q₁.code (e ∘ .inr ∘ .inr) (some (e (.inl ()))) l

variable [DecidableEq R]

theorem stepAux_jump (k : Option Λ) (v : Option Bool) (S : R → List Bool) :
    TM2.stepAux (jump k) v S = ⟨k, none, S⟩ := by
  cases k <;> rfl

/-- Runs of a step function can be chained. -/
theorem iterate_trans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m n : ℕ}
    (h : (flip bind f)^[m] (some a) = some b) (h' : (flip bind f)^[n] (some b) = c) :
    (flip bind f)^[m + n] (some a) = c := by
  rw [add_comm, Function.iterate_add_apply, h, h']

theorem flip_bind_some {σ : Type*} (f : σ → Option σ) (a : σ) : flip bind f (some a) = f a :=
  rfl

/-- A machine that contains the code of a program makes, from its entry to what follows it, as
many steps as the program costs. -/
theorem eval_code {p : Program R} {S S' : R → List Bool} {t : ℕ} (h : Exec p S S' t) :
    ∀ (M : Λ → TM2.Stmt (fun _ : R => Bool) Λ (Option Bool)) (e : p.Label → Λ) (k : Option Λ),
      (∀ l, M (e l) = p.code e k l) →
        (flip bind (TM2.step M))^[t] (some ⟨some (e p.entry), none, S⟩) = some ⟨k, none, S'⟩ := by
  induction h with
  | skip S =>
    intro M e k hM
    rw [iterate_one, flip_bind_some]
    rw [TM2.step, hM]; simp [code, stepAux_jump]
  | push r b S =>
    intro M e k hM
    rw [iterate_one, flip_bind_some]
    rw [TM2.step, hM]; simp [code, stepAux_jump]
  | @seq p q S T U a b _ _ ih₁ ih₂ =>
    intro M e k hM
    exact iterate_trans (ih₁ M (e ∘ .inl) _ fun l => hM (.inl l))
      (ih₂ M (e ∘ .inr) k fun l => hM (.inr l))
  | @branchNil r p q₀ q₁ S T a hr _ ih =>
    intro M e k hM
    rw [Function.iterate_succ_apply]
    rw [flip_bind_some]
    have hs : TM2.step M ⟨some (e (branch r p q₀ q₁).entry), none, S⟩ =
        some ⟨some (e (.inr (.inl p.entry))), none, S⟩ := by
      rw [TM2.step, hM]; simp [entry, code, stepAux_jump, hr]
    exact hs ▸ ih M (e ∘ .inr ∘ .inl) k fun l => hM (.inr (.inl l))
  | @branchCons r p q₀ q₁ S T a c l hr _ ih =>
    intro M e k hM
    rw [Function.iterate_succ_apply]
    rw [flip_bind_some]
    cases c
    · have hs : TM2.step M ⟨some (e (branch r p q₀ q₁).entry), none, S⟩ =
          some ⟨some (e (.inr (.inr (.inl q₀.entry)))), none, update S r l⟩ := by
        rw [TM2.step, hM]; simp [entry, code, stepAux_jump, hr]
      exact hs ▸ ih M (e ∘ .inr ∘ .inr ∘ .inl) k fun l => hM (.inr (.inr (.inl l)))
    · have hs : TM2.step M ⟨some (e (branch r p q₀ q₁).entry), none, S⟩ =
          some ⟨some (e (.inr (.inr (.inr q₁.entry)))), none, update S r l⟩ := by
        rw [TM2.step, hM]; simp [entry, code, stepAux_jump, hr]
      exact hs ▸ ih M (e ∘ .inr ∘ .inr ∘ .inr) k fun l => hM (.inr (.inr (.inr l)))
  | @loopNil r q₀ q₁ S hr =>
    intro M e k hM
    rw [iterate_one, flip_bind_some]
    rw [TM2.step, hM]; simp [entry, code, stepAux_jump, hr]
  | @loopCons r q₀ q₁ S T U a b c l hr _ _ ih₁ ih₂ =>
    intro M e k hM
    rw [Function.iterate_succ_apply]
    rw [flip_bind_some]
    refine iterate_trans ?_ (ih₂ M e k hM)
    cases c
    · have hs : TM2.step M ⟨some (e (loop r q₀ q₁).entry), none, S⟩ =
          some ⟨some (e (.inr (.inl q₀.entry))), none, update S r l⟩ := by
        rw [TM2.step, hM]; simp [entry, code, stepAux_jump, hr]
      exact (congrArg _ hs).trans (ih₁ M (e ∘ .inr ∘ .inl) _ fun l => hM (.inr (.inl l)))
    · have hs : TM2.step M ⟨some (e (loop r q₀ q₁).entry), none, S⟩ =
          some ⟨some (e (.inr (.inr q₁.entry))), none, update S r l⟩ := by
        rw [TM2.step, hM]; simp [entry, code, stepAux_jump, hr]
      exact (congrArg _ hs).trans (ih₁ M (e ∘ .inr ∘ .inr) _ fun l => hM (.inr (.inr l)))

variable [Finite R]

/-- The machine of a program, with input and output register `r`. -/
noncomputable def machine (p : Program R) (r : R) : FinTM2 where
  K := R
  kFin := Fintype.ofFinite R
  k₀ := r
  k₁ := r
  Γ _ := Bool
  Λ := p.Label
  main := p.entry
  ΛFin := Fintype.ofFinite _
  σ := Option Bool
  initialState := none
  m := p.code id none

/-- A function on bit strings that some program computes at polynomial cost, the register `r`
holding input and output and all others being empty, is computable in polynomial time. -/
theorem polyTimeComputable (p : Program R) (r : R) (f : List Bool → List Bool) (c : Polynomial ℕ)
    (h : ∀ x, ∃ t ≤ c.eval x.length, Exec p (single r x) (single r (f x)) t) :
    PolyTimeComputable f := by
  refine ⟨{
    tm := machine p r
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := c
    outputsFun := fun x => Classical.choice ?_ }⟩
  obtain ⟨t, ht, he⟩ := h x
  have hr := eval_code he (p.code id none) id none fun _ => rfl
  refine ⟨⟨⟨t, ?_⟩, ht⟩⟩
  have hi : initList (machine p r) (x.map (Equiv.refl Bool).invFun) =
      (⟨some p.entry, none, single r x⟩ : TM2.Cfg (fun _ : R => Bool) p.Label (Option Bool)) := by
    unfold initList
    congr 1
    refine funext fun (k : R) => ?_
    rcases eq_or_ne k r with rfl | hk
    · simp [single, machine]; rfl
    · simp [single, machine, hk]
  have ho : haltList (machine p r) ((f x).map (Equiv.refl Bool).invFun) =
      (⟨none, none, single r (f x)⟩ : TM2.Cfg (fun _ : R => Bool) p.Label (Option Bool)) := by
    unfold haltList
    congr 1
    refine funext fun (k : R) => ?_
    rcases eq_or_ne k r with rfl | hk
    · simp [single, machine]; rfl
    · simp [single, machine, hk]
  simp only [id_eq, Option.map_some]
  erw [hi, ho]
  exact hr

end compile

end Program

end Canon.Complexity

import Canon.Lemmas.Complexity.OracleComp
import Canon.Lemmas.TM2.Prefix

/-!
# Running one stack machine on the output of another, in front of a certificate

Given two machines `A` and `B`, the machine `Complexity.TM2.reduceMachine` takes a word on the
input stack of `B`. It moves the leading letters that stand for letters of the input alphabet of
`A` onto the input stack of `A`, runs `A`, writes the output of `A`, letter by letter translated,
back onto the input stack of `B`, on top of the rest of the word, which has not moved, and then
runs `B`. Its running time does not depend on the rest of the word.

This is the machine behind a reduction of one decision problem to another: `A` computes the
reduction, `B` verifies the target problem, and the rest of the word is the certificate.

* `Turing.TM2.Cfg.lift_injective`: reading configurations in a larger machine loses nothing.
* `Complexity.TM2.reduceMachine`, `Complexity.TM2.reduceMachine_stepsTo`: the machine and its
  run.
-/

namespace Turing.TM2

universe u

variable {K K₂ : Type*} {Γ : K → Type u} {Γ₂ : K₂ → Type u} {Λ Λ₂ σ τ : Type*}

/-- Reading configurations in a machine with more stacks loses nothing. -/
theorem Cfg.lift_injective (t : τ) (T : ∀ k, List (Γ₂ k)) :
    Function.Injective (Cfg.lift (Γ := Γ) (Λ := Λ) (σ := σ) (Λ₂ := Λ₂) t T) := by
  rintro ⟨l, v, S⟩ ⟨l', v', S'⟩ h
  simp only [Cfg.lift, Cfg.mk.injEq, Prod.mk.injEq, and_true] at h
  obtain ⟨hl, hv, hS⟩ := h
  have hl' : l = l' := Option.map_injective Sum.inl_injective hl
  have hS' : S = S' := funext fun k => congrArg (fun F => F (Sum.inl k)) hS
  rw [hl', hv, hS']

end Turing.TM2

namespace Complexity.TM2

open Turing StateTransition

section Reduce

variable (A B : FinTM2)

/-- The alphabets of the two spare stacks of the reduction machine: letters of the input
alphabet of `A` on the stack `false`, letters of the input alphabet of `B` on the stack
`true`. -/
abbrev redAlphabet : Bool → Type
  | false => A.Γ A.k₀
  | true => B.Γ B.k₀

/-- The two spare stacks of the reduction machine, as a record. -/
def redStacks (t₁ : List (A.Γ A.k₀)) (t₂ : List (B.Γ B.k₀)) : ∀ b, List (redAlphabet A B b)
  | false => t₁
  | true => t₂

section Stacks

variable (t₁ t₁' : List (A.Γ A.k₀)) (t₂ t₂' : List (B.Γ B.k₀))

/-- The first spare stack of the record. -/
@[simp] theorem redStacks_false : redStacks A B t₁ t₂ false = t₁ := rfl

/-- The second spare stack of the record. -/
@[simp] theorem redStacks_true : redStacks A B t₁ t₂ true = t₂ := rfl

/-- Replacing the first spare stack of the record. -/
@[simp] theorem update_redStacks_false :
    Function.update (redStacks A B t₁ t₂) false t₁' = redStacks A B t₁' t₂ := by
  funext b; cases b <;> rfl

/-- Replacing the second spare stack of the record. -/
@[simp] theorem update_redStacks_true :
    Function.update (redStacks A B t₁ t₂) true t₂' = redStacks A B t₁ t₂' := by
  funext b; cases b <;> rfl

end Stacks

/-- The four phases of the reduction machine around the runs of `A` and of `B`. -/
inductive RedLabel
  | filter
  | restore
  | unload
  | reload
  deriving DecidableEq

instance : Fintype RedLabel :=
  ⟨{.filter, .restore, .unload, .reload}, fun x => by cases x <;> simp⟩

/-- The stack alphabets of the reduction machine: the stacks of `B`, those of `A`, and the two
spare stacks. -/
abbrev RedΓ : B.K ⊕ (A.K ⊕ Bool) → Type :=
  TM2.sumΓ B.Γ (TM2.sumΓ A.Γ (redAlphabet A B))

/-- The states of the reduction machine: the states of `B` and of `A`, and two registers for a
letter that is being moved. -/
abbrev Redσ : Type :=
  B.σ × (A.σ × (Option (A.Γ A.k₀) × Option (B.Γ B.k₀)))

variable (cls : B.Γ B.k₀ → Option (A.Γ A.k₀)) (ι : A.Γ A.k₁ → B.Γ B.k₀) (g₀ : A.Γ A.k₀)
  (h₀ : B.Γ B.k₀)

/-- The statements of the reduction machine at its four new labels.

* `filter`: look at the top of the input stack of `B`; if `cls` reads it as a letter for `A`,
  move that letter to the first spare stack and repeat; otherwise go on.
* `restore`: move the first spare stack onto the input stack of `A`; then start `A`.
* `unload`: move the output of `A`, translated by `ι`, to the second spare stack.
* `reload`: move the second spare stack onto the input stack of `B`; then start `B`. -/
def redNew : RedLabel → TM2.Stmt (RedΓ A B) (B.Λ ⊕ (A.Λ ⊕ RedLabel)) (Redσ A B)
  | .filter =>
    TM2.Stmt.peek (Γ := RedΓ A B) (Sum.inl B.k₀)
      (fun s o => (s.1, (s.2.1, (o.bind cls, s.2.2.2))))
      (TM2.Stmt.branch (fun s => s.2.2.1.isSome)
        (TM2.Stmt.pop (Γ := RedΓ A B) (Sum.inl B.k₀) (fun s _ => s)
          (TM2.Stmt.push (Γ := RedΓ A B) (Sum.inr (Sum.inr false)) (fun s => s.2.2.1.getD g₀)
            (TM2.Stmt.goto fun _ => Sum.inr (Sum.inr RedLabel.filter))))
        (TM2.Stmt.goto fun _ => Sum.inr (Sum.inr RedLabel.restore)))
  | .restore =>
    TM2.Stmt.pop (Γ := RedΓ A B) (Sum.inr (Sum.inr false))
      (fun s o => (s.1, (s.2.1, (o, s.2.2.2))))
      (TM2.Stmt.branch (fun s => s.2.2.1.isSome)
        (TM2.Stmt.push (Γ := RedΓ A B) (Sum.inr (Sum.inl A.k₀)) (fun s => s.2.2.1.getD g₀)
          (TM2.Stmt.goto fun _ => Sum.inr (Sum.inr RedLabel.restore)))
        (TM2.Stmt.goto fun _ => Sum.inr (Sum.inl A.main)))
  | .unload =>
    TM2.Stmt.pop (Γ := RedΓ A B) (Sum.inr (Sum.inl A.k₁))
      (fun s o => (s.1, (s.2.1, (s.2.2.1, o.map ι))))
      (TM2.Stmt.branch (fun s => s.2.2.2.isSome)
        (TM2.Stmt.push (Γ := RedΓ A B) (Sum.inr (Sum.inr true)) (fun s => s.2.2.2.getD h₀)
          (TM2.Stmt.goto fun _ => Sum.inr (Sum.inr RedLabel.unload)))
        (TM2.Stmt.goto fun _ => Sum.inr (Sum.inr RedLabel.reload)))
  | .reload =>
    TM2.Stmt.pop (Γ := RedΓ A B) (Sum.inr (Sum.inr true))
      (fun s o => (s.1, (s.2.1, (s.2.2.1, o))))
      (TM2.Stmt.branch (fun s => s.2.2.2.isSome)
        (TM2.Stmt.push (Γ := RedΓ A B) (Sum.inl B.k₀) (fun s => s.2.2.2.getD h₀)
          (TM2.Stmt.goto fun _ => Sum.inr (Sum.inr RedLabel.reload)))
        (TM2.Stmt.goto fun _ => Sum.inl B.main))

/-- The program of the reduction machine: the statements of `B` at its labels, those of `A` at
its labels, with halting replaced by a jump to the phase `unload`, and `redNew` at the four new
labels. -/
def redProg : B.Λ ⊕ (A.Λ ⊕ RedLabel) →
    TM2.Stmt (RedΓ A B) (B.Λ ⊕ (A.Λ ⊕ RedLabel)) (Redσ A B) :=
  TM2.liftProg B.m (Sum.elim
    (fun l => (A.m l).sub (Sum.inr (Sum.inr RedLabel.unload)) fun l' => Sum.inr (Sum.inl l'))
    (redNew A B cls ι g₀ h₀))

section Steps

variable (sB : B.σ) (sA : A.σ) (r₁ : Option (A.Γ A.k₀)) (r₂ : Option (B.Γ B.k₀))
  (SB : ∀ k, List (B.Γ k)) (SA : ∀ k, List (A.Γ k)) (t₁ : List (A.Γ A.k₀))
  (t₂ : List (B.Γ B.k₀))

/-- The phase `filter` moves a letter that stands for a letter of `A` to the first spare
stack. -/
theorem redProg_filter_cons {z : B.Γ B.k₀} {g : A.Γ A.k₀} (hz : cls z = some g)
    (i : List (B.Γ B.k₀)) :
    TM2.step (redProg A B cls ι g₀ h₀) ⟨some (Sum.inr (Sum.inr RedLabel.filter)),
        (sB, (sA, (r₁, r₂))),
        TM2.liftStk (Function.update SB B.k₀ (z :: i)) (TM2.liftStk SA (redStacks A B t₁ t₂))⟩ =
      some ⟨some (Sum.inr (Sum.inr RedLabel.filter)), (sB, (sA, (some g, r₂))),
        TM2.liftStk (Function.update SB B.k₀ i)
          (TM2.liftStk SA (redStacks A B (g :: t₁) t₂))⟩ := by
  simp [TM2.step, TM2.stepAux, redProg, TM2.liftProg, redNew, hz]

/-- The phase `filter` passes to the phase `restore` at the first letter that does not stand
for a letter of `A`, or at the end of the word. -/
theorem redProg_filter_stop (h : (SB B.k₀).head?.bind cls = none) :
    TM2.step (redProg A B cls ι g₀ h₀) ⟨some (Sum.inr (Sum.inr RedLabel.filter)),
        (sB, (sA, (r₁, r₂))), TM2.liftStk SB (TM2.liftStk SA (redStacks A B t₁ t₂))⟩ =
      some ⟨some (Sum.inr (Sum.inr RedLabel.restore)), (sB, (sA, (none, r₂))),
        TM2.liftStk SB (TM2.liftStk SA (redStacks A B t₁ t₂))⟩ := by
  simp [TM2.step, TM2.stepAux, redProg, TM2.liftProg, redNew, h]

/-- The phase `restore` moves a letter from the first spare stack to the input stack of `A`. -/
theorem redProg_restore_cons (g : A.Γ A.k₀) :
    TM2.step (redProg A B cls ι g₀ h₀) ⟨some (Sum.inr (Sum.inr RedLabel.restore)),
        (sB, (sA, (r₁, r₂))),
        TM2.liftStk SB (TM2.liftStk SA (redStacks A B (g :: t₁) t₂))⟩ =
      some ⟨some (Sum.inr (Sum.inr RedLabel.restore)), (sB, (sA, (some g, r₂))),
        TM2.liftStk SB (TM2.liftStk (Function.update SA A.k₀ (g :: SA A.k₀))
          (redStacks A B t₁ t₂))⟩ := by
  simp [TM2.step, TM2.stepAux, redProg, TM2.liftProg, redNew]

/-- The phase `restore` starts `A` when the first spare stack is empty. -/
theorem redProg_restore_nil :
    TM2.step (redProg A B cls ι g₀ h₀) ⟨some (Sum.inr (Sum.inr RedLabel.restore)),
        (sB, (sA, (r₁, r₂))), TM2.liftStk SB (TM2.liftStk SA (redStacks A B [] t₂))⟩ =
      some ⟨some (Sum.inr (Sum.inl A.main)), (sB, (sA, (none, r₂))),
        TM2.liftStk SB (TM2.liftStk SA (redStacks A B [] t₂))⟩ := by
  simp [TM2.step, TM2.stepAux, redProg, TM2.liftProg, redNew]

/-- The phase `unload` moves a letter of the output of `A`, translated, to the second spare
stack. -/
theorem redProg_unload_cons (a : A.Γ A.k₁) (o : List (A.Γ A.k₁)) :
    TM2.step (redProg A B cls ι g₀ h₀) ⟨some (Sum.inr (Sum.inr RedLabel.unload)),
        (sB, (sA, (r₁, r₂))),
        TM2.liftStk SB (TM2.liftStk (Function.update SA A.k₁ (a :: o)) (redStacks A B t₁ t₂))⟩ =
      some ⟨some (Sum.inr (Sum.inr RedLabel.unload)), (sB, (sA, (r₁, some (ι a)))),
        TM2.liftStk SB (TM2.liftStk (Function.update SA A.k₁ o)
          (redStacks A B t₁ (ι a :: t₂)))⟩ := by
  simp [TM2.step, TM2.stepAux, redProg, TM2.liftProg, redNew]

/-- The phase `unload` passes to the phase `reload` when the output stack of `A` is empty. -/
theorem redProg_unload_nil :
    TM2.step (redProg A B cls ι g₀ h₀) ⟨some (Sum.inr (Sum.inr RedLabel.unload)),
        (sB, (sA, (r₁, r₂))),
        TM2.liftStk SB (TM2.liftStk (Function.update SA A.k₁ []) (redStacks A B t₁ t₂))⟩ =
      some ⟨some (Sum.inr (Sum.inr RedLabel.reload)), (sB, (sA, (r₁, none))),
        TM2.liftStk SB (TM2.liftStk (Function.update SA A.k₁ []) (redStacks A B t₁ t₂))⟩ := by
  simp [TM2.step, TM2.stepAux, redProg, TM2.liftProg, redNew]

/-- The phase `reload` moves a letter from the second spare stack to the input stack of `B`. -/
theorem redProg_reload_cons (h : B.Γ B.k₀) :
    TM2.step (redProg A B cls ι g₀ h₀) ⟨some (Sum.inr (Sum.inr RedLabel.reload)),
        (sB, (sA, (r₁, r₂))),
        TM2.liftStk SB (TM2.liftStk SA (redStacks A B t₁ (h :: t₂)))⟩ =
      some ⟨some (Sum.inr (Sum.inr RedLabel.reload)), (sB, (sA, (r₁, some h))),
        TM2.liftStk (Function.update SB B.k₀ (h :: SB B.k₀))
          (TM2.liftStk SA (redStacks A B t₁ t₂))⟩ := by
  simp [TM2.step, TM2.stepAux, redProg, TM2.liftProg, redNew]

/-- The phase `reload` starts `B` when the second spare stack is empty. -/
theorem redProg_reload_nil :
    TM2.step (redProg A B cls ι g₀ h₀) ⟨some (Sum.inr (Sum.inr RedLabel.reload)),
        (sB, (sA, (r₁, r₂))), TM2.liftStk SB (TM2.liftStk SA (redStacks A B t₁ []))⟩ =
      some ⟨some (Sum.inl B.main), (sB, (sA, (r₁, none))),
        TM2.liftStk SB (TM2.liftStk SA (redStacks A B t₁ []))⟩ := by
  simp [TM2.step, TM2.stepAux, redProg, TM2.liftProg, redNew]

end Steps

section Loops

variable (sB : B.σ) (sA : A.σ) (SB : ∀ k, List (B.Γ k)) (SA : ∀ k, List (A.Γ k))

/-- The phase `filter` moves a block of letters that stand for letters of `A` to the first spare
stack, one per step. -/
theorem redProg_filter_loop {e : A.Γ A.k₀ → B.Γ B.k₀} (he : ∀ g, cls (e g) = some g)
    (r₂ : Option (B.Γ B.k₀)) (t₂ : List (B.Γ B.k₀)) (x : List (A.Γ A.k₀))
    (rest : List (B.Γ B.k₀)) : ∀ (r₁ : Option (A.Γ A.k₀)) (t₁ : List (A.Γ A.k₀)),
    ∃ r₁', StepsTo (TM2.step (redProg A B cls ι g₀ h₀)) x.length
      ⟨some (Sum.inr (Sum.inr RedLabel.filter)), (sB, (sA, (r₁, r₂))),
        TM2.liftStk (Function.update SB B.k₀ (x.map e ++ rest))
          (TM2.liftStk SA (redStacks A B t₁ t₂))⟩
      ⟨some (Sum.inr (Sum.inr RedLabel.filter)), (sB, (sA, (r₁', r₂))),
        TM2.liftStk (Function.update SB B.k₀ rest)
          (TM2.liftStk SA (redStacks A B (x.reverse ++ t₁) t₂))⟩ := by
  induction x with
  | nil => exact fun r₁ t₁ => ⟨r₁, StepsTo.refl _ _⟩
  | cons g x ih =>
    intro r₁ t₁
    obtain ⟨r₁', h⟩ := ih (some g) (g :: t₁)
    refine ⟨r₁', ?_⟩
    have h' := StepsTo.head
      (redProg_filter_cons A B cls ι g₀ h₀ sB sA r₁ r₂ SB SA t₁ t₂ (he g) (x.map e ++ rest)) h
    simpa using h'

/-- The phase `restore` moves the first spare stack onto the input stack of `A`, one letter per
step. -/
theorem redProg_restore_loop (r₂ : Option (B.Γ B.k₀)) (t₂ : List (B.Γ B.k₀))
    (t₁ : List (A.Γ A.k₀)) : ∀ (r₁ : Option (A.Γ A.k₀)) (SA : ∀ k, List (A.Γ k)),
    ∃ r₁', StepsTo (TM2.step (redProg A B cls ι g₀ h₀)) t₁.length
      ⟨some (Sum.inr (Sum.inr RedLabel.restore)), (sB, (sA, (r₁, r₂))),
        TM2.liftStk SB (TM2.liftStk SA (redStacks A B t₁ t₂))⟩
      ⟨some (Sum.inr (Sum.inr RedLabel.restore)), (sB, (sA, (r₁', r₂))),
        TM2.liftStk SB (TM2.liftStk (Function.update SA A.k₀ (t₁.reverse ++ SA A.k₀))
          (redStacks A B [] t₂))⟩ := by
  induction t₁ with
  | nil =>
    intro r₁ SA
    refine ⟨r₁, ?_⟩
    have e : Function.update SA A.k₀ (([] : List (A.Γ A.k₀)).reverse ++ SA A.k₀) = SA := by
      simp
    rw [e]
    exact StepsTo.refl _ _
  | cons g t₁ ih =>
    intro r₁ SA
    obtain ⟨r₁', h⟩ := ih (some g) (Function.update SA A.k₀ (g :: SA A.k₀))
    refine ⟨r₁', ?_⟩
    have h' := StepsTo.head (redProg_restore_cons A B cls ι g₀ h₀ sB sA r₁ r₂ SB SA t₁ t₂ g) h
    simpa using h'

/-- The phase `unload` moves the output of `A`, translated, to the second spare stack, one
letter per step. -/
theorem redProg_unload_loop (r₁ : Option (A.Γ A.k₀)) (t₁ : List (A.Γ A.k₀))
    (y : List (A.Γ A.k₁)) : ∀ (r₂ : Option (B.Γ B.k₀)) (t₂ : List (B.Γ B.k₀)),
    ∃ r₂', StepsTo (TM2.step (redProg A B cls ι g₀ h₀)) y.length
      ⟨some (Sum.inr (Sum.inr RedLabel.unload)), (sB, (sA, (r₁, r₂))),
        TM2.liftStk SB (TM2.liftStk (Function.update SA A.k₁ y) (redStacks A B t₁ t₂))⟩
      ⟨some (Sum.inr (Sum.inr RedLabel.unload)), (sB, (sA, (r₁, r₂'))),
        TM2.liftStk SB (TM2.liftStk (Function.update SA A.k₁ [])
          (redStacks A B t₁ ((y.map ι).reverse ++ t₂)))⟩ := by
  induction y with
  | nil => exact fun r₂ t₂ => ⟨r₂, StepsTo.refl _ _⟩
  | cons a y ih =>
    intro r₂ t₂
    obtain ⟨r₂', h⟩ := ih (some (ι a)) (ι a :: t₂)
    refine ⟨r₂', ?_⟩
    have h' := StepsTo.head (redProg_unload_cons A B cls ι g₀ h₀ sB sA r₁ r₂ SB SA t₁ t₂ a y) h
    simpa using h'

/-- The phase `reload` moves the second spare stack onto the input stack of `B`, one letter per
step. -/
theorem redProg_reload_loop (r₁ : Option (A.Γ A.k₀)) (t₁ : List (A.Γ A.k₀))
    (t₂ : List (B.Γ B.k₀)) : ∀ (r₂ : Option (B.Γ B.k₀)) (SB : ∀ k, List (B.Γ k)),
    ∃ r₂', StepsTo (TM2.step (redProg A B cls ι g₀ h₀)) t₂.length
      ⟨some (Sum.inr (Sum.inr RedLabel.reload)), (sB, (sA, (r₁, r₂))),
        TM2.liftStk SB (TM2.liftStk SA (redStacks A B t₁ t₂))⟩
      ⟨some (Sum.inr (Sum.inr RedLabel.reload)), (sB, (sA, (r₁, r₂'))),
        TM2.liftStk (Function.update SB B.k₀ (t₂.reverse ++ SB B.k₀))
          (TM2.liftStk SA (redStacks A B t₁ []))⟩ := by
  induction t₂ with
  | nil =>
    intro r₂ SB
    refine ⟨r₂, ?_⟩
    have e : Function.update SB B.k₀ (([] : List (B.Γ B.k₀)).reverse ++ SB B.k₀) = SB := by
      simp
    rw [e]
    exact StepsTo.refl _ _
  | cons g t₂ ih =>
    intro r₂ SB
    obtain ⟨r₂', h⟩ := ih (some g) (Function.update SB B.k₀ (g :: SB B.k₀))
    refine ⟨r₂', ?_⟩
    have h' := StepsTo.head (redProg_reload_cons A B cls ι g₀ h₀ sB sA r₁ r₂ SB SA t₁ t₂ g) h
    simpa using h'

end Loops

/-- A configuration of `A`, read as a configuration of the reduction machine while it runs `A`:
where `A` has halted, the reduction machine is at the phase `unload`. -/
def redCfg (sB : B.σ) (r : Option (A.Γ A.k₀) × Option (B.Γ B.k₀)) (SB : ∀ k, List (B.Γ k))
    (T : ∀ b, List (redAlphabet A B b)) (c : A.Cfg) :
    TM2.Cfg (RedΓ A B) (B.Λ ⊕ (A.Λ ⊕ RedLabel)) (Redσ A B) :=
  ⟨some (c.l.elim (Sum.inr (Sum.inr RedLabel.unload)) fun l => Sum.inr (Sum.inl l)),
    (sB, (c.var, r)), TM2.liftStk SB (TM2.liftStk c.stk T)⟩

/-- While it runs `A`, the reduction machine steps as `A` does. -/
theorem redProg_step_redCfg (sB : B.σ) (r : Option (A.Γ A.k₀) × Option (B.Γ B.k₀))
    (SB : ∀ k, List (B.Γ k)) (T : ∀ b, List (redAlphabet A B b)) {c c' : A.Cfg}
    (h : A.step c = some c') :
    TM2.step (redProg A B cls ι g₀ h₀) (redCfg A B sB r SB T c) =
      some (redCfg A B sB r SB T c') := by
  obtain ⟨_ | l, v, S⟩ := c
  · cases h
  · obtain rfl : TM2.stepAux (A.m l) v S = c' := Option.some.inj h
    refine congrArg some ?_
    change TM2.stepAux ((A.m l).sub _ _) _ _ = _
    exact TM2.stepAux_sub _ _ _ _ _ _ _ _ _

/-- The reduction machine of `A` and `B`: it has the stacks, labels and states of both machines,
two spare stacks, four further labels and two registers; its input stack is the input stack of
`B`, its output stack the output stack of `B`, and its program is `redProg`. The letters `g₀`
and `h₀` are only used to make the program total. -/
abbrev reduceMachine : FinTM2 where
  K := B.K ⊕ (A.K ⊕ Bool)
  kDecidableEq := inferInstance
  kFin := by
    haveI := A.kFin
    haveI := B.kFin
    infer_instance
  k₀ := Sum.inl B.k₀
  k₁ := Sum.inl B.k₁
  Γ := RedΓ A B
  Λ := B.Λ ⊕ (A.Λ ⊕ RedLabel)
  main := Sum.inr (Sum.inr RedLabel.filter)
  ΛFin := by
    haveI := A.ΛFin
    haveI := B.ΛFin
    infer_instance
  σ := Redσ A B
  initialState := (B.initialState, (A.initialState, (none, none)))
  σFin := by
    haveI := A.σFin
    haveI := B.σFin
    haveI := A.Γk₀Fin
    haveI := B.Γk₀Fin
    infer_instance
  Γk₀Fin := B.Γk₀Fin
  m := redProg A B cls ι g₀ h₀

/-- The stacks of a halting configuration of a machine. -/
theorem haltList_stk (M : FinTM2) (v : List (M.Γ M.k₁)) :
    (haltList M v).stk = Function.update (fun _ => []) M.k₁ v := by
  funext k
  by_cases h : k = M.k₁
  · subst h
    rw [Function.update_self]
    exact FinTM2.haltList_stk_k₁ M v
  · rw [Function.update_of_ne h]
    exact FinTM2.haltList_stk_of_ne M v h

/-- The initial configuration of the reduction machine. -/
theorem reduceMachine_initList (w : List (B.Γ B.k₀)) :
    initList (reduceMachine A B cls ι g₀ h₀) w =
      ⟨some (Sum.inr (Sum.inr RedLabel.filter)),
        (B.initialState, (A.initialState, (none, none))),
        TM2.liftStk (Function.update (fun _ => []) B.k₀ w)
          (TM2.liftStk (fun _ => []) (redStacks A B [] []))⟩ := by
  unfold initList
  congr 1
  funext k
  rcases k with k | k | b
  · by_cases h : k = B.k₀
    · subst h
      rw [TM2.liftStk_inl, Function.update_self]
      exact FinTM2.initList_stk_k₀ (reduceMachine A B cls ι g₀ h₀) w
    · have h' : (Sum.inl k : B.K ⊕ (A.K ⊕ Bool)) ≠ Sum.inl B.k₀ := fun e =>
        h (Sum.inl_injective e)
      rw [TM2.liftStk_inl, Function.update_of_ne h]
      exact FinTM2.initList_stk_of_ne (reduceMachine A B cls ι g₀ h₀) w h'
  · exact FinTM2.initList_stk_of_ne (reduceMachine A B cls ι g₀ h₀) w
      (k := Sum.inr (Sum.inl k)) (by simp)
  · cases b
    · exact FinTM2.initList_stk_of_ne (reduceMachine A B cls ι g₀ h₀) w
        (k := Sum.inr (Sum.inr false)) (by simp)
    · exact FinTM2.initList_stk_of_ne (reduceMachine A B cls ι g₀ h₀) w
        (k := Sum.inr (Sum.inr true)) (by simp)

/-- A halting configuration of `B`, read in the reduction machine, is the halting configuration
of the reduction machine with the same output. -/
theorem reduceMachine_haltList (v : List (B.Γ B.k₁)) :
    haltList (reduceMachine A B cls ι g₀ h₀) v =
      (haltList B v).lift (A.initialState, ((none : Option (A.Γ A.k₀)),
        (none : Option (B.Γ B.k₀)))) (TM2.liftStk (fun _ => []) (redStacks A B [] [])) := by
  unfold haltList TM2.Cfg.lift
  congr 1
  funext k
  rcases k with k | k | b
  · by_cases h : k = B.k₁
    · subst h
      exact (FinTM2.haltList_stk_k₁ (reduceMachine A B cls ι g₀ h₀) v).trans
        (FinTM2.haltList_stk_k₁ B v).symm
    · have h' : (Sum.inl k : B.K ⊕ (A.K ⊕ Bool)) ≠ Sum.inl B.k₁ := fun e =>
        h (Sum.inl_injective e)
      exact (FinTM2.haltList_stk_of_ne (reduceMachine A B cls ι g₀ h₀) v h').trans
        (FinTM2.haltList_stk_of_ne B v h).symm
  · exact FinTM2.haltList_stk_of_ne (reduceMachine A B cls ι g₀ h₀) v
      (k := Sum.inr (Sum.inl k)) (by simp)
  · cases b
    · exact FinTM2.haltList_stk_of_ne (reduceMachine A B cls ι g₀ h₀) v
        (k := Sum.inr (Sum.inr false)) (by simp)
    · exact FinTM2.haltList_stk_of_ne (reduceMachine A B cls ι g₀ h₀) v
        (k := Sum.inr (Sum.inr true)) (by simp)

/-- The run of the reduction machine. Let `A` output `y` on `x` after `nA` steps, and let `B`,
started on the translation of `y` followed by a word `rest` whose first letter does not stand
for a letter of `A`, reach the configuration `c'` after `nB` steps. Then the reduction machine,
started on the letters that stand for `x` followed by `rest`, reaches `c'`, read as one of its
configurations, after `2 * x.length + 2 * y.length + 4 + nA + nB` steps. -/
theorem reduceMachine_stepsTo {x : List (A.Γ A.k₀)} {y : List (A.Γ A.k₁)} {nA : ℕ}
    (hA : StepsTo A.step nA (initList A x) (haltList A y))
    {e : A.Γ A.k₀ → B.Γ B.k₀} (he : ∀ g, cls (e g) = some g)
    {rest : List (B.Γ B.k₀)} (hrest : rest.head?.bind cls = none)
    {nB : ℕ} {c' : B.Cfg} (hB : StepsTo B.step nB (initList B (y.map ι ++ rest)) c') :
    StepsTo (reduceMachine A B cls ι g₀ h₀).step (2 * x.length + 2 * y.length + 4 + nA + nB)
      (initList (reduceMachine A B cls ι g₀ h₀) (x.map e ++ rest))
      (c'.lift (A.initialState, ((none : Option (A.Γ A.k₀)), (none : Option (B.Γ B.k₀))))
        (TM2.liftStk (fun _ => []) (redStacks A B [] []))) := by
  rw [reduceMachine_initList]
  -- the letters of `x` are moved to the first spare stack
  obtain ⟨r₁, h₁⟩ := redProg_filter_loop A B cls ι g₀ h₀ B.initialState A.initialState
    (fun _ => []) (fun _ => []) he none [] x rest none []
  rw [List.append_nil] at h₁
  have h₂ := h₁.trans (StepsTo.single (redProg_filter_stop A B cls ι g₀ h₀ B.initialState
    A.initialState r₁ none (Function.update (fun _ => []) B.k₀ rest) (fun _ => []) x.reverse []
    (by rw [Function.update_self]; exact hrest)))
  -- and from there to the input stack of `A`
  obtain ⟨r₃, h₃⟩ := redProg_restore_loop A B cls ι g₀ h₀ B.initialState A.initialState
    (Function.update (fun _ => []) B.k₀ rest) none [] x.reverse none (fun _ => [])
  rw [List.reverse_reverse, List.append_nil, List.length_reverse, ← initList_stk A x] at h₃
  have h₄ := (h₂.trans h₃).trans (StepsTo.single (redProg_restore_nil A B cls ι g₀ h₀
    B.initialState A.initialState r₃ none _ _ []))
  -- the run of `A`
  have h₅ : StepsTo (TM2.step (redProg A B cls ι g₀ h₀)) nA
      (redCfg A B B.initialState (none, none) (Function.update (fun _ => []) B.k₀ rest)
        (redStacks A B [] []) (initList A x))
      (redCfg A B B.initialState (none, none) (Function.update (fun _ => []) B.k₀ rest)
        (redStacks A B [] []) (haltList A y)) :=
    hA.map _ fun _ _ hab => redProg_step_redCfg A B cls ι g₀ h₀ _ _ _ _ hab
  -- its output is moved to the second spare stack
  obtain ⟨r₆, h₆⟩ := redProg_unload_loop A B cls ι g₀ h₀ B.initialState A.initialState
    (Function.update (fun _ => []) B.k₀ rest) (fun _ => []) none [] y none []
  rw [List.append_nil, ← haltList_stk A y] at h₆
  have e₁ : Function.update (fun _ => []) A.k₁ [] = fun k : A.K => ([] : List (A.Γ k)) :=
    Function.update_eq_self A.k₁ fun k : A.K => ([] : List (A.Γ k))
  have h₇ := h₆.trans (StepsTo.single (redProg_unload_nil A B cls ι g₀ h₀ B.initialState
    A.initialState none r₆ _ (fun _ => []) [] _))
  rw [e₁] at h₇
  -- and from there to the input stack of `B`, on top of the rest of the word
  obtain ⟨r₈, h₈⟩ := redProg_reload_loop A B cls ι g₀ h₀ B.initialState A.initialState
    (fun _ => []) none [] (y.map ι).reverse none (Function.update (fun _ => []) B.k₀ rest)
  rw [List.reverse_reverse, Function.update_self, Function.update_idem, List.length_reverse,
    List.length_map, ← initList_stk B (y.map ι ++ rest)] at h₈
  have h₉ := (h₇.trans h₈).trans (StepsTo.single (redProg_reload_nil A B cls ι g₀ h₀
    B.initialState A.initialState none r₈ _ _ []))
  -- the run of `B`
  have h₁₀ : StepsTo (TM2.step (redProg A B cls ι g₀ h₀)) nB
      ((initList B (y.map ι ++ rest)).lift (A.initialState, ((none : Option (A.Γ A.k₀)),
        (none : Option (B.Γ B.k₀)))) (TM2.liftStk (fun _ => []) (redStacks A B [] [])))
      (c'.lift (A.initialState, ((none : Option (A.Γ A.k₀)), (none : Option (B.Γ B.k₀))))
        (TM2.liftStk (fun _ => []) (redStacks A B [] []))) :=
    TM2.stepsTo_liftProg B.m _ _ _ hB
  have h := ((h₄.trans h₅).trans h₉).trans h₁₀
  have en : x.length + 1 + x.length + 1 + nA + (y.length + 1 + y.length + 1) + nB =
      2 * x.length + 2 * y.length + 4 + nA + nB := by omega
  rw [en] at h
  exact h

/-- A configuration of `B`, read in the reduction machine, is the halting configuration of the
reduction machine with output `v` exactly when it is the halting configuration of `B` with
output `v`. -/
theorem lift_eq_haltList_reduceMachine_iff (c' : B.Cfg) (v : List (B.Γ B.k₁)) :
    c'.lift (A.initialState, ((none : Option (A.Γ A.k₀)), (none : Option (B.Γ B.k₀))))
        (TM2.liftStk (fun _ => []) (redStacks A B [] [])) =
      haltList (reduceMachine A B cls ι g₀ h₀) v ↔ c' = haltList B v := by
  rw [reduceMachine_haltList]
  exact (TM2.Cfg.lift_injective _ _).eq_iff

end Reduce

end Complexity.TM2

namespace Turing.TM2ComputableAux

open StateTransition

variable {Γ : Type}

/-- A verifier run on the output of a machine. Both `M` and the instance part of the input of
the verifier `V` are over the alphabet `Γ`; the new verifier, started on an instance word
followed by a certificate, replaces the instance word by the output of `M` on it and then runs
`V`. The letter `γ₀` is only used to make the program total. -/
def reduce (M : TM2ComputableAux Γ Γ) (V : TM2ComputableAux (Γ ⊕ Bool) Bool) (γ₀ : Γ) :
    TM2ComputableAux (Γ ⊕ Bool) Bool where
  tm := Complexity.TM2.reduceMachine M.tm V.tm
    (fun z => (V.inputAlphabet z).getLeft?.map M.inputAlphabet.invFun)
    (fun o => V.inputAlphabet.invFun (Sum.inl (M.outputAlphabet o)))
    (M.inputAlphabet.invFun γ₀) (V.inputAlphabet.invFun (Sum.inr true))
  inputAlphabet := V.inputAlphabet
  outputAlphabet := V.outputAlphabet

/-- The run of a verifier on the output of a machine. Let `M` output `y` on `x` after `nA`
steps, and let `V`, started on `y` followed by the certificate `c`, reach the configuration `c'`
after `nB` steps. Then `M.reduce V γ₀`, started on `x` followed by `c`, reaches after
`2 * x.length + 2 * y.length + 4 + nA + nB` steps a configuration that has halted when `c'`
has, and that is a halting configuration with a given output exactly when `c'` is. -/
theorem reduce_stepsTo (M : TM2ComputableAux Γ Γ) (V : TM2ComputableAux (Γ ⊕ Bool) Bool)
    (γ₀ : Γ) {x y : List Γ} {nA : ℕ}
    (hM : StepsTo M.tm.step nA (initList M.tm (x.map M.inputAlphabet.invFun))
      (haltList M.tm (y.map M.outputAlphabet.invFun)))
    (c : List Bool) {nB : ℕ} {c' : V.tm.Cfg}
    (hV : StepsTo V.tm.step nB
      (initList V.tm ((y.map Sum.inl ++ c.map Sum.inr).map V.inputAlphabet.invFun)) c') :
    ∃ cfg : (M.reduce V γ₀).tm.Cfg, (c'.l = none → cfg.l = none) ∧
      (∀ v, cfg = haltList (M.reduce V γ₀).tm v ↔ c' = haltList V.tm v) ∧
      StepsTo (M.reduce V γ₀).tm.step (2 * x.length + 2 * y.length + 4 + nA + nB)
        (initList (M.reduce V γ₀).tm
          ((x.map Sum.inl ++ c.map Sum.inr).map (M.reduce V γ₀).inputAlphabet.invFun)) cfg := by
  have he : ∀ g : M.tm.Γ M.tm.k₀,
      (fun z => (V.inputAlphabet z).getLeft?.map M.inputAlphabet.invFun)
        (V.inputAlphabet.invFun (Sum.inl (M.inputAlphabet g))) = some g := fun g => by simp
  have hrest : (c.map fun b => V.inputAlphabet.invFun (Sum.inr b)).head?.bind
      (fun z => (V.inputAlphabet z).getLeft?.map M.inputAlphabet.invFun) = none := by
    cases c with
    | nil => rfl
    | cons b c => simp
  have hw : (x.map Sum.inl ++ c.map Sum.inr).map V.inputAlphabet.invFun =
      (x.map M.inputAlphabet.invFun).map
          (fun g => V.inputAlphabet.invFun (Sum.inl (M.inputAlphabet g))) ++
        c.map fun b => V.inputAlphabet.invFun (Sum.inr b) := by
    simp [Function.comp_def]
  have hw' : (y.map Sum.inl ++ c.map Sum.inr).map V.inputAlphabet.invFun =
      (y.map M.outputAlphabet.invFun).map
          (fun o => V.inputAlphabet.invFun (Sum.inl (M.outputAlphabet o))) ++
        c.map fun b => V.inputAlphabet.invFun (Sum.inr b) := by
    simp [Function.comp_def]
  rw [hw'] at hV
  have hW := Complexity.TM2.reduceMachine_stepsTo M.tm V.tm _ _ (M.inputAlphabet.invFun γ₀)
    (V.inputAlphabet.invFun (Sum.inr true)) hM he hrest hV
  rw [← hw] at hW
  simp only [List.length_map] at hW
  refine ⟨_, fun h => ?_, fun v => ?_, hW⟩
  · exact congrArg (Option.map Sum.inl) h
  · exact Complexity.TM2.lift_eq_haltList_reduceMachine_iff M.tm V.tm _ _ _ _ c' v

end Turing.TM2ComputableAux

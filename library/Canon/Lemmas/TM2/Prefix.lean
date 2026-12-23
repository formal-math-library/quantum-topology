import Canon.Lemmas.TM2.Run

/-!
# Running a stack machine on the instance part of a marked word

Given a machine `M`, the machine `Complexity.TM2.prefixMachine M g₀` takes a word over
`M.Γ M.k₀ ⊕ Bool`. It moves the leading letters `Sum.inl g` through a spare stack onto the input
stack of `M` and then runs `M`; if it meets a letter `Sum.inr b` it halts without output. So on
`x.map Sum.inl ++ c.map Sum.inr` it behaves like `M` on `x` when `c` is empty, and refuses
otherwise, in both cases after at most `2 * x.length + 2` steps more than `M` needs.
-/

namespace Complexity.TM2

open Turing StateTransition

section Prefix

variable (M : FinTM2)

/-- The alphabets of the two further stacks of the prefix machine: marked letters on its input
stack `false`, letters of the input alphabet of `M` on its spare stack `true`. -/
abbrev pfxAlphabet : Bool → Type
  | false => M.Γ M.k₀ ⊕ Bool
  | true => M.Γ M.k₀

/-- The two further stacks of the prefix machine, as a record. -/
def pfxStacks (i : List (M.Γ M.k₀ ⊕ Bool)) (t : List (M.Γ M.k₀)) : ∀ b, List (pfxAlphabet M b)
  | false => i
  | true => t

section Stacks

variable (i i' : List (M.Γ M.k₀ ⊕ Bool)) (t t' : List (M.Γ M.k₀))

/-- The input stack of the record. -/
@[simp] theorem pfxStacks_false : pfxStacks M i t false = i := rfl

/-- The spare stack of the record. -/
@[simp] theorem pfxStacks_true : pfxStacks M i t true = t := rfl

/-- Replacing the input stack of the record. -/
@[simp] theorem update_pfxStacks_false :
    Function.update (pfxStacks M i t) false i' = pfxStacks M i' t := by
  funext b; cases b <;> rfl

/-- Replacing the spare stack of the record. -/
@[simp] theorem update_pfxStacks_true :
    Function.update (pfxStacks M i t) true t' = pfxStacks M i t' := by
  funext b; cases b <;> rfl

end Stacks

variable (g₀ : M.Γ M.k₀)

/-- The letter of the input alphabet of `M` held in the register, or the spare letter `g₀`. -/
def pfxLetter (o : Option (M.Γ M.k₀ ⊕ Bool)) : M.Γ M.k₀ :=
  (o.bind Sum.getLeft?).getD g₀

/-- Whether the register holds a letter of the input alphabet of `M`. -/
def pfxIsInst (o : Option (M.Γ M.k₀ ⊕ Bool)) : Bool :=
  (o.bind Sum.getLeft?).isSome

/-- The statements of the prefix machine at its two new labels. The second component of the
state is a register for the letter that is being moved.

* `false`: pop the input; move a letter `Sum.inl g` to the spare stack and repeat; on a letter
  `Sum.inr b` halt, with that letter in the register; when the input is exhausted go on.
* `true`: move the spare stack onto the input stack of `M`; then start `M`. -/
def pfxNew : Bool →
    TM2.Stmt (TM2.sumΓ M.Γ (pfxAlphabet M)) (M.Λ ⊕ Bool) (M.σ × Option (M.Γ M.k₀ ⊕ Bool))
  | false =>
    TM2.Stmt.pop (Γ := TM2.sumΓ M.Γ (pfxAlphabet M)) (Sum.inr false) (fun s o => (s.1, o))
      (TM2.Stmt.branch (fun s => s.2.isNone) (TM2.Stmt.goto fun _ => Sum.inr true)
        (TM2.Stmt.branch (fun s => pfxIsInst M s.2)
          (TM2.Stmt.push (Γ := TM2.sumΓ M.Γ (pfxAlphabet M)) (Sum.inr true)
            (fun s => pfxLetter M g₀ s.2) (TM2.Stmt.goto fun _ => Sum.inr false))
          TM2.Stmt.halt))
  | true =>
    TM2.Stmt.pop (Γ := TM2.sumΓ M.Γ (pfxAlphabet M)) (Sum.inr true)
      (fun s o => (s.1, o.map Sum.inl))
      (TM2.Stmt.branch (fun s => s.2.isNone) (TM2.Stmt.goto fun _ => Sum.inl M.main)
        (TM2.Stmt.push (Γ := TM2.sumΓ M.Γ (pfxAlphabet M)) (Sum.inl M.k₀)
          (fun s => pfxLetter M g₀ s.2) (TM2.Stmt.goto fun _ => Sum.inr true)))

/-- The program of the prefix machine: the statements of `M` at its labels `Sum.inl l`, and
`pfxNew` at the two new labels. -/
def pfxProg : M.Λ ⊕ Bool →
    TM2.Stmt (TM2.sumΓ M.Γ (pfxAlphabet M)) (M.Λ ⊕ Bool) (M.σ × Option (M.Γ M.k₀ ⊕ Bool)) :=
  TM2.liftProg M.m (pfxNew M g₀)

section Steps

variable (s : M.σ) (r : Option (M.Γ M.k₀ ⊕ Bool)) (S : ∀ k, List (M.Γ k))
  (i : List (M.Γ M.k₀ ⊕ Bool)) (t : List (M.Γ M.k₀))

/-- The first phase moves an instance letter to the spare stack. -/
theorem pfxProg_filter_inl (g : M.Γ M.k₀) :
    TM2.step (pfxProg M g₀) ⟨some (Sum.inr false), (s, r),
        TM2.liftStk S (pfxStacks M (Sum.inl g :: i) t)⟩ =
      some ⟨some (Sum.inr false), (s, some (Sum.inl g)),
        TM2.liftStk S (pfxStacks M i (g :: t))⟩ := by
  simp [TM2.step, TM2.stepAux, pfxProg, TM2.liftProg, pfxNew, pfxIsInst, pfxLetter]

/-- The first phase halts at a certificate letter, keeping it in the register. -/
theorem pfxProg_filter_inr (b : Bool) :
    TM2.step (pfxProg M g₀) ⟨some (Sum.inr false), (s, r),
        TM2.liftStk S (pfxStacks M (Sum.inr b :: i) t)⟩ =
      some ⟨none, (s, some (Sum.inr b)), TM2.liftStk S (pfxStacks M i t)⟩ := by
  simp [TM2.step, TM2.stepAux, pfxProg, TM2.liftProg, pfxNew, pfxIsInst]

/-- The first phase passes to the second when the input is exhausted. -/
theorem pfxProg_filter_nil :
    TM2.step (pfxProg M g₀) ⟨some (Sum.inr false), (s, r), TM2.liftStk S (pfxStacks M [] t)⟩ =
      some ⟨some (Sum.inr true), (s, none), TM2.liftStk S (pfxStacks M [] t)⟩ := by
  simp [TM2.step, TM2.stepAux, pfxProg, TM2.liftProg, pfxNew]

/-- The second phase moves a letter from the spare stack to the input stack of `M`. -/
theorem pfxProg_restore_cons (g : M.Γ M.k₀) :
    TM2.step (pfxProg M g₀) ⟨some (Sum.inr true), (s, r),
        TM2.liftStk S (pfxStacks M i (g :: t))⟩ =
      some ⟨some (Sum.inr true), (s, some (Sum.inl g)),
        TM2.liftStk (Function.update S M.k₀ (g :: S M.k₀)) (pfxStacks M i t)⟩ := by
  simp [TM2.step, TM2.stepAux, pfxProg, TM2.liftProg, pfxNew, pfxLetter]

/-- The second phase passes to `M` when the spare stack is empty, with the register cleared. -/
theorem pfxProg_restore_nil :
    TM2.step (pfxProg M g₀) ⟨some (Sum.inr true), (s, r), TM2.liftStk S (pfxStacks M i [])⟩ =
      some ⟨some (Sum.inl M.main), (s, none), TM2.liftStk S (pfxStacks M i [])⟩ := by
  simp [TM2.step, TM2.stepAux, pfxProg, TM2.liftProg, pfxNew]

end Steps

section Loops

variable (s : M.σ) (S : ∀ k, List (M.Γ k))

/-- The first phase moves a block of instance letters to the spare stack, one per step. -/
theorem pfxProg_filter_loop (x : List (M.Γ M.k₀)) : ∀ (r : Option (M.Γ M.k₀ ⊕ Bool))
    (i : List (M.Γ M.k₀ ⊕ Bool)) (t : List (M.Γ M.k₀)),
    ∃ r', StepsTo (TM2.step (pfxProg M g₀)) x.length
      ⟨some (Sum.inr false), (s, r), TM2.liftStk S (pfxStacks M (x.map Sum.inl ++ i) t)⟩
      ⟨some (Sum.inr false), (s, r'), TM2.liftStk S (pfxStacks M i (x.reverse ++ t))⟩ := by
  induction x with
  | nil => exact fun r i t => ⟨r, StepsTo.refl _ _⟩
  | cons g x ih =>
    intro r i t
    obtain ⟨r', h⟩ := ih (some (Sum.inl g)) i (g :: t)
    refine ⟨r', ?_⟩
    have h' := StepsTo.head (pfxProg_filter_inl M g₀ s r S (x.map Sum.inl ++ i) t g) h
    simpa using h'

/-- The second phase moves the spare stack onto the input stack of `M`, one letter per step. -/
theorem pfxProg_restore_loop (i : List (M.Γ M.k₀ ⊕ Bool)) (t : List (M.Γ M.k₀)) :
    ∀ (r : Option (M.Γ M.k₀ ⊕ Bool)) (S : ∀ k, List (M.Γ k)),
    ∃ r', StepsTo (TM2.step (pfxProg M g₀)) t.length
      ⟨some (Sum.inr true), (s, r), TM2.liftStk S (pfxStacks M i t)⟩
      ⟨some (Sum.inr true), (s, r'),
        TM2.liftStk (Function.update S M.k₀ (t.reverse ++ S M.k₀)) (pfxStacks M i [])⟩ := by
  induction t with
  | nil =>
    intro r S
    refine ⟨r, ?_⟩
    have e : Function.update S M.k₀ (([] : List (M.Γ M.k₀)).reverse ++ S M.k₀) = S := by
      simp
    rw [e]
    exact StepsTo.refl _ _
  | cons g t ih =>
    intro r S
    obtain ⟨r', h⟩ := ih (some (Sum.inl g)) (Function.update S M.k₀ (g :: S M.k₀))
    refine ⟨r', ?_⟩
    have h' := StepsTo.head (pfxProg_restore_cons M g₀ s r S i t g) h
    simpa using h'

end Loops

/-- The prefix machine of `M`: it has the stacks, labels and states of `M`, a new input stack
`Sum.inr false` for words over `M.Γ M.k₀ ⊕ Bool`, a spare stack `Sum.inr true`, two further
labels and a register; its program is `pfxProg`. The letter `g₀` is only used to make the
program total. -/
abbrev prefixMachine : FinTM2 where
  K := M.K ⊕ Bool
  kDecidableEq := inferInstance
  kFin := by
    haveI := M.kFin
    infer_instance
  k₀ := Sum.inr false
  k₁ := Sum.inl M.k₁
  Γ := TM2.sumΓ M.Γ (pfxAlphabet M)
  Λ := M.Λ ⊕ Bool
  main := Sum.inr false
  ΛFin := by
    haveI := M.ΛFin
    infer_instance
  σ := M.σ × Option (M.Γ M.k₀ ⊕ Bool)
  initialState := (M.initialState, none)
  σFin := by
    haveI := M.σFin
    haveI := M.Γk₀Fin
    infer_instance
  Γk₀Fin := by
    haveI := M.Γk₀Fin
    exact inferInstanceAs (Fintype (M.Γ M.k₀ ⊕ Bool))
  m := pfxProg M g₀

/-- The stacks of an initial configuration of `M`. -/
theorem initList_stk (x : List (M.Γ M.k₀)) :
    (initList M x).stk = Function.update (fun _ => []) M.k₀ x := by
  funext k
  by_cases h : k = M.k₀
  · subst h
    rw [Function.update_self]
    exact FinTM2.initList_stk_k₀ M x
  · rw [Function.update_of_ne h]
    exact FinTM2.initList_stk_of_ne M x h

/-- The initial configuration of the prefix machine. -/
theorem prefixMachine_initList (w : List (M.Γ M.k₀ ⊕ Bool)) :
    initList (prefixMachine M g₀) w =
      ⟨some (Sum.inr false), (M.initialState, none),
        TM2.liftStk (fun _ => []) (pfxStacks M w [])⟩ := by
  unfold initList
  congr 1
  funext k
  cases k with
  | inl k => exact FinTM2.initList_stk_of_ne (prefixMachine M g₀) w (k := Sum.inl k) (by simp)
  | inr b =>
    cases b
    · exact FinTM2.initList_stk_k₀ (prefixMachine M g₀) w
    · exact FinTM2.initList_stk_of_ne (prefixMachine M g₀) w (k := Sum.inr true) (by simp)

/-- A halting configuration of `M`, read in the prefix machine, is the halting configuration of
the prefix machine with the same output. -/
theorem prefixMachine_haltList (v : List (M.Γ M.k₁)) :
    haltList (prefixMachine M g₀) v = (haltList M v).lift none (pfxStacks M [] []) := by
  unfold haltList TM2.Cfg.lift
  congr 1
  funext k
  cases k with
  | inl k =>
    by_cases h : k = M.k₁
    · subst h
      exact (FinTM2.haltList_stk_k₁ (prefixMachine M g₀) v).trans
        (FinTM2.haltList_stk_k₁ M v).symm
    · have h' : (Sum.inl k : M.K ⊕ Bool) ≠ Sum.inl M.k₁ := fun e => h (Sum.inl_injective e)
      exact (FinTM2.haltList_stk_of_ne (prefixMachine M g₀) v (k := Sum.inl k) h').trans
        (FinTM2.haltList_stk_of_ne M v h).symm
  | inr b =>
    cases b
    · exact FinTM2.haltList_stk_of_ne (prefixMachine M g₀) v (k := Sum.inr false) (by simp)
    · exact FinTM2.haltList_stk_of_ne (prefixMachine M g₀) v (k := Sum.inr true) (by simp)

/-- On a word of instance letters alone, the prefix machine outputs what `M` outputs, after
`2 * x.length + 2` further steps. -/
theorem prefixMachine_stepsTo {x : List (M.Γ M.k₀)} {v : List (M.Γ M.k₁)} {n : ℕ}
    (h : StepsTo M.step n (initList M x) (haltList M v)) :
    StepsTo (prefixMachine M g₀).step (2 * x.length + 2 + n)
      (initList (prefixMachine M g₀) (x.map Sum.inl))
      (haltList (prefixMachine M g₀) v) := by
  rw [prefixMachine_initList, prefixMachine_haltList]
  obtain ⟨r₁, h₁⟩ := pfxProg_filter_loop M g₀ M.initialState (fun _ => []) x none [] []
  rw [List.append_nil, List.append_nil] at h₁
  have h₂ := h₁.trans (StepsTo.single (pfxProg_filter_nil M g₀ M.initialState r₁ _ _))
  obtain ⟨r₃, h₃⟩ := pfxProg_restore_loop M g₀ M.initialState [] x.reverse none (fun _ => [])
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h₃
  have h₄ := (h₂.trans h₃).trans
    (StepsTo.single (pfxProg_restore_nil M g₀ M.initialState r₃ _ _))
  have h₅ : StepsTo (TM2.step (pfxProg M g₀)) n
      ((initList M x).lift none (pfxStacks M [] []))
      ((haltList M v).lift none (pfxStacks M [] [])) :=
    TM2.stepsTo_liftProg M.m (pfxNew M g₀) none (pfxStacks M [] []) h
  have e : ((initList M x).lift none (pfxStacks M [] []) :
      TM2.Cfg (TM2.sumΓ M.Γ (pfxAlphabet M)) (M.Λ ⊕ Bool)
        (M.σ × Option (M.Γ M.k₀ ⊕ Bool))) =
      ⟨some (Sum.inl M.main), (M.initialState, none),
        TM2.liftStk (Function.update (fun _ => []) M.k₀ x) (pfxStacks M [] [])⟩ := by
    unfold TM2.Cfg.lift
    rw [initList_stk]
    rfl
  rw [e] at h₅
  have h₆ := h₄.trans h₅
  have e' : x.length + 1 + x.length + 1 + n = 2 * x.length + 2 + n := by omega
  rw [e'] at h₆
  exact h₆

/-- The run of the prefix machine on instance letters `x` followed by a certificate `c`, when
`M` outputs `v` on `x` after `n` steps: it reaches a configuration without label within
`2 * x.length + 2 + n` steps, and this configuration carries an output `v'` exactly when `c` is
empty and `v' = v`. -/
theorem prefixMachine_run {x : List (M.Γ M.k₀)} {v : List (M.Γ M.k₁)} {n : ℕ}
    (h : StepsTo M.step n (initList M x) (haltList M v)) (c : List Bool) :
    ∃ k ≤ 2 * x.length + 2 + n, ∃ cfg : (prefixMachine M g₀).Cfg, cfg.l = none ∧
      StepsTo (prefixMachine M g₀).step k
        (initList (prefixMachine M g₀) (x.map Sum.inl ++ c.map Sum.inr)) cfg ∧
      ∀ v' : List (M.Γ M.k₁), cfg = haltList (prefixMachine M g₀) v' ↔ c = [] ∧ v' = v := by
  cases c with
  | nil =>
    refine ⟨_, le_rfl, haltList (prefixMachine M g₀) v, rfl, ?_, fun v' => ?_⟩
    · rw [List.map_nil, List.append_nil]
      exact prefixMachine_stepsTo M g₀ h
    · constructor
      · intro e
        exact ⟨rfl, (FinTM2.haltList_injective (prefixMachine M g₀) e).symm⟩
      · rintro ⟨-, rfl⟩
        rfl
  | cons b c =>
    obtain ⟨r₁, h₁⟩ := pfxProg_filter_loop M g₀ M.initialState (fun _ => []) x none
      ((b :: c).map Sum.inr) []
    have h₂ := h₁.trans (StepsTo.single
      (pfxProg_filter_inr M g₀ M.initialState r₁ _ (c.map Sum.inr) _ b))
    refine ⟨x.length + 1, by omega,
      ⟨none, (M.initialState, some (Sum.inr b)),
        TM2.liftStk (fun _ => []) (pfxStacks M (c.map Sum.inr) (x.reverse ++ []))⟩,
      rfl, ?_, fun v' => ?_⟩
    · rw [prefixMachine_initList]
      exact h₂
    · refine iff_of_false (fun e => ?_) (fun e => by cases e.1)
      rw [prefixMachine_haltList] at e
      have e' := congrArg (fun cfg => (TM2.Cfg.var cfg).2) e
      cases e'

end Prefix

end Complexity.TM2

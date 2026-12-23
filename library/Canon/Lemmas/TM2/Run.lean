import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Computability.TuringMachine.Computable

/-!
# Runs of stack machines

Mathlib records a halting computation of a bundled stack machine `Turing.FinTM2` as data
(`Turing.TM2OutputsInTime`): a number of steps and an equation between iterates of the step
function. This file gives the elementary calculus of such iterates: how runs split and compose,
that a halted run is unique, and how a simulation between two step functions transports runs.
It then extends a program by stacks, labels and a state component that the old statements do not
touch, and shows that the old runs remain runs.

## Main declarations

* `StateTransition.StepsTo f n a b`: exactly `n` steps of `f` lead from `a` to `b`.
* `StateTransition.StepsTo.halt_unique`: two halted runs from one start coincide.
* `StateTransition.StepsTo.map`: a step-preserving map of configurations preserves runs.
* `Turing.FinTM2.outputsInTime_output_unique`: the output of a machine on an input is unique.
* `Turing.TM2.Stmt.lift`, `Turing.TM2.liftProg`, `Turing.TM2.stepsTo_liftProg`: a program read
  on more stacks, more labels and a larger state runs as before.
* `Turing.FinTM2.addStacks`, `Turing.FinTM2.addStacks_stepsTo`: a machine with additional idle
  stacks has the same halting runs.
* `Polynomial.eval_mono_nat`, `Polynomial.eval_le_eval_comp_nat`: polynomial time bounds are
  monotone and compose.
-/

namespace StateTransition

variable {σ σ' : Type*}

/-- `StepsTo f n a b`: starting from `a`, the partial step function `f` can be applied `n`
times in a row, and the result is `b`. -/
def StepsTo (f : σ → Option σ) (n : ℕ) (a b : σ) : Prop :=
  (flip bind f)^[n] (some a) = some b

/-- Iterating a partial step function from `none` stays at `none`. -/
theorem iterate_flip_bind_none (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

/-- Zero steps lead from `a` to `b` exactly when `a = b`. -/
theorem stepsTo_zero {f : σ → Option σ} {a b : σ} : StepsTo f 0 a b ↔ a = b := by
  simp [StepsTo]

/-- No step at all leads from a configuration to itself. -/
theorem StepsTo.refl (f : σ → Option σ) (a : σ) : StepsTo f 0 a a :=
  stepsTo_zero.2 rfl

/-- A run of `n + 1` steps is a first step followed by a run of `n` steps. -/
theorem stepsTo_succ {f : σ → Option σ} {n : ℕ} {a c : σ} :
    StepsTo f (n + 1) a c ↔ ∃ b, f a = some b ∧ StepsTo f n b c := by
  unfold StepsTo
  rw [Function.iterate_succ_apply]
  change (flip bind f)^[n] (f a) = some c ↔ _
  cases h : f a with
  | none => rw [iterate_flip_bind_none]; simp
  | some b => simp

/-- A first step followed by a run of `n` steps is a run of `n + 1` steps. -/
theorem StepsTo.head {f : σ → Option σ} {n : ℕ} {a b c : σ} (h : f a = some b)
    (h' : StepsTo f n b c) : StepsTo f (n + 1) a c :=
  stepsTo_succ.2 ⟨b, h, h'⟩

/-- Runs compose, and their lengths add. -/
theorem StepsTo.trans {f : σ → Option σ} {m n : ℕ} {a b c : σ} (h₁ : StepsTo f m a b)
    (h₂ : StepsTo f n b c) : StepsTo f (m + n) a c := by
  unfold StepsTo at *
  rw [Nat.add_comm, Function.iterate_add_apply, h₁, h₂]

/-- A single step is a run of length one. -/
theorem StepsTo.single {f : σ → Option σ} {a b : σ} (h : f a = some b) : StepsTo f 1 a b :=
  StepsTo.head h (StepsTo.refl f b)

/-- A run of `m + n` steps passes through a configuration after `m` steps. -/
theorem stepsTo_add {f : σ → Option σ} {m n : ℕ} {a c : σ} :
    StepsTo f (m + n) a c ↔ ∃ b, StepsTo f m a b ∧ StepsTo f n b c := by
  induction m generalizing a with
  | zero => simp [stepsTo_zero]
  | succ m ih =>
    rw [Nat.add_right_comm, stepsTo_succ]
    constructor
    · rintro ⟨b, hb, h⟩
      obtain ⟨b', h₁, h₂⟩ := ih.1 h
      exact ⟨b', StepsTo.head hb h₁, h₂⟩
    · rintro ⟨b', h₁, h₂⟩
      obtain ⟨b, hb, h⟩ := stepsTo_succ.1 h₁
      exact ⟨b, hb, ih.2 ⟨b', h, h₂⟩⟩

/-- The step function is deterministic: a run of a given length has one end point. -/
theorem StepsTo.unique {f : σ → Option σ} {n : ℕ} {a b b' : σ} (h : StepsTo f n a b)
    (h' : StepsTo f n a b') : b = b' := by
  unfold StepsTo at *
  rw [h] at h'
  exact Option.some.inj h'

/-- No run continues beyond a configuration on which the step function is undefined. -/
theorem StepsTo.eq_of_halted {f : σ → Option σ} {n : ℕ} {a b : σ} (ha : f a = none)
    (h : StepsTo f n a b) : n = 0 ∧ a = b := by
  cases n with
  | zero => exact ⟨rfl, stepsTo_zero.1 h⟩
  | succ n =>
    obtain ⟨c, hc, -⟩ := stepsTo_succ.1 h
    rw [ha] at hc
    cases hc

/-- Two runs from the same configuration that both end where the step function is undefined
have the same length and the same end point. -/
theorem StepsTo.halt_unique {f : σ → Option σ} {m n : ℕ} {a b b' : σ} (h : StepsTo f m a b)
    (hb : f b = none) (h' : StepsTo f n a b') (hb' : f b' = none) : m = n ∧ b = b' := by
  induction m generalizing a n with
  | zero =>
    obtain rfl := stepsTo_zero.1 h
    obtain ⟨rfl, rfl⟩ := h'.eq_of_halted hb
    exact ⟨rfl, rfl⟩
  | succ m ih =>
    obtain ⟨c, hc, hcb⟩ := stepsTo_succ.1 h
    cases n with
    | zero =>
      obtain rfl := stepsTo_zero.1 h'
      rw [hb'] at hc
      cases hc
    | succ n =>
      obtain ⟨c', hc', hcb'⟩ := stepsTo_succ.1 h'
      rw [hc] at hc'
      obtain rfl := Option.some.inj hc'
      obtain ⟨rfl, rfl⟩ := ih hcb hcb'
      exact ⟨rfl, rfl⟩

/-- A map of configurations that sends every step of `f` to a step of `g` sends every run of
`f` to a run of `g` of the same length. -/
theorem StepsTo.map {f : σ → Option σ} {g : σ' → Option σ'} (emb : σ → σ')
    (hemb : ∀ a b, f a = some b → g (emb a) = some (emb b)) {n : ℕ} {a b : σ}
    (h : StepsTo f n a b) : StepsTo g n (emb a) (emb b) := by
  induction n generalizing a with
  | zero =>
    obtain rfl := stepsTo_zero.1 h
    exact StepsTo.refl g _
  | succ n ih =>
    obtain ⟨c, hc, hcb⟩ := stepsTo_succ.1 h
    exact StepsTo.head (hemb a c hc) (ih hcb)

/-- Mathlib's `EvalsToInTime` with a definite end point is a run of bounded length. -/
theorem nonempty_evalsToInTime_iff {f : σ → Option σ} {a b : σ} {t : ℕ} :
    Nonempty (EvalsToInTime f a (some b) t) ↔ ∃ n, n ≤ t ∧ StepsTo f n a b :=
  ⟨fun ⟨h⟩ => ⟨h.steps, h.steps_le_m, h.evals_in_steps⟩, fun ⟨n, hn, h⟩ => ⟨⟨⟨n, h⟩, hn⟩⟩⟩

end StateTransition

namespace Turing.FinTM2

open StateTransition

variable (tm : FinTM2)

/-- A halting configuration of a bundled stack machine has no successor. -/
theorem step_haltList (s : List (tm.Γ tm.k₁)) : tm.step (haltList tm s) = none :=
  rfl

/-- The output word can be read off the halting configuration. -/
theorem haltList_stk_k₁ (s : List (tm.Γ tm.k₁)) : (haltList tm s).stk tm.k₁ = s := by
  simp [haltList]

/-- Distinct output words give distinct halting configurations. -/
theorem haltList_injective : Function.Injective (haltList tm) := by
  intro s s' h
  rw [← haltList_stk_k₁ tm s, ← haltList_stk_k₁ tm s', h]

/-- The input word can be read off the initial configuration. -/
theorem initList_stk_k₀ (s : List (tm.Γ tm.k₀)) : (initList tm s).stk tm.k₀ = s := by
  simp [initList]

/-- In the initial configuration every stack but the input stack is empty. -/
theorem initList_stk_of_ne (s : List (tm.Γ tm.k₀)) {k : tm.K} (hk : k ≠ tm.k₀) :
    (initList tm s).stk k = [] := by
  simp [initList, hk]

/-- In a halting configuration every stack but the output stack is empty. -/
theorem haltList_stk_of_ne (s : List (tm.Γ tm.k₁)) {k : tm.K} (hk : k ≠ tm.k₁) :
    (haltList tm s).stk k = [] := by
  simp [haltList, hk]

variable {tm}

/-- A machine outputs `l'` on `l` within `t` steps exactly when some run of at most `t` steps
leads from the initial configuration on `l` to the halting configuration with output `l'`. -/
theorem nonempty_outputsInTime_iff {l : List (tm.Γ tm.k₀)} {l' : List (tm.Γ tm.k₁)} {t : ℕ} :
    Nonempty (TM2OutputsInTime tm l (some l') t) ↔
      ∃ n, n ≤ t ∧ StepsTo tm.step n (initList tm l) (haltList tm l') :=
  nonempty_evalsToInTime_iff

/-- The output of a machine on a given input is unique, whatever the time bounds. -/
theorem outputsInTime_output_unique {l : List (tm.Γ tm.k₀)} {l₁ l₂ : List (tm.Γ tm.k₁)}
    {t₁ t₂ : ℕ} (h₁ : TM2OutputsInTime tm l (some l₁) t₁)
    (h₂ : TM2OutputsInTime tm l (some l₂) t₂) : l₁ = l₂ := by
  have e₁ : StepsTo tm.step h₁.steps (initList tm l) (haltList tm l₁) := h₁.evals_in_steps
  have e₂ : StepsTo tm.step h₂.steps (initList tm l) (haltList tm l₂) := h₂.evals_in_steps
  exact haltList_injective tm (e₁.halt_unique (step_haltList tm l₁) e₂ (step_haltList tm l₂)).2

/-- A time bound may be weakened. -/
theorem nonempty_outputsInTime_mono {l : List (tm.Γ tm.k₀)} {l' : Option (List (tm.Γ tm.k₁))}
    {t t' : ℕ} (h : Nonempty (TM2OutputsInTime tm l l' t)) (htt' : t ≤ t') :
    Nonempty (TM2OutputsInTime tm l l' t') :=
  h.elim fun h => ⟨⟨h.toEvalsTo, h.steps_le_m.trans htt'⟩⟩

end Turing.FinTM2

namespace Turing.TM2

open StateTransition

universe u

variable {K K₂ : Type*} {Γ : K → Type u} {Γ₂ : K₂ → Type u} {Λ Λ₂ σ τ : Type*}

/-- The alphabets of a machine with old stacks `K` and new stacks `K₂`. -/
abbrev sumΓ (Γ : K → Type u) (Γ₂ : K₂ → Type u) : K ⊕ K₂ → Type u
  | Sum.inl k => Γ k
  | Sum.inr k => Γ₂ k

/-- A statement of a machine with stacks `K`, labels `Λ` and states `σ`, read as a statement of
a machine with stacks `K ⊕ K₂`, labels `Λ ⊕ Λ₂` and states `σ × τ`: it acts on the old stacks
and on the first component of the state, and jumps to old labels. -/
def Stmt.lift : Stmt Γ Λ σ → Stmt (sumΓ Γ Γ₂) (Λ ⊕ Λ₂) (σ × τ)
  | push k f q => push (Sum.inl k) (fun s => f s.1) q.lift
  | peek k f q => peek (Sum.inl k) (fun s o => (f s.1 o, s.2)) q.lift
  | pop k f q => pop (Sum.inl k) (fun s o => (f s.1 o, s.2)) q.lift
  | load a q => load (fun s => (a s.1, s.2)) q.lift
  | branch p q₁ q₂ => branch (fun s => p s.1) q₁.lift q₂.lift
  | goto l => goto fun s => Sum.inl (l s.1)
  | halt => halt

/-- The stacks `S` of the old machine together with the contents `T` of the new stacks. -/
def liftStk (S : ∀ k, List (Γ k)) (T : ∀ k, List (Γ₂ k)) : ∀ k, List (sumΓ Γ Γ₂ k)
  | Sum.inl k => S k
  | Sum.inr k => T k

/-- An old stack of `liftStk S T`. -/
@[simp] theorem liftStk_inl (S : ∀ k, List (Γ k)) (T : ∀ k, List (Γ₂ k)) (k : K) :
    liftStk S T (Sum.inl k) = S k := rfl

/-- A new stack of `liftStk S T`. -/
@[simp] theorem liftStk_inr (S : ∀ k, List (Γ k)) (T : ∀ k, List (Γ₂ k)) (k : K₂) :
    liftStk S T (Sum.inr k) = T k := rfl

/-- A configuration of the old machine, read as a configuration of the new machine with second
state component `t` and contents `T` of the new stacks. -/
def Cfg.lift (t : τ) (T : ∀ k, List (Γ₂ k)) (c : Cfg Γ Λ σ) :
    Cfg (sumΓ Γ Γ₂) (Λ ⊕ Λ₂) (σ × τ) :=
  ⟨c.l.map Sum.inl, (c.var, t), liftStk c.stk T⟩

variable [DecidableEq K] [DecidableEq K₂]

/-- Updating an old stack commutes with adjoining the new stacks. -/
@[simp] theorem update_liftStk_inl (S : ∀ k, List (Γ k)) (T : ∀ k, List (Γ₂ k)) (k : K)
    (l : List (Γ k)) :
    Function.update (liftStk S T) (Sum.inl k) l = liftStk (Function.update S k l) T := by
  funext k'
  rcases k' with k' | k'
  · by_cases h : k' = k
    · subst h
      simp
    · simp [h]
  · simp

/-- Updating a new stack commutes with adjoining the new stacks. -/
@[simp] theorem update_liftStk_inr (S : ∀ k, List (Γ k)) (T : ∀ k, List (Γ₂ k)) (k : K₂)
    (l : List (Γ₂ k)) :
    Function.update (liftStk S T) (Sum.inr k) l = liftStk S (Function.update T k l) := by
  funext k'
  rcases k' with k' | k'
  · simp
  · by_cases h : k' = k
    · subst h
      simp
    · simp [h]

/-- Executing a lifted statement is executing the statement and lifting the result: the second
state component and the new stacks are not touched. -/
theorem stepAux_lift (q : Stmt Γ Λ σ) (v : σ) (t : τ) (S : ∀ k, List (Γ k))
    (T : ∀ k, List (Γ₂ k)) :
    stepAux (q.lift (Γ₂ := Γ₂) (Λ₂ := Λ₂)) (v, t) (liftStk S T) = (stepAux q v S).lift t T := by
  induction q generalizing v S with
  | push k f q ih => simp [Stmt.lift, stepAux, ih]
  | peek k f q ih => simp [Stmt.lift, stepAux, ih]
  | pop k f q ih => simp [Stmt.lift, stepAux, ih]
  | load a q ih => simp [Stmt.lift, stepAux, ih]
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [Stmt.lift, stepAux]
    cases p v
    · exact ih₂ _ _
    · exact ih₁ _ _
  | goto l => rfl
  | halt => rfl

/-- A program extended by statements `N` for new labels: the old labels carry the lifted old
statements. -/
def liftProg (M : Λ → Stmt Γ Λ σ) (N : Λ₂ → Stmt (sumΓ Γ Γ₂) (Λ ⊕ Λ₂) (σ × τ)) :
    Λ ⊕ Λ₂ → Stmt (sumΓ Γ Γ₂) (Λ ⊕ Λ₂) (σ × τ) :=
  Sum.elim (fun l => (M l).lift) N

/-- On lifted configurations the extended program steps as the old program does. -/
theorem step_liftProg (M : Λ → Stmt Γ Λ σ)
    (N : Λ₂ → Stmt (sumΓ Γ Γ₂) (Λ ⊕ Λ₂) (σ × τ)) (t : τ) (T : ∀ k, List (Γ₂ k))
    (c : Cfg Γ Λ σ) :
    step (liftProg M N) (c.lift t T) = (step M c).map (Cfg.lift t T) := by
  obtain ⟨_ | l, v, S⟩ := c
  · rfl
  · simp only [Cfg.lift, Option.map_some, step, liftProg, Sum.elim_inl]
    rw [stepAux_lift]
    rfl

/-- A run of the old program is a run of the extended program on the lifted configurations. -/
theorem stepsTo_liftProg (M : Λ → Stmt Γ Λ σ)
    (N : Λ₂ → Stmt (sumΓ Γ Γ₂) (Λ ⊕ Λ₂) (σ × τ)) (t : τ) (T : ∀ k, List (Γ₂ k))
    {n : ℕ} {c c' : Cfg Γ Λ σ} (h : StepsTo (step M) n c c') :
    StepsTo (step (liftProg M N)) n (c.lift t T) (c'.lift t T) :=
  h.map (Cfg.lift t T) fun a b hab => by rw [step_liftProg, hab]; rfl

end Turing.TM2

namespace Turing.FinTM2

open StateTransition

/-- The machine `tm` with additional stacks `K₂`, over the alphabets `Γ₂`, that it never
touches. Labels and states are those of `tm`, up to the trivial summand `Empty` and factor
`Unit` that `Turing.TM2.Stmt.lift` introduces. -/
abbrev addStacks (tm : FinTM2) {K₂ : Type} [DecidableEq K₂] [Fintype K₂] (Γ₂ : K₂ → Type) :
    FinTM2 where
  K := tm.K ⊕ K₂
  kFin := @instFintypeSum _ _ tm.kFin _
  k₀ := Sum.inl tm.k₀
  k₁ := Sum.inl tm.k₁
  Γ := TM2.sumΓ tm.Γ Γ₂
  Λ := tm.Λ ⊕ Empty
  main := Sum.inl tm.main
  ΛFin := @instFintypeSum _ _ tm.ΛFin _
  σ := tm.σ × Unit
  initialState := (tm.initialState, ())
  σFin := @instFintypeProd _ _ tm.σFin _
  Γk₀Fin := tm.Γk₀Fin
  m := TM2.liftProg tm.m Empty.elim

variable (tm : FinTM2) {K₂ : Type} [DecidableEq K₂] [Fintype K₂] (Γ₂ : K₂ → Type)

/-- The initial configuration of `tm.addStacks Γ₂` is that of `tm`, with the new stacks empty. -/
theorem addStacks_initList (w : List (tm.Γ tm.k₀)) :
    initList (tm.addStacks Γ₂) w = (initList tm w).lift () fun _ => [] := by
  have h : (initList (tm.addStacks Γ₂) w).stk =
      TM2.liftStk (initList tm w).stk fun _ => [] := by
    funext k
    rcases k with k | k
    · by_cases h : k = tm.k₀
      · subst h
        exact (initList_stk_k₀ (tm.addStacks Γ₂) w).trans (initList_stk_k₀ tm w).symm
      · exact (initList_stk_of_ne (tm.addStacks Γ₂) w fun h' => h (Sum.inl.inj h')).trans
          (initList_stk_of_ne tm w h).symm
    · exact initList_stk_of_ne (tm.addStacks Γ₂) w Sum.inr_ne_inl
  unfold TM2.Cfg.lift
  rw [← h]
  rfl

/-- The halting configurations of `tm.addStacks Γ₂` are those of `tm`, with the new stacks
empty. -/
theorem addStacks_haltList (v : List (tm.Γ tm.k₁)) :
    haltList (tm.addStacks Γ₂) v = (haltList tm v).lift () fun _ => [] := by
  have h : (haltList (tm.addStacks Γ₂) v).stk =
      TM2.liftStk (haltList tm v).stk fun _ => [] := by
    funext k
    rcases k with k | k
    · by_cases h : k = tm.k₁
      · subst h
        exact (haltList_stk_k₁ (tm.addStacks Γ₂) v).trans (haltList_stk_k₁ tm v).symm
      · exact (haltList_stk_of_ne (tm.addStacks Γ₂) v fun h' => h (Sum.inl.inj h')).trans
          (haltList_stk_of_ne tm v h).symm
    · exact haltList_stk_of_ne (tm.addStacks Γ₂) v Sum.inr_ne_inl
  unfold TM2.Cfg.lift
  rw [← h]
  rfl

/-- Every halting run of `tm` is a halting run of `tm.addStacks Γ₂`, of the same length and
with the same output. -/
theorem addStacks_stepsTo {n : ℕ} {w : List (tm.Γ tm.k₀)} {v : List (tm.Γ tm.k₁)}
    (h : StepsTo tm.step n (initList tm w) (haltList tm v)) :
    StepsTo (tm.addStacks Γ₂).step n (initList (tm.addStacks Γ₂) w)
      (haltList (tm.addStacks Γ₂) v) := by
  rw [addStacks_initList, addStacks_haltList]
  exact TM2.stepsTo_liftProg tm.m Empty.elim () (fun _ => []) h

end Turing.FinTM2

namespace Polynomial

/-- A polynomial with natural coefficients is monotone on `ℕ`. -/
theorem eval_mono_nat (p : Polynomial ℕ) : Monotone fun n : ℕ => p.eval n := by
  intro m n hmn
  simp only [Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmn i)

/-- A polynomial bound composed with a polynomial bound on its argument is a polynomial bound:
if `m ≤ q n` then `p m ≤ (p ∘ q) n`. -/
theorem eval_le_eval_comp_nat (p q : Polynomial ℕ) {m n : ℕ} (h : m ≤ q.eval n) :
    p.eval m ≤ (p.comp q).eval n := by
  rw [Polynomial.eval_comp]
  exact p.eval_mono_nat h

end Polynomial

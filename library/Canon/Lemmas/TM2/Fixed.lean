import Canon.Lemmas.TM2.Run

/-!
# Runs through a configuration that the step function returns itself

A partial step function `f` with `f c = some c` makes no progress at `c`: every run from `c`
stays at `c`, and a run that reaches `c` has no value in Mathlib's evaluation
`StateTransition.eval`. This is how a machine that waits for ever is recorded.

* `StateTransition.StepsTo.reaches`: a run of `n` steps is a run in the sense of
  `StateTransition.Reaches`.
* `StateTransition.StepsTo.eq_of_step_self`, `StateTransition.eq_of_reaches_of_step_self`: a run
  from a configuration that the step function returns itself ends there.
* `StateTransition.not_dom_eval_of_reaches_step_self`: a run that reaches such a configuration
  diverges.
-/

namespace StateTransition

variable {σ : Type*}

/-- A run of `n` steps is a run in the sense of Mathlib's `StateTransition.Reaches`. -/
theorem StepsTo.reaches {f : σ → Option σ} {n : ℕ} {a b : σ} (h : StepsTo f n a b) :
    Reaches f a b := by
  induction n generalizing a with
  | zero =>
    obtain rfl := stepsTo_zero.1 h
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    obtain ⟨c, hc, hcb⟩ := stepsTo_succ.1 h
    exact Relation.ReflTransGen.head (Option.mem_def.2 hc) (ih hcb)

/-- A run that starts where the step function returns the configuration itself never leaves
it. -/
theorem StepsTo.eq_of_step_self {f : σ → Option σ} {a : σ} {n : ℕ} {b : σ}
    (h : StepsTo f n a b) (ha : f a = some a) : b = a := by
  induction n with
  | zero => exact (stepsTo_zero.1 h).symm
  | succ n ih =>
    obtain ⟨c, hc, hcb⟩ := stepsTo_succ.1 h
    rw [ha] at hc
    obtain rfl := Option.some.inj hc
    exact ih hcb

/-- Nothing else is reached from a configuration that the step function returns itself. -/
theorem eq_of_reaches_of_step_self {f : σ → Option σ} {a b : σ} (h : Reaches f a b)
    (ha : f a = some a) : b = a := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    subst ih
    rw [Option.mem_def, ha] at hbc
    exact (Option.some.inj hbc).symm

/-- A run that reaches a configuration which the step function returns itself has no value in
Mathlib's evaluation `StateTransition.eval`: it never halts. -/
theorem not_dom_eval_of_reaches_step_self {f : σ → Option σ} {a c : σ} (h : Reaches f a c)
    (hc : f c = some c) : ¬ (eval f a).Dom := by
  intro hd
  rw [reaches_eval h] at hd
  obtain ⟨hreach, hnone⟩ := mem_eval.1 (Part.get_mem hd)
  rw [eq_of_reaches_of_step_self hreach hc, hc] at hnone
  cases hnone

end StateTransition

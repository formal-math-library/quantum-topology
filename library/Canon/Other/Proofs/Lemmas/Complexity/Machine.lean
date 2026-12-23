import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Computability.TuringMachine.Computable

/-!
# Steps of bundled Turing machines

General facts on runs of `Turing.FinTM2`: transporting runs along maps of configurations, and the
bound on the length of an output by the number of steps.
-/

namespace Canon.Complexity

open Turing StateTransition

/-- Once a step function has returned `none`, so do all further iterations. -/
theorem iterate_bind_none {σ : Type*} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

/-- A run is transported along a map that commutes with single steps. -/
theorem iterate_bind_map {σ τ : Type*} {f : σ → Option σ} {g : τ → Option τ} (φ : σ → τ)
    (hφ : ∀ a b, f a = some b → g (φ a) = some (φ b)) {n : ℕ} {a b : σ}
    (h : (flip bind f)^[n] (some a) = some b) :
    (flip bind g)^[n] (some (φ a)) = some (φ b) := by
  induction n generalizing a with
  | zero => simp_all
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind f)^[n] (f a) = some b at h
    change (flip bind g)^[n] (g (φ a)) = some (φ b)
    cases hfa : f a with
    | none => rw [hfa, iterate_bind_none] at h; exact absurd h (by simp)
    | some c =>
      rw [hfa] at h
      rw [hφ a c hfa]
      exact ih h

/-- A single step as a timed run. -/
def evalsToInTimeStep {σ : Type*} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, h⟩, le_rfl⟩

/-- A timed run with a larger bound. -/
def evalsToInTimeMono {σ : Type*} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : EvalsToInTime f a b m) (hm : m ≤ m') : EvalsToInTime f a b m' :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hm⟩

/-- Polynomials with natural coefficients are monotone. -/
theorem monotone_eval_nat (p : Polynomial ℕ) : Monotone fun n => p.eval n := by
  intro a b h
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

section pushes

variable {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}

/-- The largest number of symbols that a statement pushes. -/
def pushes : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q₁ q₂ => max (pushes q₁) (pushes q₂)
  | .goto _ => 0
  | .halt => 0

theorem length_stk_stepAux_le (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + pushes q := by
  induction q generalizing v S with
  | push j f q ih =>
    simp only [TM2.stepAux, pushes]
    refine (ih _ _).trans ?_
    rcases eq_or_ne k j with rfl | h
    · simp
      omega
    · simp [Function.update_of_ne h]
  | peek j f q ih => exact ih _ _
  | pop j f q ih =>
    simp only [TM2.stepAux, pushes]
    refine (ih _ _).trans ?_
    rcases eq_or_ne k j with rfl | h
    · simp
    · simp [Function.update_of_ne h]
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, pushes]
    cases f v
    · exact (ih₂ _ _).trans (by omega)
    · exact (ih₁ _ _).trans (by omega)
  | goto f => simp [pushes]
  | halt => simp [pushes]

theorem length_stk_iterate_le (M : Λ → TM2.Stmt Γ Λ σ) {c : ℕ} (hc : ∀ l, pushes (M l) ≤ c)
    (k : K) {n : ℕ} {a b : TM2.Cfg Γ Λ σ}
    (h : (flip bind (TM2.step M))^[n] (some a) = some b) :
    (b.stk k).length ≤ (a.stk k).length + c * n := by
  induction n generalizing a with
  | zero => simp_all
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    change (flip bind (TM2.step M))^[n] (TM2.step M a) = some b at h
    obtain ⟨_ | l, v, S⟩ := a
    · rw [TM2.step, iterate_bind_none] at h
      exact absurd h (by simp)
    · rw [TM2.step] at h
      have h₁ := ih h
      have h₂ := length_stk_stepAux_le (M l) v S k
      have h₃ := hc l
      rw [Nat.mul_succ]
      dsimp only at h₂ ⊢
      omega

end pushes

/-- The length of the output of a machine grows at most linearly with its number of steps. -/
theorem exists_output_length_le (tm : FinTM2) :
    ∃ c : ℕ, ∀ (l : List (tm.Γ tm.k₀)) (l' : List (tm.Γ tm.k₁)) (m : ℕ),
      TM2OutputsInTime tm l (some l') m → l'.length ≤ l.length + c * m := by
  let _ := tm.ΛFin
  refine ⟨Finset.univ.sup fun l => pushes (tm.m l), fun l l' m h => ?_⟩
  have h₁ := length_stk_iterate_le tm.m
    (fun j => Finset.le_sup (f := fun l => pushes (tm.m l)) (Finset.mem_univ j)) tm.k₁
    h.evals_in_steps
  have h₂ : (haltList tm l').stk tm.k₁ = l' := by simp [haltList]
  have h₃ : ∀ k, ((initList tm l).stk k).length ≤ l.length := by
    intro k
    rcases eq_or_ne k tm.k₀ with rfl | h
    · simp [initList]
    · simp [initList, h]
  rw [h₂] at h₁
  exact h₁.trans (add_le_add (h₃ _) (Nat.mul_le_mul_left _ h.steps_le_m))

/-- The unary code of a number consists of that many bits. -/
theorem unaryEncodeNat_eq_replicate (n : ℕ) :
    Computability.unaryEncodeNat n = List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Computability.unaryEncodeNat, ih, List.replicate_succ]

end Canon.Complexity

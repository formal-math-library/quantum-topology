/-
Programs for partial recursive functions on stack machines with finitely many labels.
-/
import Canon.Complexity.Basic
import Canon.Lemmas.TM2.Run
import Mathlib.Computability.TuringMachine.ToPartrec

/-!
# Partial recursive functions on bundled stack machines

Mathlib translates every code for a partial recursive function to a program for a machine with four
stacks, whose labels lie in an infinite type, only finitely many of them being reached.  The program
is read on the labels that it reaches: this gives a bundled machine `Turing.FinTM2`.

## Main definitions

* `Turing.TM2.Stmt.relabel r`: a statement with its labels renamed.
* `Turing.ToPartrec.Code.machine c`: the machine of the code `c`.

## Main results

* `Turing.ToPartrec.Code.exists_outputsWithin_machine`: it computes the function of the code.
-/

/-- A configuration that is reached is reached in some number of steps. -/
theorem StateTransition.exists_stepsTo {σ : Type*} {f : σ → Option σ} {a b : σ}
    (h : Reaches f a b) : ∃ n, StepsTo f n a b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .refl _ _⟩
  | head h _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .head h hn⟩

namespace Turing.TM2

open StateTransition

variable {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ Λ' σ : Type*} (r : Λ → Λ')

/-- A statement with its labels renamed. -/
def Stmt.relabel : Stmt Γ Λ σ → Stmt Γ Λ' σ
  | .push k f q => .push k f (relabel q)
  | .peek k f q => .peek k f (relabel q)
  | .pop k f q => .pop k f (relabel q)
  | .load a q => .load a (relabel q)
  | .branch p q₁ q₂ => .branch p (relabel q₁) (relabel q₂)
  | .goto l => .goto fun s => r (l s)
  | .halt => .halt

omit [DecidableEq K] in
/-- A configuration with its label renamed. -/
def Cfg.relabel (c : Cfg Γ Λ σ) : Cfg Γ Λ' σ :=
  ⟨c.l.map r, c.var, c.stk⟩

/-- A statement with renamed labels does the same. -/
theorem stepAux_relabel (q : Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    stepAux (q.relabel r) v S = (stepAux q v S).relabel r := by
  induction q generalizing v S with
  | push k f q ih => exact ih _ _
  | peek k f q ih => exact ih _ _
  | pop k f q ih => exact ih _ _
  | load a q ih => exact ih _ _
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [Stmt.relabel, stepAux]
    cases p v
    · exact ih₂ _ _
    · exact ih₁ _ _
  | goto l => rfl
  | halt => rfl

/-- A program whose labels lie in a finite set, read on this set, runs as before. -/
theorem stepsTo_relabel [Inhabited Λ] {M : Λ → Stmt Γ Λ σ} {S : Finset Λ} (hS : Supports M S)
    (r : Λ → S) (hr : ∀ s : S, r s = s) {n : ℕ} {c c' : Cfg Γ Λ σ} (hc : c.l ∈ Finset.insertNone S)
    (h : StepsTo (step M) n c c') :
    StepsTo (step fun s : S => (M s).relabel r) n (c.relabel r) (c'.relabel r) := by
  induction n generalizing c with
  | zero => rw [stepsTo_zero] at h ⊢; rw [h]
  | succ n ih =>
    obtain ⟨d, hd, hd'⟩ := stepsTo_succ.1 h
    refine .head ?_ (ih (step_supports M hS hd hc) hd')
    obtain ⟨_ | l, v, T⟩ := c
    · cases hd
    · have hl : l ∈ S := Finset.some_mem_insertNone.1 hc
      have e : (r l : Λ) = l := congrArg Subtype.val (hr ⟨l, hl⟩)
      cases hd
      change some (stepAux ((M (r l)).relabel r) v T) = _
      rw [e, stepAux_relabel]

end Turing.TM2

namespace Turing.ToPartrec.Code

open PartrecToTM2
open StateTransition (StepsTo stepsTo_succ)

local instance : Fintype K' :=
  ⟨{.main, .rev, .aux, .stack}, fun k => by cases k <;> simp⟩

/-- The machine with four stacks that carries out the code `c`. -/
noncomputable def machine (c : Code) : TM2ComputableAux Γ' Γ' where
  tm :=
    { K := K'
      k₀ := .main
      k₁ := .main
      Γ := fun _ => Γ'
      Λ := codeSupp c .halt
      main := ⟨trNormal c .halt, codeSupp_self _ _ (trStmts₁_self _)⟩
      σ := Option Γ'
      initialState := none
      Γk₀Fin := inferInstanceAs (Fintype Γ')
      m := fun s => (tr s).relabel fun l => if h : l ∈ codeSupp c .halt then ⟨l, h⟩ else
        ⟨trNormal c .halt, codeSupp_self _ _ (trStmts₁_self _)⟩ }
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

/-- The machine of a code computes the function of the code, lists of numbers being written in
binary notation. -/
theorem exists_outputsWithin_machine {c : Code} {v w : List ℕ} (h : w ∈ c.eval v) :
    ∃ t, Complexity.OutputsWithin c.machine (trList v) (trList w) t := by
  have h₁ : halt w ∈ StateTransition.eval (TM2.step tr) (init c v) := by
    rw [tr_eval]
    exact Part.mem_map halt h
  obtain ⟨n, hn⟩ := StateTransition.exists_stepsTo (StateTransition.mem_eval.1 h₁).1
  let _ : Inhabited Λ' := ⟨trNormal c .halt⟩
  have hc : trNormal c .halt ∈ codeSupp c .halt := codeSupp_self _ _ (trStmts₁_self _)
  have h₂ := TM2.stepsTo_relabel (tr_supports c .halt)
    (fun l => if h : l ∈ codeSupp c .halt then ⟨l, h⟩ else ⟨_, hc⟩) (fun s => dif_pos s.2)
    (Finset.some_mem_insertNone.2 hc) hn
  refine ⟨n, FinTM2.nonempty_outputsInTime_iff.2 ⟨n, le_rfl, ?_⟩⟩
  refine (congrArg₂ (StepsTo _ n) ?_ ?_).mpr h₂
  · rw [show (trList v).map c.machine.inputAlphabet.invFun = trList v from List.map_id _]
    refine TM2.Cfg.mk.congr_simp _ _ (congrArg some (dif_pos hc).symm) _ _ rfl _ _
      (funext fun k => ?_)
    cases k <;> rfl
  · rw [show (trList w).map c.machine.outputAlphabet.invFun = trList w from List.map_id _]
    refine TM2.Cfg.mk.congr_simp _ _ rfl _ _ rfl _ _ (funext fun k => ?_)
    cases k <;> rfl

end Turing.ToPartrec.Code

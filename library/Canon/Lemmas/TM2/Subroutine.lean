import Canon.Lemmas.TM2.Run

/-!
# Statements of a stack machine run as a subroutine

Statements of a stack machine that is a part of a larger one: they act on some of the stacks and on
one component of the state of the larger machine, and where they halt, the larger machine goes on.
With them machines are run one after the other (`Turing.FinTM2.seqMachine`), and one machine answers
the queries of another (`Complexity.compMachine`).

* `Turing.TM2.Stmt.pushCases`: push the letter that a register holds, if it holds one.
* `Turing.TM2.Stmt.sub`, `Turing.TM2.stepAux_sub`: a statement run as a subroutine.
-/

namespace Turing.TM2

section PushCases

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

open Classical in
/-- Push the letter held by a register, by a cascade of tests, one for each letter of a list: if
the register holds a letter `γ` of the list, push `γ` on the stack `k` and go on with `q`;
otherwise go on with `r`. No default letter is needed. -/
noncomputable def Stmt.pushCases (k : K) (reg : σ → Option (Γ k)) (q r : Stmt Γ Λ σ) :
    List (Γ k) → Stmt Γ Λ σ
  | [] => r
  | γ :: L =>
    Stmt.branch (fun s => decide (reg s = some γ)) (Stmt.push k (fun _ => γ) q)
      (pushCases k reg q r L)

/-- If the register holds a letter of the list, the letter is pushed. -/
theorem stepAux_pushCases_some (k : K) (reg : σ → Option (Γ k)) (q r : Stmt Γ Λ σ)
    {L : List (Γ k)} {s : σ} {γ : Γ k} (h : reg s = some γ) (hγ : γ ∈ L)
    (S : ∀ k, List (Γ k)) :
    stepAux (Stmt.pushCases k reg q r L) s S = stepAux q s (Function.update S k (γ :: S k)) := by
  induction L with
  | nil => cases hγ
  | cons γ' L ih =>
    by_cases e : γ' = γ
    · subst e
      simp [Stmt.pushCases, stepAux, h]
    · have hγ' : γ ∈ L := by
        rcases List.mem_cons.1 hγ with rfl | h'
        · exact absurd rfl e
        · exact h'
      have : ¬ reg s = some γ' := fun h' => e (Option.some.inj (h'.symm.trans h))
      simp [Stmt.pushCases, stepAux, this, ih hγ']

/-- If the register holds no letter, the statement goes on with `r`. -/
theorem stepAux_pushCases_none (k : K) (reg : σ → Option (Γ k)) (q r : Stmt Γ Λ σ)
    (L : List (Γ k)) {s : σ} (h : reg s = none) (S : ∀ k, List (Γ k)) :
    stepAux (Stmt.pushCases k reg q r L) s S = stepAux r s S := by
  induction L with
  | nil => rfl
  | cons γ' L ih => simp [Stmt.pushCases, stepAux, h, ih]

end PushCases

section Sub

variable {K₁ K₂ K₃ : Type} [DecidableEq K₁] [DecidableEq K₂] [DecidableEq K₃] {Γ₁ : K₁ → Type}
  {Γ₂ : K₂ → Type} {Γ₃ : K₃ → Type} {Λ₂ Λ' σ₁ σ₂ ρ : Type}

/-- A statement of a machine, read as a statement of a subroutine of a larger machine: it acts on
the middle stacks and on the middle component of the state, its labels are renamed by `lab`, and
where it halts the larger machine goes on at the label `ret`. -/
def Stmt.sub (ret : Λ') (lab : Λ₂ → Λ') :
    Stmt Γ₂ Λ₂ σ₂ → Stmt (sumΓ Γ₁ (sumΓ Γ₂ Γ₃)) Λ' (σ₁ × σ₂ × ρ)
  | Stmt.push k f q => Stmt.push (Sum.inr (Sum.inl k)) (fun s => f s.2.1) (sub ret lab q)
  | Stmt.peek k f q =>
    Stmt.peek (Sum.inr (Sum.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (sub ret lab q)
  | Stmt.pop k f q =>
    Stmt.pop (Sum.inr (Sum.inl k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (sub ret lab q)
  | Stmt.load a q => Stmt.load (fun s => (s.1, a s.2.1, s.2.2)) (sub ret lab q)
  | Stmt.branch p q₁ q₂ => Stmt.branch (fun s => p s.2.1) (sub ret lab q₁) (sub ret lab q₂)
  | Stmt.goto l => Stmt.goto fun s => lab (l s.2.1)
  | Stmt.halt => Stmt.goto fun _ => ret

/-- Executing a statement as a subroutine is executing the statement on the middle stacks and
the middle component of the state. -/
theorem stepAux_sub (ret : Λ') (lab : Λ₂ → Λ') (q : Stmt Γ₂ Λ₂ σ₂) (s₁ : σ₁) (s₂ : σ₂) (r : ρ)
    (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) (T : ∀ k, List (Γ₃ k)) :
    stepAux (q.sub (Γ₁ := Γ₁) (Γ₃ := Γ₃) (σ₁ := σ₁) (ρ := ρ) ret lab) (s₁, s₂, r)
        (liftStk S₁ (liftStk S₂ T)) =
      ⟨some ((stepAux q s₂ S₂).l.elim ret lab), (s₁, (stepAux q s₂ S₂).var, r),
        liftStk S₁ (liftStk (stepAux q s₂ S₂).stk T)⟩ := by
  induction q generalizing s₂ S₂ with
  | push k f q ih => simp [Stmt.sub, stepAux, ih]
  | peek k f q ih => simp [Stmt.sub, stepAux, ih]
  | pop k f q ih => simp [Stmt.sub, stepAux, ih]
  | load a q ih => simp [Stmt.sub, stepAux, ih]
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [Stmt.sub, stepAux]
    cases p s₂
    · exact ih₂ _ _
    · exact ih₁ _ _
  | goto l => rfl
  | halt => rfl

end Sub

end Turing.TM2

import Canon.Lemmas.TM2.Run
import Mathlib.Data.Countable.Basic
import Mathlib.Tactic.DeriveCountable
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Stack machines compute countably many functions

A bundled stack machine `Turing.FinTM2` has finite sets of stacks, labels and states and a finite
input alphabet, but the alphabets of its other stacks are arbitrary types. Still, only finitely
many letters can ever be pushed, so every machine behaves like a machine whose stacks, labels,
states and letters are numbers below given bounds. There are countably many such machines, hence
countably many functions computed by machines.
-/

namespace Turing.TM2

open StateTransition

section Translate

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- The letters that a statement can push, each with its stack. -/
def Stmt.pushed : Stmt Γ Λ σ → Set (Σ k, Γ k)
  | .push k g q => Set.range (fun s => (⟨k, g s⟩ : Σ k, Γ k)) ∪ pushed q
  | .peek _ _ q => pushed q
  | .pop _ _ q => pushed q
  | .load _ q => pushed q
  | .branch _ q₁ q₂ => pushed q₁ ∪ pushed q₂
  | .goto _ => ∅
  | .halt => ∅

omit [DecidableEq K] in
/-- A statement over a finite set of states can push finitely many letters. -/
theorem Stmt.finite_pushed [Finite σ] (q : Stmt Γ Λ σ) : q.pushed.Finite := by
  induction q with
  | push k g q ih => exact (Set.finite_range _).union ih
  | peek k f q ih => exact ih
  | pop k f q ih => exact ih
  | load a q ih => exact ih
  | branch f q₁ q₂ ih₁ ih₂ => exact ih₁.union ih₂
  | goto f => exact Set.finite_empty
  | halt => exact Set.finite_empty

variable {K' : Type} [DecidableEq K'] {A Λ' σ' : Type}
  (eK : K ≃ K') (eΛ : Λ ≃ Λ') (eσ : σ ≃ σ') (enc : (Σ k, Γ k) → A) (dec : ∀ k, A → Option (Γ k))

/-- The translation of a statement along renamings of the stacks, labels and states, onto one
alphabet `A` for all stacks: a letter `γ` of stack `k` is written `enc ⟨k, γ⟩`, and a letter `a`
is read on stack `k` as `dec k a`. -/
def Stmt.translate : Stmt Γ Λ σ → Stmt (fun _ : K' => A) Λ' σ'
  | .push k g q => .push (eK k) (fun s => enc ⟨k, g (eσ.symm s)⟩) (translate q)
  | .peek k f q => .peek (eK k) (fun s o => eσ (f (eσ.symm s) (o.bind (dec k)))) (translate q)
  | .pop k f q => .pop (eK k) (fun s o => eσ (f (eσ.symm s) (o.bind (dec k)))) (translate q)
  | .load f q => .load (fun s => eσ (f (eσ.symm s))) (translate q)
  | .branch p q₁ q₂ => .branch (fun s => p (eσ.symm s)) (translate q₁) (translate q₂)
  | .goto f => .goto (fun s => eΛ (f (eσ.symm s)))
  | .halt => .halt

/-- The translation of the contents of the stacks. -/
def translateStk (S : ∀ k, List (Γ k)) (k' : K') : List A :=
  (S (eK.symm k')).map fun γ => enc ⟨eK.symm k', γ⟩

/-- The translation of a configuration. -/
def Cfg.translate (c : Cfg Γ Λ σ) : Cfg (fun _ : K' => A) Λ' σ' :=
  ⟨c.l.map eΛ, eσ c.var, translateStk eK enc c.stk⟩

omit [DecidableEq K] [DecidableEq K'] in
theorem translateStk_apply (S : ∀ k, List (Γ k)) (k : K) :
    translateStk eK enc S (eK k) = (S k).map fun γ => enc ⟨k, γ⟩ := by
  have h : ∀ j, j = k →
      ((S j).map fun γ => enc ⟨j, γ⟩) = (S k).map fun γ => enc ⟨k, γ⟩ := by
    rintro j rfl
    rfl
  exact h _ (eK.symm_apply_apply k)

theorem translateStk_update (S : ∀ k, List (Γ k)) (k : K) (l : List (Γ k)) :
    translateStk eK enc (Function.update S k l) =
      Function.update (translateStk eK enc S) (eK k) (l.map fun γ => enc ⟨k, γ⟩) := by
  funext k'
  by_cases h : k' = eK k
  · subst h
    rw [translateStk_apply, Function.update_self, Function.update_self]
  · have h' : eK.symm k' ≠ k := fun e => h (by rw [← e, eK.apply_symm_apply])
    rw [Function.update_of_ne h]
    unfold translateStk
    rw [Function.update_of_ne h']

/-- All letters on the stacks `S` lie in the set `P`. -/
def StkIn (P : Set (Σ k, Γ k)) (S : ∀ k, List (Γ k)) : Prop :=
  ∀ k, ∀ γ ∈ S k, (⟨k, γ⟩ : Σ k, Γ k) ∈ P

theorem StkIn.update {P : Set (Σ k, Γ k)} {S : ∀ k, List (Γ k)} (hS : StkIn P S) (k : K)
    {l : List (Γ k)} (hl : ∀ γ ∈ l, (⟨k, γ⟩ : Σ k, Γ k) ∈ P) : StkIn P (Function.update S k l) := by
  intro j γ hγ
  by_cases h : j = k
  · subst h
    rw [Function.update_self] at hγ
    exact hl γ hγ
  · rw [Function.update_of_ne h] at hγ
    exact hS j γ hγ

variable {eK eΛ eσ enc dec} {P : Set (Σ k, Γ k)}

omit [DecidableEq K] [DecidableEq K'] in
theorem head?_translateStk (hdec : ∀ x ∈ P, dec x.1 (enc x) = some x.2) {S : ∀ k, List (Γ k)}
    (hS : StkIn P S) (k : K) :
    ((translateStk eK enc S (eK k)).head?.bind (dec k)) = (S k).head? := by
  rw [translateStk_apply]
  have := hS k
  cases h : S k with
  | nil => rfl
  | cons γ l =>
    rw [h] at this
    simpa using hdec ⟨k, γ⟩ (this γ (by simp))

/-- Carrying out a translated statement on translated stacks gives the translated result, as
long as the letters on the stacks and the letters that the statement pushes are read back
correctly. -/
theorem stepAux_translate (hdec : ∀ x ∈ P, dec x.1 (enc x) = some x.2) (q : Stmt Γ Λ σ)
    (hq : q.pushed ⊆ P) (s : σ) (S : ∀ k, List (Γ k)) (hS : StkIn P S) :
    stepAux (q.translate eK eΛ eσ enc dec) (eσ s) (translateStk eK enc S) =
        (stepAux q s S).translate eK eΛ eσ enc ∧ StkIn P (stepAux q s S).stk := by
  induction q generalizing s S with
  | push k g q ih =>
    have hS' : StkIn P (Function.update S k (g s :: S k)) := by
      refine hS.update k fun γ hγ => ?_
      rcases List.mem_cons.1 hγ with rfl | hγ
      · exact hq (Or.inl ⟨s, rfl⟩)
      · exact hS k γ hγ
    have := ih (fun x hx => hq (Or.inr hx)) s _ hS'
    rw [translateStk_update] at this
    simpa [Stmt.translate, stepAux, translateStk_apply] using this
  | peek k f q ih =>
    have := ih hq (f s (S k).head?) S hS
    simpa [Stmt.translate, stepAux, head?_translateStk hdec hS] using this
  | pop k f q ih =>
    have hS' : StkIn P (Function.update S k (S k).tail) :=
      hS.update k fun γ hγ => hS k γ (List.mem_of_mem_tail hγ)
    have := ih hq (f s (S k).head?) _ hS'
    rw [translateStk_update, List.map_tail, ← translateStk_apply eK] at this
    simp only [Stmt.translate, stepAux, Equiv.symm_apply_apply, head?_translateStk hdec hS]
    exact this
  | load a q ih =>
    have := ih hq (a s) S hS
    simpa [Stmt.translate, stepAux] using this
  | branch p q₁ q₂ ih₁ ih₂ =>
    have h₁ := ih₁ (fun x hx => hq (Or.inl hx)) s S hS
    have h₂ := ih₂ (fun x hx => hq (Or.inr hx)) s S hS
    simp only [Stmt.translate, stepAux, Equiv.symm_apply_apply]
    cases p s
    · exact h₂
    · exact h₁
  | goto f => exact ⟨by simp [Stmt.translate, stepAux, Cfg.translate], hS⟩
  | halt => exact ⟨by simp [Stmt.translate, stepAux, Cfg.translate], hS⟩

/-- A step of a program is a step of the translated program. -/
theorem step_translate (hdec : ∀ x ∈ P, dec x.1 (enc x) = some x.2) (M : Λ → Stmt Γ Λ σ)
    (hM : ∀ l, (M l).pushed ⊆ P) {c c' : Cfg Γ Λ σ} (hc : StkIn P c.stk)
    (h : step M c = some c') :
    step (fun l' => (M (eΛ.symm l')).translate eK eΛ eσ enc dec) (c.translate eK eΛ eσ enc) =
        some (c'.translate eK eΛ eσ enc) ∧ StkIn P c'.stk := by
  obtain ⟨l, s, S⟩ := c
  cases l with
  | none => cases h
  | some l =>
    obtain rfl : stepAux (M l) s S = c' := Option.some.inj h
    have := stepAux_translate (eK := eK) (eΛ := eΛ) (eσ := eσ) hdec (M l) (hM l) s S hc
    exact ⟨by simp [Cfg.translate, step, this.1], this.2⟩

/-- A run of a program is a run of the translated program. -/
theorem stepsTo_translate (hdec : ∀ x ∈ P, dec x.1 (enc x) = some x.2) (M : Λ → Stmt Γ Λ σ)
    (hM : ∀ l, (M l).pushed ⊆ P) {n : ℕ} {c d : Cfg Γ Λ σ} (hc : StkIn P c.stk)
    (h : StepsTo (step M) n c d) :
    StepsTo (step fun l' => (M (eΛ.symm l')).translate eK eΛ eσ enc dec) n
      (c.translate eK eΛ eσ enc) (d.translate eK eΛ eσ enc) := by
  induction n generalizing c with
  | zero =>
    obtain rfl := stepsTo_zero.1 h
    exact StepsTo.refl _ _
  | succ n ih =>
    obtain ⟨c', hc', hcd⟩ := stepsTo_succ.1 h
    obtain ⟨h₁, h₂⟩ := step_translate (eK := eK) (eΛ := eΛ) (eσ := eσ) hdec M hM hc hc'
    exact StepsTo.head h₁ (ih h₂ hcd)

/-- The translated program stops exactly where the program stops. -/
theorem step_translate_eq (hdec : ∀ x ∈ P, dec x.1 (enc x) = some x.2) (M : Λ → Stmt Γ Λ σ)
    (hM : ∀ l, (M l).pushed ⊆ P) {c : Cfg Γ Λ σ} (hc : StkIn P c.stk) :
    step (fun l' => (M (eΛ.symm l')).translate eK eΛ eσ enc dec) (c.translate eK eΛ eσ enc) =
      (step M c).map (Cfg.translate eK eΛ eσ enc) := by
  cases h : step M c with
  | none =>
    obtain ⟨l, s, S⟩ := c
    cases l with
    | none => rfl
    | some l => cases h
  | some c' => exact (step_translate hdec M hM hc h).1

/-- A run of the translated program from a translated configuration is the translation of a run
of the program. -/
theorem exists_stepsTo_of_stepsTo_translate (hdec : ∀ x ∈ P, dec x.1 (enc x) = some x.2)
    (M : Λ → Stmt Γ Λ σ) (hM : ∀ l, (M l).pushed ⊆ P) {n : ℕ} {c : Cfg Γ Λ σ}
    {d' : Cfg (fun _ : K' => A) Λ' σ'} (hc : StkIn P c.stk)
    (h : StepsTo (step fun l' => (M (eΛ.symm l')).translate eK eΛ eσ enc dec) n
      (c.translate eK eΛ eσ enc) d') :
    ∃ d, StepsTo (step M) n c d ∧ d.translate eK eΛ eσ enc = d' := by
  induction n generalizing c with
  | zero => exact ⟨c, StepsTo.refl _ _, stepsTo_zero.1 h⟩
  | succ n ih =>
    obtain ⟨e', he', hed⟩ := stepsTo_succ.1 h
    rw [step_translate_eq hdec M hM hc] at he'
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 he'
    obtain ⟨d, hd, hdd⟩ := ih (step_translate (eK := eK) (eΛ := eΛ) (eσ := eσ) hdec M hM hc he).2
      hed
    exact ⟨d, StepsTo.head he hd, hdd⟩

end Translate

section NormalForm

/-- Statements on numbered stacks, labels, states and letters, as an inductive type of its own:
a countable type. -/
inductive NStmt (nK nA nΛ nσ : ℕ) : Type
  | push (k : Fin nK) (g : Fin nσ → Fin nA) (q : NStmt nK nA nΛ nσ)
  | peek (k : Fin nK) (f : Fin nσ → Option (Fin nA) → Fin nσ) (q : NStmt nK nA nΛ nσ)
  | pop (k : Fin nK) (f : Fin nσ → Option (Fin nA) → Fin nσ) (q : NStmt nK nA nΛ nσ)
  | load (a : Fin nσ → Fin nσ) (q : NStmt nK nA nΛ nσ)
  | branch (p : Fin nσ → Bool) (q₁ q₂ : NStmt nK nA nΛ nσ)
  | goto (f : Fin nσ → Fin nΛ)
  | halt
  deriving Countable

/-- A statement on numbered stacks, labels, states and letters, read in `Turing.TM2.NStmt`. -/
def Stmt.toNStmt {nK nA nΛ nσ : ℕ} :
    Stmt (fun _ : Fin nK => Fin nA) (Fin nΛ) (Fin nσ) → NStmt nK nA nΛ nσ
  | .push k g q => .push k g (toNStmt q)
  | .peek k f q => .peek k f (toNStmt q)
  | .pop k f q => .pop k f (toNStmt q)
  | .load a q => .load a (toNStmt q)
  | .branch p q₁ q₂ => .branch p (toNStmt q₁) (toNStmt q₂)
  | .goto f => .goto f
  | .halt => .halt

theorem Stmt.toNStmt_injective {nK nA nΛ nσ : ℕ} :
    Function.Injective (Stmt.toNStmt (nK := nK) (nA := nA) (nΛ := nΛ) (nσ := nσ)) := by
  intro q
  induction q with
  | push k g q ih =>
    intro q' h
    cases q' <;> simp only [Stmt.toNStmt, NStmt.push.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    rw [ih h]
  | peek k f q ih =>
    intro q' h
    cases q' <;> simp only [Stmt.toNStmt, NStmt.peek.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    rw [ih h]
  | pop k f q ih =>
    intro q' h
    cases q' <;> simp only [Stmt.toNStmt, NStmt.pop.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    rw [ih h]
  | load a q ih =>
    intro q' h
    cases q' <;> simp only [Stmt.toNStmt, NStmt.load.injEq, reduceCtorEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [ih h]
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro q' h
    cases q' <;> simp only [Stmt.toNStmt, NStmt.branch.injEq, reduceCtorEq] at h
    obtain ⟨rfl, h₁, h₂⟩ := h
    rw [ih₁ h₁, ih₂ h₂]
  | goto f =>
    intro q' h
    cases q' <;> simp only [Stmt.toNStmt, NStmt.goto.injEq, reduceCtorEq] at h
    rw [h]
  | halt =>
    intro q' h
    cases q' <;> simp only [Stmt.toNStmt, reduceCtorEq] at h
    rfl

instance {nK nA nΛ nσ : ℕ} : Countable (Stmt (fun _ : Fin nK => Fin nA) (Fin nΛ) (Fin nσ)) :=
  Stmt.toNStmt_injective.countable

/-- A program on numbered stacks, labels, states and letters, with its input and output stacks,
its first label and state, and the letters that stand for the letters of two alphabets `Γ₀` (of
the input) and `Γ₁` (of the output). -/
structure NormalForm (Γ₀ Γ₁ : Type) where
  /-- The number of stacks. -/
  nK : ℕ
  /-- The number of letters. -/
  nA : ℕ
  /-- The number of labels. -/
  nΛ : ℕ
  /-- The number of states. -/
  nσ : ℕ
  /-- The input stack. -/
  k₀ : Fin nK
  /-- The output stack. -/
  k₁ : Fin nK
  /-- The first label. -/
  main : Fin nΛ
  /-- The first state. -/
  init : Fin nσ
  /-- The program. -/
  m : Fin nΛ → Stmt (fun _ : Fin nK => Fin nA) (Fin nΛ) (Fin nσ)
  /-- The letters of the input alphabet. -/
  emb₀ : Γ₀ → Fin nA
  /-- The letters of the output alphabet. -/
  emb₁ : Γ₁ → Fin nA

namespace NormalForm

variable {Γ₀ Γ₁ : Type}

/-- A program in normal form as a tuple. -/
def toSigma (c : NormalForm Γ₀ Γ₁) :
    Σ n : ℕ × ℕ × ℕ × ℕ, (Fin n.1 × Fin n.1 × Fin n.2.2.1 × Fin n.2.2.2) ×
      (Fin n.2.2.1 → Stmt (fun _ : Fin n.1 => Fin n.2.1) (Fin n.2.2.1) (Fin n.2.2.2)) ×
      (Γ₀ → Fin n.2.1) × (Γ₁ → Fin n.2.1) :=
  ⟨(c.nK, c.nA, c.nΛ, c.nσ), (c.k₀, c.k₁, c.main, c.init), c.m, c.emb₀, c.emb₁⟩

theorem toSigma_injective : Function.Injective (toSigma (Γ₀ := Γ₀) (Γ₁ := Γ₁)) := by
  rintro ⟨nK, nA, nΛ, nσ, k₀, k₁, main, init, m, emb₀, emb₁⟩
    ⟨nK', nA', nΛ', nσ', k₀', k₁', main', init', m', emb₀', emb₁'⟩ h
  simp only [toSigma, Sigma.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, h⟩ := h
  simp only [heq_eq_eq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := h
  rfl

instance [Finite Γ₀] [Finite Γ₁] : Countable (NormalForm Γ₀ Γ₁) :=
  toSigma_injective.countable

/-- The program `c`, started on the word `w`, halts with output `v`. -/
def Outputs (c : NormalForm Γ₀ Γ₁) (w : List Γ₀) (v : List Γ₁) : Prop :=
  ∃ n, StepsTo (step c.m) n
    ⟨some c.main, c.init, Function.update (fun _ => []) c.k₀ (w.map c.emb₀)⟩
    ⟨none, c.init, Function.update (fun _ => []) c.k₁ (v.map c.emb₁)⟩

/-- The output of a program in normal form is unique, if the letters of the output alphabet are
distinct. -/
theorem Outputs.unique {c : NormalForm Γ₀ Γ₁} (hc : Function.Injective c.emb₁) {w : List Γ₀}
    {v v' : List Γ₁} (h : c.Outputs w v) (h' : c.Outputs w v') : v = v' := by
  obtain ⟨n, h⟩ := h
  obtain ⟨n', h'⟩ := h'
  have e := (h.halt_unique rfl h' rfl).2
  have e' := congrFun (congrArg Cfg.stk e) c.k₁
  simp only [Function.update_self] at e'
  exact List.map_injective_iff.2 hc e'

end NormalForm

end NormalForm

end Turing.TM2

namespace Turing.TM2ComputableAux

open StateTransition TM2

variable {Γ₀ Γ₁ : Type}

/-- Every machine is simulated by a program in normal form, with the same outputs: the letters
in use are the letters of the input and output stacks and the finitely many letters that the
machine can push. -/
theorem exists_normalForm [Finite Γ₁] (M : TM2ComputableAux Γ₀ Γ₁) :
    ∃ c : NormalForm Γ₀ Γ₁, Function.Injective c.emb₁ ∧ ∀ (w : List Γ₀) (v : List Γ₁),
      c.Outputs w v ↔ ∃ n, StepsTo M.tm.step n (initList M.tm (w.map M.inputAlphabet.invFun))
        (haltList M.tm (v.map M.outputAlphabet.invFun)) := by
  classical
  obtain ⟨tm, e₀, e₁⟩ := M
  have := tm.kFin
  have := tm.ΛFin
  have := tm.σFin
  have := tm.Γk₀Fin
  have : Finite (tm.Γ tm.k₁) := Finite.of_equiv _ e₁.symm
  -- the letters in use
  let P : Set (Σ k, tm.Γ k) :=
    (Set.range (fun γ : tm.Γ tm.k₀ => (⟨tm.k₀, γ⟩ : Σ k, tm.Γ k)) ∪
      Set.range (fun γ : tm.Γ tm.k₁ => (⟨tm.k₁, γ⟩ : Σ k, tm.Γ k))) ∪ ⋃ l, (tm.m l).pushed
  have hP : P.Finite :=
    ((Set.finite_range _).union (Set.finite_range _)).union
      (Set.finite_iUnion fun l => (tm.m l).finite_pushed)
  have : Finite P := hP
  let eA : Option P ≃ Fin (Nat.card (Option P)) := Finite.equivFin _
  let enc : (Σ k, tm.Γ k) → Fin (Nat.card (Option P)) := fun x =>
    eA (if h : x ∈ P then some ⟨x, h⟩ else none)
  let dec : ∀ k, Fin (Nat.card (Option P)) → Option (tm.Γ k) := fun k a =>
    (eA.symm a).bind fun x => if h : x.1.1 = k then some (h ▸ x.1.2) else none
  have hdec : ∀ x ∈ P, dec x.1 (enc x) = some x.2 := fun x hx => by
    simp [dec, enc, hx]
  let eK : tm.K ≃ Fin (Nat.card tm.K) := Finite.equivFin _
  let eΛ : tm.Λ ≃ Fin (Nat.card tm.Λ) := Finite.equivFin _
  let eσ : tm.σ ≃ Fin (Nat.card tm.σ) := Finite.equivFin _
  have henc₁ : Function.Injective fun γ : tm.Γ tm.k₁ => enc ⟨tm.k₁, γ⟩ := fun γ γ' h => by
    have h₁ := hdec ⟨tm.k₁, γ⟩ (Or.inl (Or.inr ⟨γ, rfl⟩))
    have h₂ := hdec ⟨tm.k₁, γ'⟩ (Or.inl (Or.inr ⟨γ', rfl⟩))
    simp only at h h₁ h₂
    rw [h, h₂] at h₁
    exact (Option.some.inj h₁).symm
  have hM : ∀ l, (tm.m l).pushed ⊆ P := fun l =>
    Set.subset_union_of_subset_right (Set.subset_iUnion (fun l => (tm.m l).pushed) l) _
  refine ⟨⟨_, _, _, _, eK tm.k₀, eK tm.k₁, eΛ tm.main, eσ tm.initialState,
    fun l' => (tm.m (eΛ.symm l')).translate eK eΛ eσ enc dec,
    fun a => enc ⟨tm.k₀, e₀.symm a⟩, fun b => enc ⟨tm.k₁, e₁.symm b⟩⟩,
    henc₁.comp e₁.symm.injective, fun w v => ?_⟩
  have hinit : StkIn P (initList tm (w.map e₀.invFun)).stk := fun k γ hγ => by
    by_cases hk : k = tm.k₀
    · subst hk
      exact Or.inl (Or.inl ⟨γ, rfl⟩)
    · rw [FinTM2.initList_stk_of_ne tm _ hk] at hγ
      cases hγ
  have e₁' : (initList tm (w.map e₀.invFun)).translate eK eΛ eσ enc =
      ⟨some (eΛ tm.main), eσ tm.initialState,
        Function.update (fun _ => []) (eK tm.k₀) (w.map fun a => enc ⟨tm.k₀, e₀.symm a⟩)⟩ := by
    unfold Cfg.translate
    congr 1
    funext k'
    by_cases hk : k' = eK tm.k₀
    · subst hk
      rw [translateStk_apply, Function.update_self, FinTM2.initList_stk_k₀, List.map_map]
      rfl
    · have hk' : eK.symm k' ≠ tm.k₀ := fun e =>
        hk ((eK.apply_symm_apply k').symm.trans (congrArg eK e))
      rw [Function.update_of_ne hk]
      unfold translateStk
      rw [FinTM2.initList_stk_of_ne tm _ hk']
      rfl
  have e₂' : (haltList tm (v.map e₁.invFun)).translate eK eΛ eσ enc =
      ⟨none, eσ tm.initialState,
        Function.update (fun _ => []) (eK tm.k₁) (v.map fun b => enc ⟨tm.k₁, e₁.symm b⟩)⟩ := by
    unfold Cfg.translate
    congr 1
    funext k'
    by_cases hk : k' = eK tm.k₁
    · subst hk
      rw [translateStk_apply, Function.update_self, FinTM2.haltList_stk_k₁, List.map_map]
      rfl
    · have hk' : eK.symm k' ≠ tm.k₁ := fun e =>
        hk ((eK.apply_symm_apply k').symm.trans (congrArg eK e))
      rw [Function.update_of_ne hk]
      unfold translateStk
      rw [FinTM2.haltList_stk_of_ne tm _ hk']
      rfl
  constructor
  · rintro ⟨n, h⟩
    refine ⟨n, ?_⟩
    have h' : StepsTo (step fun l' => (tm.m (eΛ.symm l')).translate eK eΛ eσ enc dec) n
        ((initList tm (w.map e₀.invFun)).translate eK eΛ eσ enc)
        ⟨none, eσ tm.initialState,
          Function.update (fun _ => []) (eK tm.k₁) (v.map fun b => enc ⟨tm.k₁, e₁.symm b⟩)⟩ := by
      rw [e₁']
      exact h
    obtain ⟨d, hd, hdd⟩ := exists_stepsTo_of_stepsTo_translate hdec tm.m hM hinit h'
    suffices d = haltList tm (v.map e₁.invFun) by rwa [this] at hd
    obtain ⟨l, s, S⟩ := d
    simp only [Cfg.translate, Cfg.mk.injEq, Option.map_eq_none_iff, EmbeddingLike.apply_eq_iff_eq]
      at hdd
    obtain ⟨rfl, rfl, hS⟩ := hdd
    have hS' : S = (haltList tm (v.map e₁.invFun)).stk := by
      funext k
      have hk := congrFun hS (eK k)
      rw [translateStk_apply] at hk
      by_cases h₁ : k = tm.k₁
      · subst h₁
        have hv : (v.map fun b => enc ⟨tm.k₁, e₁.symm b⟩) =
            (v.map e₁.invFun).map fun γ => enc ⟨tm.k₁, γ⟩ := by
          rw [List.map_map]
          rfl
        rw [Function.update_self, hv] at hk
        rw [FinTM2.haltList_stk_k₁]
        exact List.map_injective_iff.2 henc₁ hk
      · rw [Function.update_of_ne fun e => h₁ (eK.injective e)] at hk
        rw [FinTM2.haltList_stk_of_ne tm _ h₁]
        exact List.map_eq_nil_iff.1 hk
    rw [hS']
    rfl
  · rintro ⟨n, h⟩
    have key := stepsTo_translate (eK := eK) (eΛ := eΛ) (eσ := eσ) hdec tm.m hM hinit h
    rw [e₁', e₂'] at key
    exact ⟨n, key⟩

/-- Machines with given input and output alphabets have countably many output relations. -/
theorem countable_outputs [Finite Γ₁] :
    {R : Set (List Γ₀ × List Γ₁) | ∃ M : TM2ComputableAux Γ₀ Γ₁, R = {wv | ∃ t,
      Nonempty (TM2OutputsInTime M.tm (wv.1.map M.inputAlphabet.invFun)
        (some (wv.2.map M.outputAlphabet.invFun)) t)}}.Countable := by
  by_cases hΓ₀ : Finite Γ₀
  · refine (Set.countable_range fun c : NormalForm Γ₀ Γ₁ => {wv | c.Outputs wv.1 wv.2}).mono ?_
    rintro R ⟨M, rfl⟩
    obtain ⟨c, -, hc⟩ := M.exists_normalForm
    refine ⟨c, Set.ext fun wv => ?_⟩
    change c.Outputs wv.1 wv.2 ↔ ∃ t, Nonempty (TM2OutputsInTime M.tm _ _ t)
    simp only [hc, FinTM2.nonempty_outputsInTime_iff]
    exact ⟨fun ⟨n, h⟩ => ⟨n, n, le_rfl, h⟩, fun ⟨_, n, _, h⟩ => ⟨n, h⟩⟩
  · refine Set.Countable.mono ?_ Set.countable_empty
    rintro R ⟨M, -⟩
    have := M.tm.Γk₀Fin
    exact hΓ₀ (Finite.of_equiv _ M.inputAlphabet)

/-- Machines with given input and output alphabets compute countably many functions: for a
coding `enc` of the arguments and an injective coding `out` of the values in a finite alphabet,
the functions `f` such that some machine outputs `out (f a)` on every `enc a` form a countable
set. -/
theorem countable_computed {α β : Type} [Finite Γ₁] (enc : α → List Γ₀) (out : β → List Γ₁)
    (hout : Function.Injective out) :
    {f : α → β | ∃ M : TM2ComputableAux Γ₀ Γ₁, ∀ a, ∃ t, Nonempty (TM2OutputsInTime M.tm
      ((enc a).map M.inputAlphabet.invFun) (some ((out (f a)).map M.outputAlphabet.invFun))
      t)}.Countable := by
  by_cases hΓ₀ : Finite Γ₀
  · have key : ∀ f : {f : α → β | ∃ M : TM2ComputableAux Γ₀ Γ₁, ∀ a, ∃ t,
        Nonempty (TM2OutputsInTime M.tm ((enc a).map M.inputAlphabet.invFun)
          (some ((out (f a)).map M.outputAlphabet.invFun)) t)},
        ∃ c : NormalForm Γ₀ Γ₁, Function.Injective c.emb₁ ∧
          ∀ a, c.Outputs (enc a) (out (f.1 a)) := by
      rintro ⟨f, M, hM⟩
      obtain ⟨c, hc, hcM⟩ := M.exists_normalForm
      refine ⟨c, hc, fun a => ?_⟩
      obtain ⟨t, ⟨h⟩⟩ := hM a
      exact (hcM _ _).2 ⟨h.steps, h.evals_in_steps⟩
    choose G hG₁ hG₂ using key
    have hG : Function.Injective G := fun f f' h => by
      refine Subtype.ext (funext fun a => hout ?_)
      have h₂ := hG₂ f' a
      rw [← h] at h₂
      exact (hG₂ f a).unique (hG₁ f) h₂
    exact Set.countable_coe_iff.1 hG.countable
  · refine Set.Countable.mono ?_ Set.countable_empty
    rintro f ⟨M, -⟩
    have := M.tm.Γk₀Fin
    exact hΓ₀ (Finite.of_equiv _ M.inputAlphabet)

end Turing.TM2ComputableAux

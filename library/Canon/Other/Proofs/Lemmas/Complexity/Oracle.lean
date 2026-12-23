import Canon.Other.Proofs.Complexity.Oracle
import Canon.Other.Proofs.Lemmas.Complexity.Machine

/-!
# Oracle machines: runs, determinism and simple reductions

General facts on runs of oracle machines, and the oracle machines that simulate a machine without
oracle or that only hand their input to the oracle.

## Main results

* `Canon.Complexity.OracleProgram.outputsWithin_unique`: a run has one output.
* `Canon.Complexity.polyTimeTuringReducible_refl`: reductions are reflexive.
* `Canon.Complexity.polyTimeTuringReducible_of_tm2ComputableInPolyTime`: what a machine computes
  in polynomial time reduces to every problem.
* `Canon.Complexity.OracleProgram.exists_length_le_of_nil_oracle`: with an oracle that answers
  the empty string, outputs grow at most linearly in the running time.
-/

namespace Canon.Complexity

open StateTransition Turing

variable {σ : Type*} {f : σ → Option σ}

/-- A run from `a` that reaches a terminal configuration is the only such run. -/
theorem evalsToInTime_unique {a b b' : σ} {t t' : ℕ} (h : EvalsToInTime f a (some b) t)
    (h' : EvalsToInTime f a (some b') t') (hb : f b = none) (hb' : f b' = none) : b = b' := by
  wlog hle : h.steps ≤ h'.steps generalizing b b' t t'
  · exact (this h' h hb' hb (le_of_not_ge hle)).symm
  obtain ⟨n, hn⟩ := Nat.le.dest hle
  have e' := h'.evals_in_steps
  change (flip bind f)^[h'.steps] (some a) = some b' at e'
  rw [← hn, Nat.add_comm, Function.iterate_add_apply,
    show (flip bind f)^[h.steps] (some a) = some b from h.evals_in_steps] at e'
  rcases n with _ | n
  · simpa using e'
  · rw [Function.iterate_succ_apply] at e'
    change (flip bind f)^[n] (f b) = some b' at e'
    rw [hb, iterate_bind_none] at e'
    exact absurd e' (by simp)

namespace OracleProgram

theorem step_eq_none (M : OracleProgram) (O : List Bool → List Bool) {c : M.tm.Cfg}
    (h : c.l = none) : M.step O c = none := by
  obtain ⟨l, v, S⟩ := c
  subst h
  unfold step
  exact (if_neg (Option.some_ne_none _).symm).trans rfl

theorem step_queryLabel (M : OracleProgram) (O : List Bool → List Bool) {c : M.tm.Cfg}
    (h : c.l = some M.queryLabel) :
    M.step O c = some
      { l := some M.resumeLabel
        var := c.var
        stk := Function.update (Function.update c.stk M.queryStack []) M.answerStack
          ((O ((c.stk M.queryStack).map M.queryAlphabet)).map M.answerAlphabet.symm) } :=
  if_pos h

theorem step_of_ne (M : OracleProgram) (O : List Bool → List Bool) {c : M.tm.Cfg}
    (h : c.l ≠ some M.queryLabel) : M.step O c = M.tm.step c :=
  if_neg h

theorem outputsWithin_mono {M : OracleProgram} {O : List Bool → List Bool} {x y : List Bool}
    {t t' : ℕ} (h : M.OutputsWithin O x y t) (ht : t ≤ t') : M.OutputsWithin O x y t' :=
  let ⟨c, hc, hy, ⟨r⟩⟩ := h
  ⟨c, hc, hy, ⟨evalsToInTimeMono r ht⟩⟩

theorem outputsWithin_unique {M : OracleProgram} {O : List Bool → List Bool} {x y y' : List Bool}
    {t t' : ℕ} (h : M.OutputsWithin O x y t) (h' : M.OutputsWithin O x y' t') : y = y' := by
  obtain ⟨c, hc, rfl, ⟨r⟩⟩ := h
  obtain ⟨c', hc', rfl, ⟨r'⟩⟩ := h'
  rw [evalsToInTime_unique r r' (M.step_eq_none O hc) (M.step_eq_none O hc')]

/-- A step of an oracle machine whose oracle answers the empty string makes every stack longer by
at most the number of symbols that its program pushes. -/
theorem exists_length_le_of_nil_oracle (M : OracleProgram) :
    ∃ C, ∀ x y t, M.OutputsWithin (fun _ => []) x y t → y.length ≤ x.length + C * t := by
  let _ := M.tm.ΛFin
  let C := Finset.univ.sup fun l => pushes (M.tm.m l)
  have step_le : ∀ {a b : M.tm.Cfg}, M.step (fun _ => []) a = some b →
      (b.stk M.tm.k₁).length ≤ (a.stk M.tm.k₁).length + C := by
    intro a b h
    by_cases hl : a.l = some M.queryLabel
    · rw [step_queryLabel M _ hl] at h
      obtain rfl := Option.some.inj h
      dsimp only
      rcases eq_or_ne M.tm.k₁ M.answerStack with e | e
      · rw [e]; simp
      · rw [Function.update_of_ne e]
        rcases eq_or_ne M.tm.k₁ M.queryStack with e' | e'
        · rw [e']; simp
        · rw [Function.update_of_ne e']; omega
    · rw [step_of_ne M _ hl] at h
      obtain ⟨_ | l, v, S⟩ := a
      · simp at h
      · obtain rfl := Option.some.inj h
        exact (length_stk_stepAux_le _ _ _ _).trans
          (Nat.add_le_add_left (Finset.le_sup (f := fun l => pushes (M.tm.m l))
            (Finset.mem_univ l)) _)
  have iterate_le : ∀ n {a b : M.tm.Cfg},
      (flip bind (M.step fun _ => []))^[n] (some a) = some b →
        (b.stk M.tm.k₁).length ≤ (a.stk M.tm.k₁).length + C * n := by
    intro n
    induction n with
    | zero => intro a b h; simp_all
    | succ n ih =>
      intro a b h
      rw [Function.iterate_succ_apply'] at h
      obtain ⟨c, hc, hcb⟩ := Option.bind_eq_some_iff.1 h
      have := ih hc
      have := step_le hcb
      rw [Nat.mul_succ]
      omega
  refine ⟨C, fun x y t ⟨c, _, hy, ⟨r⟩⟩ => ?_⟩
  have h₁ := iterate_le r.steps r.evals_in_steps
  have h₂ : ((initList M.tm (x.map M.inputAlphabet.symm)).stk M.tm.k₁).length ≤ x.length := by
    rcases eq_or_ne M.tm.k₁ M.tm.k₀ with e | e
    · rw [e]; simp [initList]
    · simp [initList, e]
  have h₃ := Nat.mul_le_mul_left C r.steps_le_m
  rw [← hy, List.length_map]
  omega

/-- There is a `C` such that a step makes each stack at most `C` symbols longer, the answer stack
at a query excepted. -/
theorem exists_stk_step_le (M : OracleProgram) :
    ∃ C : ℕ, ∀ (O : List Bool → List Bool) (a b : M.tm.Cfg), M.step O a = some b →
      ∀ k, (a.l = some M.queryLabel → k ≠ M.answerStack) →
        (b.stk k).length ≤ (a.stk k).length + C := by
  let _ := M.tm.ΛFin
  refine ⟨Finset.univ.sup fun l => pushes (M.tm.m l), fun O a b h k hk => ?_⟩
  by_cases hl : a.l = some M.queryLabel
  · rw [step_queryLabel M O hl] at h
    obtain rfl := Option.some.inj h
    dsimp only
    rw [Function.update_of_ne (hk hl)]
    rcases eq_or_ne k M.queryStack with e | e
    · rw [e]; simp
    · rw [Function.update_of_ne e]; omega
  · rw [step_of_ne M O hl] at h
    obtain ⟨_ | l, v, S⟩ := a
    · simp at h
    · obtain rfl := Option.some.inj h
      exact (length_stk_stepAux_le _ _ _ _).trans
        (Nat.add_le_add_left (Finset.le_sup (f := fun l => pushes (M.tm.m l))
          (Finset.mem_univ l)) _)

/-- Whatever the oracle answers, every stack but the answer stack grows at most linearly in the
number of steps. -/
theorem length_stk_iterate_le_of_step_le {M : OracleProgram} {O : List Bool → List Bool} {C : ℕ}
    (hC : ∀ a b : M.tm.Cfg, M.step O a = some b → ∀ k,
      (a.l = some M.queryLabel → k ≠ M.answerStack) → (b.stk k).length ≤ (a.stk k).length + C)
    {k : M.tm.K} (hk : k ≠ M.answerStack) {n : ℕ} {a b : M.tm.Cfg}
    (h : (flip bind (M.step O))^[n] (some a) = some b) :
    (b.stk k).length ≤ (a.stk k).length + C * n := by
  induction n generalizing b with
  | zero => obtain rfl := Option.some.inj h; omega
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    obtain ⟨c, hc, hcb⟩ := Option.bind_eq_some_iff.1 h
    have := ih hc
    have := hC c b hcb k fun _ => hk
    rw [Nat.mul_succ]
    omega

/-- The input stack holds the input at the start, and every other stack is empty. -/
theorem length_initList_stk_le (M : OracleProgram) (x : List Bool) (k : M.tm.K) :
    ((initList M.tm (x.map M.inputAlphabet.symm)).stk k).length ≤ x.length := by
  rcases eq_or_ne k M.tm.k₀ with rfl | e
  · simp [initList]
  · simp [initList, e]

/-- Whatever the oracle answers, the query stack grows at most linearly in the number of steps. -/
theorem exists_queryStack_length_le (M : OracleProgram) :
    ∃ C : ℕ, ∀ (O : List Bool → List Bool) (x : List Bool) (n : ℕ) (c : M.tm.Cfg),
      (flip bind (M.step O))^[n] (some (initList M.tm (x.map M.inputAlphabet.symm))) = some c →
        (c.stk M.queryStack).length ≤ x.length + C * n := by
  obtain ⟨C, hC⟩ := M.exists_stk_step_le
  exact ⟨C, fun O x n c h =>
    (length_stk_iterate_le_of_step_le (hC O) M.queryStack_ne_answerStack h).trans
      (Nat.add_le_add_right (M.length_initList_stk_le x _) _)⟩

end OracleProgram

/-- The oracle machine that hands its input to the oracle and halts with the answer as output: the
input stack is the query stack and the output stack is the answer stack. -/
def askMachine : OracleProgram where
  tm :=
    { K := Bool
      k₀ := false
      k₁ := true
      Γ := fun _ => Bool
      Λ := Bool
      main := false
      σ := Unit
      initialState := ()
      m := fun _ => TM2.Stmt.halt }
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  queryStack := false
  answerStack := true
  queryStack_ne_answerStack := Bool.false_ne_true
  queryAlphabet := Equiv.refl Bool
  answerAlphabet := Equiv.refl Bool
  queryLabel := false
  resumeLabel := true

theorem askMachine_outputsWithin (O : List Bool → List Bool) (x : List Bool) :
    askMachine.OutputsWithin O x (O x) 2 := by
  let c₀ : askMachine.tm.Cfg := initList askMachine.tm (x.map askMachine.inputAlphabet.symm)
  let c₁ : askMachine.tm.Cfg :=
    ⟨some true, (), fun k => match k with | true => O x | false => []⟩
  let c₂ : askMachine.tm.Cfg := ⟨none, (), c₁.stk⟩
  have h₁ : askMachine.step O c₀ = some c₁ := by
    rw [OracleProgram.step_queryLabel _ _ rfl]
    refine congrArg some ?_
    unfold c₀ c₁
    congr 1
    funext (k : Bool)
    cases k
    · simp [askMachine, initList]
      rfl
    · simp [askMachine, initList]
      erw [List.map_id, List.map_id, List.map_id]
      rfl
  have h₂ : askMachine.step O c₁ = some c₂ :=
    (OracleProgram.step_of_ne _ _ (by simp [c₁, askMachine])).trans rfl
  refine ⟨c₂, rfl, List.map_id _, ⟨⟨⟨2, ?_⟩, le_rfl⟩⟩⟩
  change (flip bind (askMachine.step O)) ((flip bind (askMachine.step O)) (some c₀)) = some c₂
  change (askMachine.step O c₀).bind (askMachine.step O) = some c₂
  rw [h₁]
  exact h₂

/-- Every problem is reducible to itself. -/
theorem polyTimeTuringReducible_refl (A : Problem) : PolyTimeTuringReducible A A :=
  ⟨askMachine, 2, fun O hO x hx =>
    ⟨O x, hO x hx, by simpa using askMachine_outputsWithin O x⟩⟩

section simulation

variable (m : TM2ComputableAux Bool Bool)

/-- The alphabets of a machine with a query stack and an answer stack added. -/
def SimAlphabet (k : m.tm.K ⊕ Bool) : Type :=
  Sum.elim m.tm.Γ (fun _ => Bool) k

/-- A statement of a machine, read in the machine with two stacks and one label added. -/
def liftStmt : TM2.Stmt m.tm.Γ m.tm.Λ m.tm.σ →
    TM2.Stmt (SimAlphabet m) (Option m.tm.Λ) m.tm.σ
  | .push k f q => .push (.inl k) f (liftStmt q)
  | .peek k f q => .peek (.inl k) f (liftStmt q)
  | .pop k f q => .pop (.inl k) f (liftStmt q)
  | .load f q => .load f (liftStmt q)
  | .branch f q₁ q₂ => .branch f (liftStmt q₁) (liftStmt q₂)
  | .goto f => .goto fun v => some (f v)
  | .halt => .halt

/-- The stacks of the simulating machine, the two added stacks being empty. -/
def liftStk (S : ∀ k, List (m.tm.Γ k)) : ∀ k, List (SimAlphabet m k)
  | .inl k => S k
  | .inr _ => []

/-- A configuration of a machine, read in the simulating machine. -/
def liftCfg (c : m.tm.Cfg) : TM2.Cfg (SimAlphabet m) (Option m.tm.Λ) m.tm.σ :=
  ⟨c.l.map some, c.var, liftStk m c.stk⟩

theorem update_liftStk (S : ∀ k, List (m.tm.Γ k)) (k : m.tm.K) (l : List (m.tm.Γ k)) :
    Function.update (liftStk m S) (Sum.inl k) l = liftStk m (Function.update S k l) := by
  funext k'
  rcases k' with k' | b
  · rcases eq_or_ne k' k with rfl | h
    · exact (Function.update_self (Sum.inl k' : m.tm.K ⊕ Bool) l (liftStk m S)).trans
        (Function.update_self k' l S).symm
    · exact (Function.update_of_ne (Sum.inl_injective.ne h) l (liftStk m S)).trans
        (Function.update_of_ne h l S).symm
  · exact Function.update_of_ne Sum.inr_ne_inl l (liftStk m S)

theorem stepAux_liftStmt (q : TM2.Stmt m.tm.Γ m.tm.Λ m.tm.σ) (v : m.tm.σ)
    (S : ∀ k, List (m.tm.Γ k)) :
    TM2.stepAux (liftStmt m q) v (liftStk m S) = liftCfg m (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih => simp only [liftStmt, TM2.stepAux]; rw [← ih, ← update_liftStk]; rfl
  | peek k f q ih => simp only [liftStmt, TM2.stepAux]; rw [← ih]; rfl
  | pop k f q ih => simp only [liftStmt, TM2.stepAux]; rw [← ih, ← update_liftStk]; rfl
  | load f q ih => simp only [liftStmt, TM2.stepAux]; rw [← ih]
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl

/-- The oracle machine that runs a machine and never consults the oracle. -/
def simMachine : OracleProgram where
  tm :=
    { K := m.tm.K ⊕ Bool
      kDecidableEq := inferInstance
      kFin := @instFintypeSum _ _ m.tm.kFin inferInstance
      k₀ := .inl m.tm.k₀
      k₁ := .inl m.tm.k₁
      Γ := SimAlphabet m
      Λ := Option m.tm.Λ
      main := some m.tm.main
      ΛFin := @instFintypeOption _ m.tm.ΛFin
      σ := m.tm.σ
      initialState := m.tm.initialState
      σFin := m.tm.σFin
      Γk₀Fin := m.tm.Γk₀Fin
      m := fun l => match l with
        | some l => liftStmt m (m.tm.m l)
        | none => TM2.Stmt.halt }
  inputAlphabet := m.inputAlphabet
  outputAlphabet := m.outputAlphabet
  queryStack := .inr false
  answerStack := .inr true
  queryStack_ne_answerStack := by simp
  queryAlphabet := Equiv.refl Bool
  answerAlphabet := Equiv.refl Bool
  queryLabel := none
  resumeLabel := none

theorem simMachine_step (O : List Bool → List Bool) (a b : m.tm.Cfg)
    (h : m.tm.step a = some b) :
    (simMachine m).step O (liftCfg m a) = some (liftCfg m b) := by
  obtain ⟨_ | l, v, S⟩ := a
  · simp at h
  · obtain rfl := Option.some.inj h
    exact (OracleProgram.step_of_ne (simMachine m) O
      (c := liftCfg m ⟨some l, v, S⟩) fun e => Option.some_ne_none l (Option.some.inj e)).trans
      (congrArg some (stepAux_liftStmt m (m.tm.m l) v S))

theorem initList_simMachine (l : List (m.tm.Γ m.tm.k₀)) :
    initList (simMachine m).tm l = liftCfg m (initList m.tm l) := by
  unfold liftCfg initList
  congr 1
  funext k
  rcases k with k | b
  · rcases eq_or_ne k m.tm.k₀ with rfl | h
    · simp [liftStk, simMachine]
      rfl
    · simp [liftStk, simMachine, h]
      rfl
  · simp [liftStk, simMachine]

/-- If a machine turns the code of every `a` into an acceptable answer within polynomial time and
every promised input is a code, the problem reduces to every problem. -/
theorem polyTimeTuringReducible_of_tm2ComputableInPolyTime {α β : Type} {ea : α → List Bool}
    {eb : β → List Bool} {f : α → β} (h : TM2ComputableInPolyTime ea eb f) (A B : Problem)
    (hA : ∀ x, A.Promise x → ∃ a, ea a = x ∧ A.Acceptable x (eb (f a))) :
    PolyTimeTuringReducible A B := by
  refine ⟨simMachine h.toTM2ComputableAux, h.time, fun O _ x hx => ?_⟩
  obtain ⟨a, rfl, ha⟩ := hA x hx
  have r := h.outputsFun a
  let φ := liftCfg h.toTM2ComputableAux
  refine ⟨eb (f a), ha, φ (haltList h.tm ((eb (f a)).map h.outputAlphabet.invFun)), rfl, ?_, ?_⟩
  · have e : (φ (haltList h.tm ((eb (f a)).map h.outputAlphabet.invFun))).stk
        (simMachine h.toTM2ComputableAux).tm.k₁ = (eb (f a)).map h.outputAlphabet.invFun := by
      simp [φ, liftCfg, liftStk, simMachine, haltList]
      rfl
    rw [e]
    exact List.map_map.trans (List.map_id'' h.outputAlphabet.apply_symm_apply _)
  · refine ⟨⟨⟨r.steps, ?_⟩, r.steps_le_m⟩⟩
    erw [initList_simMachine]
    exact iterate_bind_map φ (simMachine_step _ O) r.evals_in_steps

end simulation

end Canon.Complexity

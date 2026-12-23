import Canon.Lemmas.Complexity.PolyFun.Basic

/-!
# A stack machine applied to a part of a word

`Turing.FinTM2.partMachine tm C` reads a word over the sum of an alphabet `C` and the input
alphabet of the stack machine `tm`. It moves the letters of `C` to its output stack and the
other letters to the input stack of `tm`, runs `tm` as a subroutine, and moves the output of
`tm` to its output stack. As every letter is put on top of a stack, the letters of `C` and the
output of `tm` appear mirrored, and `tm` is run on the mirror image of its part of the word.

## Main declarations

* `Turing.FinTM2.partMachine`: the machine.
* `Turing.FinTM2.partMachine_stepsTo`: a halting run of `tm` with output `u` on the mirror image
  of the letters of `w` outside `C` gives a halting run of the machine on `w`, longer by
  `w.length + u.length + 2` steps, with the mirror image of `u` above the mirror image of the
  letters of `w` in `C` on the output stack.
* `Turing.TM2ComputableAux.part`, `Turing.TM2ComputableAux.part_outputsInTime`: the same for
  machines with their alphabets.

With it the concatenation of two values is computed in `Canon.Lemmas.Complexity.PolyFun.Append`.
-/

namespace Turing.FinTM2

open StateTransition TM2

section Part

variable (tm : FinTM2) (C : Type)

/-- The alphabets of `partMachine`: an input stack over the sum of `C` and the input alphabet
of `tm`, the stacks of `tm`, and an output stack over the sum of `C` and the output alphabet of
`tm`. -/
abbrev partΓ : Unit ⊕ (tm.K ⊕ Unit) → Type :=
  TM2.sumΓ (fun _ : Unit => C ⊕ tm.Γ tm.k₀) (TM2.sumΓ tm.Γ fun _ : Unit => C ⊕ tm.Γ tm.k₁)

/-- The labels of `partMachine`: the loop that reads the input (`false`), the loop that moves
the output of `tm` (`true`), and the labels of `tm`. -/
abbrev PartΛ : Type := Bool ⊕ tm.Λ

/-- The states of `partMachine`: the state of `tm` and two registers, for a letter on its way
to the output stack and for a letter on its way to the input stack of `tm`. -/
abbrev Partσ : Type := Unit × tm.σ × (Option (C ⊕ tm.Γ tm.k₁) × Option (tm.Γ tm.k₀))

/-- The stacks of `partMachine`: its input stack, the stacks of `tm`, and its output stack. -/
def partStk (I : List (C ⊕ tm.Γ tm.k₀)) (S : ∀ k, List (tm.Γ k)) (O : List (C ⊕ tm.Γ tm.k₁)) :
    ∀ k, List (partΓ tm C k) :=
  TM2.liftStk (fun _ => I) (TM2.liftStk S fun _ => O)

/-- Replacing the input stack. -/
theorem update_partStk_in (I l : List (C ⊕ tm.Γ tm.k₀)) (S : ∀ k, List (tm.Γ k))
    (O : List (C ⊕ tm.Γ tm.k₁)) :
    Function.update (partStk tm C I S O) (.inl ()) l = partStk tm C l S O := by
  have : Function.update (fun _ : Unit => I) () l = fun _ => l := by
    funext u
    cases u
    simp
  simp [partStk, this]

/-- Replacing a stack of `tm`. -/
theorem update_partStk_mid (I : List (C ⊕ tm.Γ tm.k₀)) (S : ∀ k, List (tm.Γ k))
    (O : List (C ⊕ tm.Γ tm.k₁)) (k : tm.K) (l : List (tm.Γ k)) :
    Function.update (partStk tm C I S O) (.inr (.inl k)) l =
      partStk tm C I (Function.update S k l) O := by
  simp [partStk]

/-- Replacing the output stack. -/
theorem update_partStk_out (I : List (C ⊕ tm.Γ tm.k₀)) (S : ∀ k, List (tm.Γ k))
    (O l : List (C ⊕ tm.Γ tm.k₁)) :
    Function.update (partStk tm C I S O) (.inr (.inr ())) l = partStk tm C I S l := by
  have : Function.update (fun _ : Unit => O) () l = fun _ => l := by
    funext u
    cases u
    simp
  simp [partStk, this]

variable [Fintype C] [Fintype (tm.Γ tm.k₁)]

/-- The program of `partMachine`: the loop that pops the input and pushes each letter on the
output stack or on the input stack of `tm`, the machine `tm` run as a subroutine, and the loop
that moves the output of `tm` to the output stack. Both loops mirror what they move, so `tm` is
run on the mirror image of its letters. -/
noncomputable def partProg : PartΛ tm → TM2.Stmt (partΓ tm C) (PartΛ tm) (Partσ tm C)
  | .inl false =>
    TM2.Stmt.pop (Γ := partΓ tm C) (.inl ())
      (fun s (o : Option (C ⊕ tm.Γ tm.k₀)) =>
        (s.1, s.2.1, (o.bind fun x => x.getLeft?.map Sum.inl, o.bind Sum.getRight?)))
      (TM2.Stmt.pushCases (Γ := partΓ tm C) (.inr (.inr ())) (fun s => s.2.2.1)
        (TM2.Stmt.goto fun _ => .inl false)
        (TM2.Stmt.pushCases (Γ := partΓ tm C) (.inr (.inl tm.k₀)) (fun s => s.2.2.2)
          (TM2.Stmt.goto fun _ => .inl false)
          (TM2.Stmt.goto fun _ => .inr tm.main)
          (@Finset.univ _ tm.Γk₀Fin).toList)
        (Finset.univ : Finset (C ⊕ tm.Γ tm.k₁)).toList)
  | .inr l => (tm.m l).sub (.inl true) .inr
  | .inl true =>
    TM2.Stmt.pop (Γ := partΓ tm C) (.inr (.inl tm.k₁))
      (fun s (o : Option (tm.Γ tm.k₁)) => (s.1, s.2.1, (o.map Sum.inr, s.2.2.2)))
      (TM2.Stmt.pushCases (Γ := partΓ tm C) (.inr (.inr ())) (fun s => s.2.2.1)
        (TM2.Stmt.goto fun _ => .inl true)
        TM2.Stmt.halt
        (Finset.univ : Finset (C ⊕ tm.Γ tm.k₁)).toList)

/-- The machine that moves the letters of `C` of its input to its output stack, runs `tm` on
the mirror image of the other letters, and moves the output of `tm` to its output stack. Both
appear mirrored on that stack. -/
noncomputable def partMachine : FinTM2 where
  K := Unit ⊕ (tm.K ⊕ Unit)
  kFin := @instFintypeSum _ _ _ (@instFintypeSum _ _ tm.kFin _)
  k₀ := .inl ()
  k₁ := .inr (.inr ())
  Γ := partΓ tm C
  Λ := PartΛ tm
  main := .inl false
  ΛFin := @instFintypeSum _ _ _ tm.ΛFin
  σ := Partσ tm C
  initialState := ((), tm.initialState, (none, none))
  σFin := @instFintypeProd _ _ _
    (@instFintypeProd _ _ tm.σFin (@instFintypeProd _ _ _ (@instFintypeOption _ tm.Γk₀Fin)))
  Γk₀Fin := @instFintypeSum _ _ _ tm.Γk₀Fin
  m := partProg tm C

/-- The configuration of `partMachine` at the label `l`, with the state `v` of `tm`, the
registers `r`, the word `I` on the input stack, the stacks `S` of `tm` and the word `O` on the
output stack. -/
def partCfgOf (l : Option (PartΛ tm)) (v : tm.σ)
    (r : Option (C ⊕ tm.Γ tm.k₁) × Option (tm.Γ tm.k₀)) (I : List (C ⊕ tm.Γ tm.k₀))
    (S : ∀ k, List (tm.Γ k)) (O : List (C ⊕ tm.Γ tm.k₁)) : (partMachine tm C).Cfg :=
  ⟨l, ((), v, r), partStk tm C I S O⟩

/-- Reading the input: a letter of `C` is moved to the output stack. -/
theorem partStep_read_inl (v : tm.σ) (r : Option (C ⊕ tm.Γ tm.k₁) × Option (tm.Γ tm.k₀))
    (c : C) (I : List (C ⊕ tm.Γ tm.k₀)) (S : ∀ k, List (tm.Γ k))
    (O : List (C ⊕ tm.Γ tm.k₁)) :
    (partMachine tm C).step (partCfgOf tm C (some (.inl false)) v r (.inl c :: I) S O) =
      some (partCfgOf tm C (some (.inl false)) v (some (.inl c), none) I S (.inl c :: O)) := by
  refine congrArg some ?_
  change TM2.stepAux (partProg tm C (.inl false)) _ _ = _
  have hS : partStk tm C (.inl c :: I) S O (.inl ()) = .inl c :: I := rfl
  simp only [partProg, TM2.stepAux, hS, List.head?_cons, List.tail_cons, update_partStk_in]
  refine (TM2.stepAux_pushCases_some (Γ := partΓ tm C) (.inr (.inr ()))
    (fun s : Partσ tm C => s.2.2.1) _ _ (γ := .inl c) rfl
    ((Finset.mem_toList).2 (Finset.mem_univ _)) _).trans ?_
  simp only [TM2.stepAux, update_partStk_out]
  rfl

/-- Reading the input: a letter of `tm` is moved to the input stack of `tm`. -/
theorem partStep_read_inr (v : tm.σ) (r : Option (C ⊕ tm.Γ tm.k₁) × Option (tm.Γ tm.k₀))
    (a : tm.Γ tm.k₀) (I : List (C ⊕ tm.Γ tm.k₀)) (S : ∀ k, List (tm.Γ k))
    (O : List (C ⊕ tm.Γ tm.k₁)) :
    (partMachine tm C).step (partCfgOf tm C (some (.inl false)) v r (.inr a :: I) S O) =
      some (partCfgOf tm C (some (.inl false)) v (none, some a) I
        (Function.update S tm.k₀ (a :: S tm.k₀)) O) := by
  refine congrArg some ?_
  change TM2.stepAux (partProg tm C (.inl false)) _ _ = _
  have hS : partStk tm C (.inr a :: I) S O (.inl ()) = .inr a :: I := rfl
  simp only [partProg, TM2.stepAux, hS, List.head?_cons, List.tail_cons, update_partStk_in]
  refine (TM2.stepAux_pushCases_none (Γ := partΓ tm C) (.inr (.inr ()))
    (fun s : Partσ tm C => s.2.2.1) _ _ _ rfl _).trans ?_
  refine (TM2.stepAux_pushCases_some (Γ := partΓ tm C) (.inr (.inl tm.k₀))
    (fun s : Partσ tm C => s.2.2.2) _ _ (γ := a) rfl
    ((Finset.mem_toList).2 (@Finset.mem_univ _ tm.Γk₀Fin _)) _).trans ?_
  simp only [TM2.stepAux, update_partStk_mid]
  rfl

/-- Reading the input ends when the input stack is exhausted: the machine `tm` starts. -/
theorem partStep_read_nil (v : tm.σ) (r : Option (C ⊕ tm.Γ tm.k₁) × Option (tm.Γ tm.k₀))
    (S : ∀ k, List (tm.Γ k)) (O : List (C ⊕ tm.Γ tm.k₁)) :
    (partMachine tm C).step (partCfgOf tm C (some (.inl false)) v r [] S O) =
      some (partCfgOf tm C (some (.inr tm.main)) v (none, none) [] S O) := by
  refine congrArg some ?_
  change TM2.stepAux (partProg tm C (.inl false)) _ _ = _
  have hS : partStk tm C [] S O (.inl ()) = [] := rfl
  simp only [partProg, TM2.stepAux, hS, List.head?_nil, List.tail_nil, update_partStk_in]
  refine (TM2.stepAux_pushCases_none (Γ := partΓ tm C) (.inr (.inr ()))
    (fun s : Partσ tm C => s.2.2.1) _ _ _ rfl _).trans ?_
  refine (TM2.stepAux_pushCases_none (Γ := partΓ tm C) (.inr (.inl tm.k₀))
    (fun s : Partσ tm C => s.2.2.2) _ _ _ rfl _).trans ?_
  rfl

/-- The first loop moves the letters of `C`, mirrored, to the output stack and the other
letters, mirrored, to the input stack of `tm`, and starts `tm`. -/
theorem part_read_stepsTo (v : tm.σ) (r : Option (C ⊕ tm.Γ tm.k₁) × Option (tm.Γ tm.k₀))
    (I : List (C ⊕ tm.Γ tm.k₀)) (S : ∀ k, List (tm.Γ k)) (O : List (C ⊕ tm.Γ tm.k₁)) :
    StepsTo (partMachine tm C).step (I.length + 1)
      (partCfgOf tm C (some (.inl false)) v r I S O)
      (partCfgOf tm C (some (.inr tm.main)) v (none, none) []
          (Function.update S tm.k₀ ((I.filterMap Sum.getRight?).reverse ++ S tm.k₀))
          (((I.filterMap Sum.getLeft?).map Sum.inl).reverse ++ O)) := by
  induction I generalizing r S O with
  | nil =>
    have e : Function.update S tm.k₀
        ((([] : List (C ⊕ tm.Γ tm.k₀)).filterMap Sum.getRight?).reverse ++ S tm.k₀) = S := by
      simp
    rw [e]
    exact StepsTo.single (partStep_read_nil tm C v r S O)
  | cons x I ih =>
    rcases x with c | a
    · have h := StepsTo.head (partStep_read_inl tm C v r c I S O) (ih _ S (.inl c :: O))
      have e : (((Sum.inl c :: I).filterMap Sum.getLeft?).map
          (Sum.inl : C → C ⊕ tm.Γ tm.k₁)).reverse ++ O =
          ((I.filterMap Sum.getLeft?).map Sum.inl).reverse ++ .inl c :: O := by
        simp
      have e' : (Sum.inl c :: I).filterMap Sum.getRight? = I.filterMap Sum.getRight? := rfl
      rw [e, e']
      exact h
    · have h := StepsTo.head (partStep_read_inr tm C v r a I S O)
        (ih _ (Function.update S tm.k₀ (a :: S tm.k₀)) O)
      have e : Function.update (Function.update S tm.k₀ (a :: S tm.k₀)) tm.k₀
          ((I.filterMap Sum.getRight?).reverse ++
            Function.update S tm.k₀ (a :: S tm.k₀) tm.k₀) =
          Function.update S tm.k₀
            (((Sum.inr a :: I).filterMap Sum.getRight?).reverse ++ S tm.k₀) := by
        simp
      have e' : (Sum.inr a :: I).filterMap Sum.getLeft? = I.filterMap Sum.getLeft? := rfl
      rw [← e, e']
      exact h

/-- A configuration of `tm`, read as a configuration of `partMachine` while `tm` runs, the
output stack holding `O`: where `tm` has halted, `partMachine` is about to move its output. -/
def partCfg (O : List (C ⊕ tm.Γ tm.k₁)) (c : tm.Cfg) : (partMachine tm C).Cfg :=
  partCfgOf tm C (some (c.l.elim (.inl true) .inr)) c.var (none, none) [] c.stk O

/-- While `tm` runs, `partMachine` steps as `tm` does. -/
theorem partStep_sub (O : List (C ⊕ tm.Γ tm.k₁)) {c c' : tm.Cfg} (h : tm.step c = some c') :
    (partMachine tm C).step (partCfg tm C O c) = some (partCfg tm C O c') := by
  obtain ⟨_ | l, v, S⟩ := c
  · cases h
  · obtain rfl : TM2.stepAux (tm.m l) v S = c' := Option.some.inj h
    refine congrArg some ?_
    change TM2.stepAux ((tm.m l).sub _ _) _ _ = _
    exact TM2.stepAux_sub _ _ _ _ _ _ _ _ _

/-- Moving the output of `tm`: a letter is moved to the output stack. -/
theorem partStep_unload_cons (v : tm.σ) (r : Option (C ⊕ tm.Γ tm.k₁) × Option (tm.Γ tm.k₀))
    (I : List (C ⊕ tm.Γ tm.k₀)) (S : ∀ k, List (tm.Γ k)) (O : List (C ⊕ tm.Γ tm.k₁))
    {b : tm.Γ tm.k₁} {x : List (tm.Γ tm.k₁)} (hx : S tm.k₁ = b :: x) :
    (partMachine tm C).step (partCfgOf tm C (some (.inl true)) v r I S O) =
      some (partCfgOf tm C (some (.inl true)) v (some (.inr b), r.2) I
        (Function.update S tm.k₁ x) (.inr b :: O)) := by
  refine congrArg some ?_
  change TM2.stepAux (partProg tm C (.inl true)) _ _ = _
  have hS : partStk tm C I S O (.inr (.inl tm.k₁)) = b :: x := hx
  simp only [partProg, TM2.stepAux, hS, List.head?_cons, List.tail_cons, Option.map_some,
    update_partStk_mid]
  refine (TM2.stepAux_pushCases_some (Γ := partΓ tm C) (.inr (.inr ()))
    (fun s : Partσ tm C => s.2.2.1) _ _ (γ := .inr b) rfl
    ((Finset.mem_toList).2 (Finset.mem_univ _)) _).trans ?_
  simp only [TM2.stepAux, update_partStk_out]
  rfl

/-- Moving the output of `tm` ends when its output stack is exhausted: the machine halts. -/
theorem partStep_unload_nil (v : tm.σ) (r : Option (C ⊕ tm.Γ tm.k₁) × Option (tm.Γ tm.k₀))
    (I : List (C ⊕ tm.Γ tm.k₀)) (S : ∀ k, List (tm.Γ k)) (O : List (C ⊕ tm.Γ tm.k₁))
    (hx : S tm.k₁ = []) :
    (partMachine tm C).step (partCfgOf tm C (some (.inl true)) v r I S O) =
      some (partCfgOf tm C none v (none, r.2) I (Function.update S tm.k₁ []) O) := by
  refine congrArg some ?_
  change TM2.stepAux (partProg tm C (.inl true)) _ _ = _
  have hS : partStk tm C I S O (.inr (.inl tm.k₁)) = [] := hx
  simp only [partProg, TM2.stepAux, hS, List.head?_nil, List.tail_nil, Option.map_none,
    update_partStk_mid]
  refine (TM2.stepAux_pushCases_none (Γ := partΓ tm C) (.inr (.inr ()))
    (fun s : Partσ tm C => s.2.2.1) _ _ _ rfl _).trans ?_
  rfl

/-- The second loop moves the whole output of `tm`, mirrored, to the output stack, and
halts. -/
theorem part_unload_stepsTo (v : tm.σ) (r : Option (C ⊕ tm.Γ tm.k₁) × Option (tm.Γ tm.k₀))
    (I : List (C ⊕ tm.Γ tm.k₀)) (S : ∀ k, List (tm.Γ k)) (O : List (C ⊕ tm.Γ tm.k₁)) :
    StepsTo (partMachine tm C).step ((S tm.k₁).length + 1)
      (partCfgOf tm C (some (.inl true)) v r I S O)
      (partCfgOf tm C none v (none, r.2) I (Function.update S tm.k₁ [])
        (((S tm.k₁).map Sum.inr).reverse ++ O)) := by
  generalize hx : S tm.k₁ = x
  induction x generalizing S r O with
  | nil => exact StepsTo.single (partStep_unload_nil tm C v r I S O hx)
  | cons b x ih =>
    have h := StepsTo.head (partStep_unload_cons tm C v r I S O hx)
      (ih (some (.inr b), r.2) (Function.update S tm.k₁ x) (.inr b :: O)
        (Function.update_self _ _ _))
    have e₁ : Function.update (Function.update S tm.k₁ x) tm.k₁ [] =
        Function.update S tm.k₁ [] := Function.update_idem _ _ _
    have e₂ : (((b :: x).map (Sum.inr : tm.Γ tm.k₁ → C ⊕ tm.Γ tm.k₁)).reverse ++ O) =
        (x.map Sum.inr).reverse ++ .inr b :: O := by simp
    rw [e₂, ← e₁]
    exact h

/-- The initial configuration of `partMachine`: the input on the input stack. -/
theorem partMachine_initList (w : List (C ⊕ tm.Γ tm.k₀)) :
    initList (partMachine tm C) w =
      (partCfgOf tm C (some (.inl false)) tm.initialState (none, none) w (fun _ => []) []) := by
  have h : (initList (partMachine tm C) w).stk = partStk tm C w (fun _ => []) [] := by
    funext k
    rcases k with k | k | k
    · exact initList_stk_k₀ (partMachine tm C) w
    · exact initList_stk_of_ne (partMachine tm C) w Sum.inr_ne_inl
    · exact initList_stk_of_ne (partMachine tm C) w Sum.inr_ne_inl
  unfold partCfgOf
  rw [← h]
  rfl

/-- The halting configurations of `partMachine`: the output on the output stack. -/
theorem partMachine_haltList (o : List (C ⊕ tm.Γ tm.k₁)) :
    haltList (partMachine tm C) o =
      (partCfgOf tm C none tm.initialState (none, none) [] (fun _ => []) o) := by
  have h : (haltList (partMachine tm C) o).stk = partStk tm C [] (fun _ => []) o := by
    funext k
    rcases k with k | k | k
    · exact haltList_stk_of_ne (partMachine tm C) o Sum.inl_ne_inr
    · exact haltList_stk_of_ne (partMachine tm C) o
        fun h' => Sum.inl_ne_inr (Sum.inr.inj h')
    · exact haltList_stk_k₁ (partMachine tm C) o
  unfold partCfgOf
  rw [← h]
  rfl

/-- On the input `w`, if `tm` halts with output `u` on the mirror image of the letters of `w`
that are not in `C`, then `partMachine` halts with the mirror image of `u` on top of the mirror
image of the letters of `w` in `C`; its run is longer than the run of `tm` by the
`w.length + u.length + 2` steps that move the letters. -/
theorem partMachine_stepsTo {n : ℕ} (w : List (C ⊕ tm.Γ tm.k₀)) {u : List (tm.Γ tm.k₁)}
    (h : StepsTo tm.step n (initList tm (w.filterMap Sum.getRight?).reverse) (haltList tm u)) :
    StepsTo (partMachine tm C).step (w.length + 1 + n + (u.length + 1))
      (initList (partMachine tm C) w)
      (haltList (partMachine tm C)
        (((u.map Sum.inr).reverse ++ ((w.filterMap Sum.getLeft?).map Sum.inl).reverse :
          List (C ⊕ tm.Γ tm.k₁)))) := by
  rw [partMachine_initList, partMachine_haltList]
  -- the input is read
  have r₁ := part_read_stepsTo tm C tm.initialState (none, none) w (fun _ => []) []
  rw [List.append_nil, List.append_nil, ← initList_stk_eq_update] at r₁
  -- the machine `tm` runs
  have r₂ : StepsTo (partMachine tm C).step n
      (partCfg tm C (((w.filterMap Sum.getLeft?).map Sum.inl).reverse)
        (initList tm (w.filterMap Sum.getRight?).reverse))
      (partCfg tm C (((w.filterMap Sum.getLeft?).map Sum.inl).reverse) (haltList tm u)) :=
    h.map _ fun _ _ hab => partStep_sub tm C _ hab
  -- its output is moved to the output stack
  have r₃ := part_unload_stepsTo tm C tm.initialState (none, none) [] (haltList tm u).stk
    (((w.filterMap Sum.getLeft?).map Sum.inl).reverse)
  rw [haltList_stk_k₁, update_haltList_stk] at r₃
  exact (r₁.trans r₂).trans r₃

end Part

end Turing.FinTM2

namespace Turing.TM2ComputableAux

open StateTransition FinTM2

variable {A B : Type}

/-- A machine with its alphabets, applied to the mirror image of a part of a word: the input
alphabet is the sum of `C` and the input alphabet, the output alphabet the sum of `C` and the
output alphabet. -/
noncomputable def part (M : TM2ComputableAux A B) (C : Type) [Fintype C]
    [Fintype (M.tm.Γ M.tm.k₁)] : TM2ComputableAux (C ⊕ A) (C ⊕ B) where
  tm := partMachine M.tm C
  inputAlphabet := (Equiv.refl C).sumCongr M.inputAlphabet
  outputAlphabet := (Equiv.refl C).sumCongr M.outputAlphabet

/-- The letters of the second alphabet of a word whose letters of the second alphabet are
renamed. -/
theorem filterMap_getRight?_map_sumMap {C A A' : Type} (e : A → A') (w : List (C ⊕ A)) :
    (w.map (Sum.map id e)).filterMap Sum.getRight? = (w.filterMap Sum.getRight?).map e := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rcases x with c | a
    · exact ih
    · exact congrArg (e a :: ·) ih

/-- The letters of the first alphabet of a word whose letters of the second alphabet are
renamed. -/
theorem filterMap_getLeft?_map_sumMap {C A A' : Type} (e : A → A') (w : List (C ⊕ A)) :
    (w.map (Sum.map id e)).filterMap Sum.getLeft? = w.filterMap Sum.getLeft? := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rcases x with c | a
    · exact congrArg (c :: ·) ih
    · exact ih

/-- If the machine `M` outputs `u` within `t` steps on the mirror image of the letters of `w`
outside `C`, then `M.part C` outputs, on `w`, the mirror image of `u` followed by the mirror
image of the letters of `w` in `C`, within `w.length + u.length + 2 + t` steps. -/
theorem part_outputsInTime (M : TM2ComputableAux A B) (C : Type) [Fintype C]
    [Fintype (M.tm.Γ M.tm.k₁)] {w : List (C ⊕ A)} {u : List B} {t : ℕ}
    (h : Nonempty (TM2OutputsInTime M.tm
      ((w.filterMap Sum.getRight?).reverse.map M.inputAlphabet.invFun)
      (some (u.map M.outputAlphabet.invFun)) t)) :
    Nonempty (TM2OutputsInTime (M.part C).tm (w.map (M.part C).inputAlphabet.invFun)
      (some (((u.map Sum.inr).reverse ++ ((w.filterMap Sum.getLeft?).map Sum.inl).reverse).map
        (M.part C).outputAlphabet.invFun)) (w.length + u.length + 2 + t)) := by
  obtain ⟨n, hn, r⟩ := nonempty_outputsInTime_iff.1 h
  have e : ((u.map Sum.inr).reverse ++ ((w.filterMap Sum.getLeft?).map Sum.inl).reverse).map
      (Sum.map id M.outputAlphabet.invFun) =
      (((u.map M.outputAlphabet.invFun).map Sum.inr).reverse ++
        (((w.map (Sum.map id M.inputAlphabet.invFun)).filterMap Sum.getLeft?).map
          Sum.inl).reverse : List (C ⊕ M.tm.Γ M.tm.k₁)) := by
    rw [filterMap_getLeft?_map_sumMap, List.map_append, List.map_reverse, List.map_reverse,
      List.map_map, List.map_map, List.map_map]
    rfl
  have r' : StepsTo M.tm.step n
      (initList M.tm ((w.map (Sum.map id M.inputAlphabet.invFun)).filterMap
        Sum.getRight?).reverse) (haltList M.tm (u.map M.outputAlphabet.invFun)) := by
    rw [filterMap_getRight?_map_sumMap, ← List.map_reverse]
    exact r
  have key := partMachine_stepsTo M.tm C (w.map (Sum.map id M.inputAlphabet.invFun)) r'
  rw [← e] at key
  refine nonempty_outputsInTime_iff.2 ⟨_, ?_, key⟩
  rw [List.length_map, List.length_map]
  omega

end Turing.TM2ComputableAux

import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Canon.Other.Proofs.Lemmas.Complexity.Machine

/-!
# A machine that writes a binary number in unary

It counts down, so it is correct but needs exponential time.
-/

namespace Canon.Complexity

open Turing StateTransition Computability

/-- The value of a little-endian binary string, which may end in zeros. -/
def binaryValue : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * binaryValue l

theorem binaryValue_encodeNat (n : ℕ) : binaryValue (encodeNat n) = n := by
  conv_rhs => rw [← Num.to_of_nat n]
  rw [encodeNat]
  cases (n : Num) with
  | zero => rfl
  | pos p =>
    rw [encodeNum, Num.cast_pos]
    induction p with
    | one => simp [encodePosNum, binaryValue]
    | bit0 q ih => simp [encodePosNum, binaryValue, ih]; omega
    | bit1 q ih => simp [encodePosNum, binaryValue, ih]; omega

/-- The program: stack `0` holds the number, stack `1` the bits borrowed from, stack `2` the unary
result; label `0` subtracts one, label `1` restores the borrowed bits, label `2` clears up. -/
def countdownProgram : Fin 3 → TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 3) (Option Bool) :=
  fun l =>
    if l = 0 then
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.branch (fun v => v.getD false)
            (.push 1 (fun _ => false) (.push 2 (fun _ => true) (.goto fun _ => 1)))
            (.push 1 (fun _ => true) (.goto fun _ => 0)))
          (.goto fun _ => 2))
    else if l = 1 then
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false) (.goto fun _ => 1))
          (.goto fun _ => 0))
    else
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome) (.goto fun _ => 2) .halt)

/-- A configuration of the countdown machine. -/
def countdownCfg (l : Option (Fin 3)) (o : Option Bool) (x w u : List Bool) :
    TM2.Cfg (fun _ : Fin 3 => Bool) (Fin 3) (Option Bool) :=
  ⟨l, o, ![x, w, u]⟩

/-- Some run, of any length, leads from `a` to `b`. -/
def CountdownRuns (a b : TM2.Cfg (fun _ : Fin 3 => Bool) (Fin 3) (Option Bool)) : Prop :=
  ∃ m, Nonempty (EvalsToInTime (TM2.step countdownProgram) a (some b) m)

theorem CountdownRuns.trans {a b c : TM2.Cfg (fun _ : Fin 3 => Bool) (Fin 3) (Option Bool)}
    (h : CountdownRuns a b) (h' : CountdownRuns b c) : CountdownRuns a c := by
  obtain ⟨m, ⟨h⟩⟩ := h
  obtain ⟨m', ⟨h'⟩⟩ := h'
  exact ⟨_, ⟨EvalsToInTime.trans _ _ _ _ _ _ h h'⟩⟩

theorem CountdownRuns.step {a b : TM2.Cfg (fun _ : Fin 3 => Bool) (Fin 3) (Option Bool)}
    (h : TM2.step countdownProgram a = some b) : CountdownRuns a b :=
  ⟨1, ⟨evalsToInTimeStep h⟩⟩

theorem countdown_restore (x w u : List Bool) (o : Option Bool) :
    CountdownRuns (countdownCfg (some 1) o x w u)
      (countdownCfg (some 0) none (w.reverse ++ x) [] u) := by
  induction w generalizing x o with
  | nil =>
    refine .step ?_
    simp [countdownCfg, countdownProgram]
  | cons b w ih =>
    refine (CountdownRuns.step (b := countdownCfg (some 1) (some b) (b :: x) w u) ?_).trans ?_
    · simp [countdownCfg, countdownProgram]
      funext k; fin_cases k <;> simp [Function.update]
    · simpa using ih (b :: x) (some b)

theorem countdown_clear (x w u : List Bool) (o : Option Bool) :
    CountdownRuns (countdownCfg (some 2) o x w u) (countdownCfg none none x [] u) := by
  induction w generalizing o with
  | nil =>
    refine .step ?_
    simp [countdownCfg, countdownProgram]
  | cons b w ih =>
    refine (CountdownRuns.step (b := countdownCfg (some 2) (some b) x w u) ?_).trans (ih _)
    simp [countdownCfg, countdownProgram]
    funext k; fin_cases k <;> simp

/-- Subtracting one: borrowed bits pile up on the second stack. -/
theorem countdown_subtract (x w u : List Bool) (o : Option Bool) :
    (binaryValue x = 0 ∧ ∃ o' w', CountdownRuns (countdownCfg (some 0) o x w u)
        (countdownCfg (some 2) o' [] w' u)) ∨
      ∃ x', binaryValue x' + 1 = binaryValue x ∧ CountdownRuns (countdownCfg (some 0) o x w u)
        (countdownCfg (some 0) none (w.reverse ++ x') [] (true :: u)) := by
  induction x generalizing w o with
  | nil =>
    refine Or.inl ⟨rfl, none, w, .step ?_⟩
    simp [countdownCfg, countdownProgram]
  | cons b x ih =>
    cases b with
    | true =>
      refine Or.inr ⟨false :: x, by simp [binaryValue]; omega,
        (CountdownRuns.step (b := countdownCfg (some 1) (some true) x (false :: w) (true :: u))
          ?_).trans ?_⟩
      · simp [countdownCfg, countdownProgram]
        funext k; fin_cases k <;> simp [Function.update]
      · simpa using countdown_restore x (false :: w) (true :: u) (some true)
    | false =>
      have hs : CountdownRuns (countdownCfg (some 0) o (false :: x) w u)
          (countdownCfg (some 0) (some false) x (true :: w) u) := by
        refine .step ?_
        simp [countdownCfg, countdownProgram]
        funext k; fin_cases k <;> simp [Function.update]
      rcases ih (true :: w) (some false) with ⟨h₀, o', w', h⟩ | ⟨x', hx', h⟩
      · exact Or.inl ⟨by simp [binaryValue, h₀], o', w', hs.trans h⟩
      · refine Or.inr ⟨true :: x', by simp [binaryValue]; omega, hs.trans ?_⟩
        simpa using h

theorem countdown_spec (n : ℕ) (x u : List Bool) (o : Option Bool) (h : binaryValue x = n) :
    CountdownRuns (countdownCfg (some 0) o x [] u)
      (countdownCfg none none [] [] (List.replicate n true ++ u)) := by
  induction n generalizing x u o with
  | zero =>
    rcases countdown_subtract x [] u o with ⟨-, o', w', h'⟩ | ⟨x', hx', -⟩
    · simpa using h'.trans (countdown_clear [] w' u o')
    · omega
  | succ n ih =>
    rcases countdown_subtract x [] u o with ⟨h₀, -⟩ | ⟨x', hx', h'⟩
    · omega
    · simp only [List.reverse_nil, List.nil_append] at h'
      refine h'.trans ?_
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
      exact ih x' (true :: u) none (by omega)

/-- The countdown machine. -/
def countdownMachine : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool
  initialState := none
  m := countdownProgram

/-- Binary numbers can be rewritten in unary, with no bound on time. -/
theorem nonempty_tm2Computable_binary_to_unary :
    Nonempty (TM2Computable encodeNat unaryEncodeNat id) := by
  refine ⟨{
    tm := countdownMachine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    outputsFun := fun n => Classical.choice ?_ }⟩
  obtain ⟨m, ⟨h⟩⟩ := countdown_spec n (encodeNat n) [] none (binaryValue_encodeNat n)
  have hi : initList countdownMachine (encodeNat n) =
      countdownCfg (some 0) none (encodeNat n) [] [] := by
    unfold countdownCfg initList
    congr 1
    funext (k : Fin 3)
    fin_cases k <;> rfl
  have hh : haltList countdownMachine (unaryEncodeNat n) =
      countdownCfg none none [] [] (List.replicate n true ++ []) := by
    rw [List.append_nil, ← unaryEncodeNat_eq_replicate]
    unfold countdownCfg haltList
    congr 1
    funext (k : Fin 3)
    fin_cases k <;> rfl
  refine ⟨?_⟩
  dsimp only [id_eq, Equiv.invFun_as_coe, Equiv.refl_symm, Equiv.coe_refl]
  erw [List.map_id, List.map_id]
  change EvalsTo _ _ (some (haltList countdownMachine (unaryEncodeNat n)))
  erw [hi, hh]
  exact h.toEvalsTo

end Canon.Complexity

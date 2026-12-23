import Canon.Other.Proofs.Complexity.Basic
import Canon.Other.Proofs.Lemmas.Complexity.BinaryToUnary

/-!
# Composite numbers are in NP

A certificate that the number with binary code `x` is composite is a pair of factors, each written
without its leading one, so that an empty word is refused and every other word gives a factor
greater than one. The verifier multiplies by doubling and adding and compares with `x`.

## Main results

* `Canon.Complexity.compositeStrings_mem_NP`.
-/

namespace Canon.Complexity

open Turing StateTransition Computability

theorem binaryValue_cons (b : Bool) (l : List Bool) :
    binaryValue (b :: l) = (if b then 1 else 0) + 2 * binaryValue l := rfl

theorem binaryValue_append (l m : List Bool) :
    binaryValue (l ++ m) = binaryValue l + 2 ^ l.length * binaryValue m := by
  induction l with
  | nil => simp [binaryValue]
  | cons b l ih => simp [binaryValue_cons, ih, pow_succ]; ring

theorem binaryValue_lt (l : List Bool) : binaryValue l < 2 ^ l.length := by
  induction l with
  | nil => simp [binaryValue]
  | cons b l ih => cases b <;> simp [binaryValue_cons, pow_succ] <;> omega

/-- The value of a word with a leading one added. -/
theorem binaryValue_append_true (l : List Bool) :
    binaryValue (l ++ [true]) = binaryValue l + 2 ^ l.length := by
  simp [binaryValue_append, binaryValue]

/-- Every number greater than one has a non-empty word below its leading one. -/
theorem exists_binaryValue_append_true (n : ℕ) (hn : 2 ≤ n) :
    ∃ l : List Bool, l ≠ [] ∧ binaryValue (l ++ [true]) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge (n / 2) 2 with h | h
    · exact ⟨[decide (n % 2 = 1)], by simp, by
        rcases Nat.mod_two_eq_zero_or_one n with e | e <;>
          simp [binaryValue, e] <;> omega⟩
    · obtain ⟨l, hl, hv⟩ := ih (n / 2) (by omega) h
      refine ⟨decide (n % 2 = 1) :: l, by simp, ?_⟩
      rw [List.cons_append, binaryValue_cons, hv]
      rcases Nat.mod_two_eq_zero_or_one n with e | e <;> simp [e] <;> omega

/-- The strings that read, in binary, as the product of two numbers greater than one. -/
def compositeStrings : Language Bool :=
  {x | ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a * b = binaryValue x}

/-- The strings of the pairs `(x, (a', b'))` in which `a'` and `b'` are non-empty and, with leading
ones added, multiply to the value of `x`. -/
def factorVerdict (w : List Bool) : Bool :=
  match pairDecode w with
  | none => false
  | some (x, y) =>
    match pairDecode y with
    | none => false
    | some (a, b) => decide (a ≠ [] ∧ b ≠ [] ∧
        binaryValue (a ++ [true]) * binaryValue (b ++ [true]) = binaryValue x)

/-- The labels of the multiplying machine. -/
inductive FactorLabel : Type
  | readX | bitX | firstA | bitA | readA | firstB | readB | fillB | addUp | backSum | backB
  | nextBit | turnX | compareBits | clearAll
  deriving DecidableEq

open FactorLabel in
instance : Fintype FactorLabel :=
  ⟨{readX, bitX, firstA, bitA, readA, firstB, readB, fillB, addUp, backSum, backB, nextBit, turnX,
    compareBits, clearAll}, fun l => by cases l <;> decide⟩

/-- The states: two letters read, and the carry or the answer. -/
abbrev FactorState : Type :=
  Option Bool × Option Bool × Bool

/-- The statements of the machine, over six stacks. -/
abbrev FactorStmt : Type :=
  TM2.Stmt (fun _ : Fin 6 => Bool) FactorLabel FactorState

open FactorLabel

/-- Refuse. -/
def factorReject : FactorStmt :=
  .load (fun _ => (none, none, false)) (.goto fun _ => clearAll)

/-- Read a bit onto stack `k` and go to `l`. -/
def factorReadBit (k : Fin 6) (l : FactorLabel) : FactorStmt :=
  .pop 0 (fun v o => (o, v.2))
    (.branch (fun v => v.1.isSome) (.push k (fun v => v.1.getD false) (.goto fun _ => l))
      factorReject)

/-- Read a mark: a bit follows at `l`, the separator leads to `l'`. -/
def factorReadMark (l l' : FactorLabel) : FactorStmt :=
  .pop 0 (fun v o => (o, v.2))
    (.branch (fun v => v.1.isSome)
      (.branch (fun v => v.1.getD false) (.goto fun _ => l) (.goto fun _ => l'))
      factorReject)

/-- Move stack `i` onto stack `j`, then go to `l'`. -/
def factorMove (i j : Fin 6) (l l' : FactorLabel) : FactorStmt :=
  .pop i (fun v o => (o, v.2))
    (.branch (fun v => v.1.isSome) (.push j (fun v => v.1.getD false) (.goto fun _ => l))
      (.goto fun _ => l'))

/-- The program. Stack `1` holds `x` reversed, `2` the first word reversed, `3` the second factor,
`4` the product so far, `5` is auxiliary; the input stack `0` also serves for copying and for the
answer. -/
def factorProgram : FactorLabel → FactorStmt
  | readX => factorReadMark bitX firstA
  | bitX => factorReadBit 1 readX
  | firstA =>
    .pop 0 (fun v o => (o, v.2))
      (.branch (fun v => v.1.getD false) (.goto fun _ => bitA) factorReject)
  | bitA => factorReadBit 2 readA
  | readA => factorReadMark bitA firstB
  | firstB => factorReadBit 5 readB
  | readB =>
    .pop 0 (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome) (.push 5 (fun v => v.1.getD false) (.goto fun _ => readB))
        (.push 3 (fun _ => true) (.goto fun _ => fillB)))
  | fillB => factorMove 5 3 fillB addUp
  | addUp =>
    .pop 4 (fun v o => (o, v.2))
      (.pop 3 (fun v o => (v.1, o, v.2.2))
        (.branch (fun v => v.1.isSome || v.2.1.isSome)
          (.push 5 (fun v => (v.1.getD false).xor ((v.2.1.getD false).xor v.2.2))
            (.branch (fun v => v.2.1.isSome)
              (.push 0 (fun v => v.2.1.getD false)
                (.load (fun v => (none, none, v.1.getD false && v.2.1.getD false ||
                    v.2.2 && (v.1.getD false || v.2.1.getD false)))
                  (.goto fun _ => addUp)))
              (.load (fun v => (none, none, v.1.getD false && v.2.1.getD false ||
                  v.2.2 && (v.1.getD false || v.2.1.getD false)))
                (.goto fun _ => addUp))))
          (.branch (fun v => v.2.2)
            (.push 5 (fun _ => true)
              (.load (fun _ => (none, none, false)) (.goto fun _ => backSum)))
            (.goto fun _ => backSum))))
  | backSum => factorMove 5 4 backSum backB
  | backB => factorMove 0 3 backB nextBit
  | nextBit =>
    .pop 2 (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push 4 (fun _ => false)
          (.branch (fun v => v.1.getD false) (.goto fun _ => addUp) (.goto fun _ => nextBit)))
        (.goto fun _ => turnX))
  | turnX => factorMove 1 5 turnX compareBits
  | compareBits =>
    .pop 4 (fun v o => (o, v.2))
      (.pop 5 (fun v o => (v.1, o, v.2.2))
        (.branch (fun v => v.1.isSome || v.2.1.isSome)
          (.load (fun v => (none, none, v.2.2 || (v.1.getD false).xor (v.2.1.getD false)))
            (.goto fun _ => compareBits))
          (.load (fun v => (none, none, !v.2.2)) (.goto fun _ => clearAll))))
  | clearAll =>
    .load (fun v => (none, none, v.2.2))
      (.pop 0 (fun v o => (v.1.or o, v.2))
        (.pop 1 (fun v o => (v.1.or o, v.2))
          (.pop 2 (fun v o => (v.1.or o, v.2))
            (.pop 3 (fun v o => (v.1.or o, v.2))
              (.pop 4 (fun v o => (v.1.or o, v.2))
                (.pop 5 (fun v o => (v.1.or o, v.2))
                  (.branch (fun v => v.1.isSome) (.goto fun _ => clearAll)
                    (.push 0 (fun v => v.2.2)
                      (.load (fun _ => (none, none, false)) .halt)))))))))

/-- The configurations of the machine. -/
abbrev FactorCfg : Type :=
  TM2.Cfg (fun _ : Fin 6 => Bool) FactorLabel FactorState

/-- A configuration with the carry `c`. -/
def factorCfg (l : Option FactorLabel) (c : Bool) (r s : Option Bool)
    (S₀ S₁ S₂ S₃ S₄ S₅ : List Bool) : FactorCfg :=
  ⟨l, (r, s, c), ![S₀, S₁, S₂, S₃, S₄, S₅]⟩

/-- Some run of at most `t` steps leads from `a` to `b`. -/
def FactorRuns (t : ℕ) (a b : FactorCfg) : Prop :=
  Nonempty (EvalsToInTime (TM2.step factorProgram) a (some b) t)

theorem FactorRuns.step {a b : FactorCfg} (h : TM2.step factorProgram a = some b) :
    FactorRuns 1 a b :=
  ⟨evalsToInTimeStep h⟩

theorem FactorRuns.mono {t t' : ℕ} {a b : FactorCfg} (h : FactorRuns t a b) (ht : t ≤ t') :
    FactorRuns t' a b :=
  h.map fun e => evalsToInTimeMono e ht

theorem FactorRuns.trans {t t' : ℕ} {a b c : FactorCfg} (h : FactorRuns t a b)
    (h' : FactorRuns t' b c) : FactorRuns (t' + t) a c := by
  obtain ⟨h⟩ := h
  obtain ⟨h'⟩ := h'
  exact ⟨EvalsToInTime.trans _ _ _ _ _ _ h h'⟩

/-- Clearing all stacks leaves the answer. -/
theorem factor_clear (n : ℕ) : ∀ {c : Bool} {r s : Option Bool} {S₀ S₁ S₂ S₃ S₄ S₅ : List Bool},
    S₀.length ≤ n → S₁.length ≤ n → S₂.length ≤ n → S₃.length ≤ n → S₄.length ≤ n →
      S₅.length ≤ n →
      FactorRuns (n + 1) (factorCfg (some clearAll) c r s S₀ S₁ S₂ S₃ S₄ S₅)
        (factorCfg none false none none [c] [] [] [] [] []) := by
  induction n with
  | zero =>
    intro c r s S₀ S₁ S₂ S₃ S₄ S₅ h₀ h₁ h₂ h₃ h₄ h₅
    simp only [Nat.le_zero, List.length_eq_zero_iff] at h₀ h₁ h₂ h₃ h₄ h₅
    subst_vars
    refine .step ?_
    simp [factorCfg, factorProgram]
    funext k; fin_cases k <;> simp [Function.update]
  | succ n ih =>
    intro c r s S₀ S₁ S₂ S₃ S₄ S₅ h₀ h₁ h₂ h₃ h₄ h₅
    by_cases he : S₀ = [] ∧ S₁ = [] ∧ S₂ = [] ∧ S₃ = [] ∧ S₄ = [] ∧ S₅ = []
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
      refine (FactorRuns.step ?_).mono (by omega)
      simp [factorCfg, factorProgram]
      funext k; fin_cases k <;> simp [Function.update]
    · obtain ⟨o, ho⟩ : ∃ o : Bool, ((((((none : Option Bool).or S₀.head?).or S₁.head?).or
          S₂.head?).or S₃.head?).or S₄.head?).or S₅.head? = some o := by
        rcases S₀ with _ | ⟨_, _⟩ <;> rcases S₁ with _ | ⟨_, _⟩ <;> rcases S₂ with _ | ⟨_, _⟩ <;>
          rcases S₃ with _ | ⟨_, _⟩ <;> rcases S₄ with _ | ⟨_, _⟩ <;> rcases S₅ with _ | ⟨_, _⟩ <;>
          simp at he ⊢
      refine (FactorRuns.step (b := factorCfg (some clearAll) c (some o) none
        S₀.tail S₁.tail S₂.tail S₃.tail S₄.tail S₅.tail) ?_).trans
          (ih (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
            (by simp; omega))
      simp only [Option.none_or] at ho
      simp [factorCfg, factorProgram, ho]
      funext k; fin_cases k <;> simp [Function.update]

/-- Reading a marked word: `true` and a bit onto stack `1`, until the separator. -/
theorem factor_readX (w X : List Bool) (r s : Option Bool) :
    (∃ x y, pairDecode w = some (x, y) ∧ ∃ r' s',
      FactorRuns (w.length + 1) (factorCfg (some readX) false r s w X [] [] [] [])
        (factorCfg (some firstA) false r' s' y (x.reverse ++ X) [] [] [] [])) ∨
    (pairDecode w = none ∧ ∃ S₀ S₁, S₀.length ≤ w.length ∧ S₁.length ≤ X.length + w.length ∧
      FactorRuns (w.length + 1) (factorCfg (some readX) false r s w X [] [] [] [])
        (factorCfg (some clearAll) false none none S₀ S₁ [] [] [] [])) := by
  match w with
  | [] =>
    refine .inr ⟨rfl, [], X, by simp, by simp, .step ?_⟩
    simp [factorCfg, factorProgram, factorReadMark, factorReject]
  | false :: y =>
    refine .inl ⟨[], y, rfl, some false, s, (FactorRuns.step ?_).mono (by simp)⟩
    simp [factorCfg, factorProgram, factorReadMark]
    funext k; fin_cases k <;> simp [Function.update]
  | [true] =>
    refine .inr ⟨rfl, [], X, by simp, by simp, ((FactorRuns.step (b :=
      factorCfg (some bitX) false (some true) s [] X [] [] [] []) ?_).trans
        (FactorRuns.step ?_)).mono (by simp)⟩
    · simp [factorCfg, factorProgram, factorReadMark]
      funext k; fin_cases k <;> simp [Function.update]
    · simp [factorCfg, factorProgram, factorReadBit, factorReject]
  | true :: b :: w =>
    have h1 : FactorRuns 2 (factorCfg (some readX) false r s (true :: b :: w) X [] [] [] [])
        (factorCfg (some readX) false (some b) s w (b :: X) [] [] [] []) := by
      refine (FactorRuns.step (b :=
        factorCfg (some bitX) false (some true) s (b :: w) X [] [] [] []) ?_).trans (.step ?_)
      · simp [factorCfg, factorProgram, factorReadMark]
        funext k; fin_cases k <;> simp [Function.update]
      · simp [factorCfg, factorProgram, factorReadBit]
        funext k; fin_cases k <;> simp [Function.update]
    rcases factor_readX w (b :: X) (some b) s with ⟨x, y, hd, r', s', h⟩ | ⟨hd, S₀, S₁, l₀, l₁, h⟩
    · exact .inl ⟨b :: x, y, by simp [pairDecode, hd], r', s',
        (h1.trans (by simpa using h)).mono (by simp)⟩
    · exact .inr ⟨by simp [pairDecode, hd], S₀, S₁, by simp; omega, by simp at l₁ ⊢; omega,
        (h1.trans h).mono (by simp)⟩

/-- The same for the first word of the certificate, onto stack `2`. -/
theorem factor_readA (w X A : List Bool) (r s : Option Bool) :
    (∃ a y, pairDecode w = some (a, y) ∧ ∃ r' s',
      FactorRuns (w.length + 1) (factorCfg (some readA) false r s w X A [] [] [])
        (factorCfg (some firstB) false r' s' y X (a.reverse ++ A) [] [] [])) ∨
    (pairDecode w = none ∧ ∃ S₀ S₂, S₀.length ≤ w.length ∧ S₂.length ≤ A.length + w.length ∧
      FactorRuns (w.length + 1) (factorCfg (some readA) false r s w X A [] [] [])
        (factorCfg (some clearAll) false none none S₀ X S₂ [] [] [])) := by
  match w with
  | [] =>
    refine .inr ⟨rfl, [], A, by simp, by simp, .step ?_⟩
    simp [factorCfg, factorProgram, factorReadMark, factorReject]
  | false :: y =>
    refine .inl ⟨[], y, rfl, some false, s, (FactorRuns.step ?_).mono (by simp)⟩
    simp [factorCfg, factorProgram, factorReadMark]
    funext k; fin_cases k <;> simp [Function.update]
  | [true] =>
    refine .inr ⟨rfl, [], A, by simp, by simp, ((FactorRuns.step (b :=
      factorCfg (some bitA) false (some true) s [] X A [] [] []) ?_).trans
        (FactorRuns.step ?_)).mono (by simp)⟩
    · simp [factorCfg, factorProgram, factorReadMark]
      funext k; fin_cases k <;> simp [Function.update]
    · simp [factorCfg, factorProgram, factorReadBit, factorReject]
  | true :: b :: w =>
    have h1 : FactorRuns 2 (factorCfg (some readA) false r s (true :: b :: w) X A [] [] [])
        (factorCfg (some readA) false (some b) s w X (b :: A) [] [] []) := by
      refine (FactorRuns.step (b :=
        factorCfg (some bitA) false (some true) s (b :: w) X A [] [] []) ?_).trans (.step ?_)
      · simp [factorCfg, factorProgram, factorReadMark]
        funext k; fin_cases k <;> simp [Function.update]
      · simp [factorCfg, factorProgram, factorReadBit]
        funext k; fin_cases k <;> simp [Function.update]
    rcases factor_readA w X (b :: A) (some b) s with
      ⟨x, y, hd, r', s', h⟩ | ⟨hd, S₀, S₂, l₀, l₂, h⟩
    · exact .inl ⟨b :: x, y, by simp [pairDecode, hd], r', s',
        (h1.trans (by simpa using h)).mono (by simp)⟩
    · exact .inr ⟨by simp [pairDecode, hd], S₀, S₂, by simp; omega, by simp at l₂ ⊢; omega,
        (h1.trans h).mono (by simp)⟩

/-- The second word, with its leading one, comes to stack `3`. -/
theorem factor_fillB (T B X A : List Bool) (r s : Option Bool) :
    FactorRuns (T.length + 1) (factorCfg (some fillB) false r s [] X A B [] T)
      (factorCfg (some addUp) false none s [] X A (T.reverse ++ B) [] []) := by
  induction T generalizing B r with
  | nil =>
    refine .step ?_
    simp [factorCfg, factorProgram, factorMove]
  | cons b T ih =>
    refine (FactorRuns.step (b := factorCfg (some fillB) false (some b) s [] X A (b :: B) [] T)
      ?_).trans (by simpa using ih (b :: B) (some b))
    simp [factorCfg, factorProgram, factorMove]
    funext k; fin_cases k <;> simp [Function.update]

theorem factor_readB (w T X A : List Bool) (r s : Option Bool) :
    FactorRuns (2 * w.length + T.length + 2) (factorCfg (some readB) false r s w X A [] [] T)
      (factorCfg (some addUp) false none s [] X A (T.reverse ++ w ++ [true]) [] []) := by
  induction w generalizing T r with
  | nil =>
    have h1 : FactorRuns 1 (factorCfg (some readB) false r s [] X A [] [] T)
        (factorCfg (some fillB) false none s [] X A [true] [] T) := by
      refine .step ?_
      simp [factorCfg, factorProgram]
      funext k; fin_cases k <;> simp [Function.update]
    simpa using (h1.trans (factor_fillB T [true] X A none s)).mono
      (t' := 2 * ([] : List Bool).length + T.length + 2) (by simp)
  | cons b w ih =>
    have h1 : FactorRuns 1 (factorCfg (some readB) false r s (b :: w) X A [] [] T)
        (factorCfg (some readB) false (some b) s w X A [] [] (b :: T)) := by
      refine .step ?_
      simp [factorCfg, factorProgram]
      funext k; fin_cases k <;> simp [Function.update]
    refine (h1.trans ?_).mono (t := (2 * w.length + (b :: T).length + 2) + 1) (by simp; omega)
    simpa using ih (b :: T) (some b)

/-- One place of an addition: the bit of the sum, the new carry, and the copy of the bit of `B`. -/
theorem factor_addStep {c : Bool} {r s : Option Bool} {S B P T X A : List Bool}
    (he : ¬(P = [] ∧ B = [])) :
    FactorRuns 1 (factorCfg (some addUp) c r s S X A B P T)
      (factorCfg (some addUp)
        (P.headD false && B.headD false || c && (P.headD false || B.headD false)) none none
        (B.head?.toList ++ S) X A B.tail P.tail
        ((P.headD false).xor ((B.headD false).xor c) :: T)) := by
  refine .step ?_
  rcases P with _ | ⟨u, P⟩ <;> rcases B with _ | ⟨v, B⟩ <;>
    simp [factorCfg, factorProgram] at he ⊢ <;>
    (funext k; fin_cases k <;> simp [Function.update])

/-- Adding: the sum goes to stack `5` reversed, the copy of `B` to stack `0`. -/
theorem factor_add (n : ℕ) : ∀ {c : Bool} {r s : Option Bool} {S B P T X A : List Bool},
    P.length ≤ n → B.length ≤ n →
      ∃ out : List Bool, out.length ≤ n + 1 ∧ B.length ≤ out.length ∧
        binaryValue out = (if c then 1 else 0) + binaryValue P + binaryValue B ∧
        FactorRuns (n + 1) (factorCfg (some addUp) c r s S X A B P T)
          (factorCfg (some backSum) false none none (B.reverse ++ S) X A [] []
            (out.reverse ++ T)) := by
  induction n with
  | zero =>
    intro c r s S B P T X A hP hB
    simp only [Nat.le_zero, List.length_eq_zero_iff] at hP hB
    subst_vars
    refine ⟨if c then [true] else [], by cases c <;> simp, by simp,
      by cases c <;> simp [binaryValue], .step ?_⟩
    cases c <;> simp [factorCfg, factorProgram] <;>
      (funext k; fin_cases k <;> simp [Function.update])
  | succ n ih =>
    intro c r s S B P T X A hP hB
    by_cases he : P = [] ∧ B = []
    · obtain ⟨rfl, rfl⟩ := he
      refine ⟨if c then [true] else [], by cases c <;> simp, by simp,
        by cases c <;> simp [binaryValue], (FactorRuns.step ?_).mono (by omega)⟩
      cases c <;> simp [factorCfg, factorProgram] <;>
        (funext k; fin_cases k <;> simp [Function.update])
    · obtain ⟨out, ho, hBo, hv, h⟩ := ih
        (c := P.headD false && B.headD false || c && (P.headD false || B.headD false))
        (r := none) (s := none) (S := B.head?.toList ++ S) (B := B.tail) (P := P.tail)
        (T := (P.headD false).xor ((B.headD false).xor c) :: T) (X := X) (A := A)
        (by simp; omega) (by simp; omega)
      refine ⟨(P.headD false).xor ((B.headD false).xor c) :: out, by simp; omega,
        by cases B <;> simp at hBo ⊢; omega, ?_, ?_⟩
      · rcases P with _ | ⟨u, P⟩ <;> rcases B with _ | ⟨v, B⟩ <;>
          simp_all [binaryValue] <;>
          cases c <;> (try cases u) <;> (try cases v) <;>
          simp_all <;> omega
      · have h' := (factor_addStep (c := c) (r := r) (s := s) (S := S) (T := T) (X := X) (A := A)
          he).trans h
        rcases B with _ | ⟨v, B⟩ <;> simpa using h'

theorem factor_backSum (T P S X A : List Bool) (r s : Option Bool) :
    FactorRuns (T.length + 1) (factorCfg (some backSum) false r s S X A [] P T)
      (factorCfg (some backB) false none s S X A [] (T.reverse ++ P) []) := by
  induction T generalizing P r with
  | nil =>
    refine .step ?_
    simp [factorCfg, factorProgram, factorMove]
  | cons b T ih =>
    refine (FactorRuns.step (b := factorCfg (some backSum) false (some b) s S X A [] (b :: P) T)
      ?_).trans (by simpa using ih (b :: P) (some b))
    simp [factorCfg, factorProgram, factorMove]
    funext k; fin_cases k <;> simp [Function.update]

theorem factor_backB (S B X A P : List Bool) (r s : Option Bool) :
    FactorRuns (S.length + 1) (factorCfg (some backB) false r s S X A B P [])
      (factorCfg (some nextBit) false none s [] X A (S.reverse ++ B) P []) := by
  induction S generalizing B r with
  | nil =>
    refine .step ?_
    simp [factorCfg, factorProgram, factorMove]
  | cons b S ih =>
    refine (FactorRuns.step (b := factorCfg (some backB) false (some b) s S X A (b :: B) P [])
      ?_).trans (by simpa using ih (b :: B) (some b))
    simp [factorCfg, factorProgram, factorMove]
    funext k; fin_cases k <;> simp [Function.update]

/-- One addition, with both stacks restored. -/
theorem factor_addRound (n : ℕ) {B P X A : List Bool} {r s : Option Bool} (hP : P.length ≤ n)
    (hB : B.length ≤ n) :
    ∃ out : List Bool, out.length ≤ n + 1 ∧ binaryValue out = binaryValue P + binaryValue B ∧
      FactorRuns (3 * n + 4) (factorCfg (some addUp) false r s [] X A B P [])
        (factorCfg (some nextBit) false none none [] X A B out []) := by
  obtain ⟨out, ho, -, hv, h⟩ := factor_add n (c := false) (r := r) (s := s) (S := [])
    (T := []) (X := X) (A := A) hP hB
  refine ⟨out, ho, by simpa using hv, ?_⟩
  have h2 := factor_backSum out.reverse [] B.reverse X A none none
  have h3 := factor_backB B.reverse [] X A out none none
  simp only [List.append_nil, List.reverse_reverse] at h h2 h3
  exact ((h.trans h2).trans h3).mono (by simp; omega)

/-- The doublings and additions of Horner's rule. -/
theorem factor_horner (N : ℕ) (B X : List Bool) (hB : B.length ≤ N) :
    ∀ (A P : List Bool) (r : Option Bool), max P.length B.length + 2 * A.length ≤ N →
      ∃ out : List Bool, out.length ≤ N ∧
        binaryValue out = binaryValue P * 2 ^ A.length + binaryValue B * binaryValue A.reverse ∧
        FactorRuns (A.length * (3 * N + 5) + 1)
          (factorCfg (some nextBit) false r none [] X A B P [])
          (factorCfg (some turnX) false none none [] X [] B out []) := by
  intro A
  induction A with
  | nil =>
    intro P r hP
    refine ⟨P, by simp at hP; omega, by simp [binaryValue], (FactorRuns.step ?_).mono (by simp)⟩
    simp [factorCfg, factorProgram]
  | cons a A ih =>
    intro P r hP
    simp only [List.length_cons] at hP
    cases a with
    | false =>
      obtain ⟨out, ho, hv, h⟩ := ih (false :: P) (some false) (by simp; omega)
      refine ⟨out, ho, ?_, ((FactorRuns.step
        (b := factorCfg (some nextBit) false (some false) none [] X A B (false :: P) []) ?_).trans
          h).mono (by simp [Nat.succ_mul])⟩
      · rw [hv, List.reverse_cons, binaryValue_append]
        simp [binaryValue, pow_succ]
        ring
      · simp [factorCfg, factorProgram]
        funext k; fin_cases k <;> simp [Function.update]
    | true =>
      obtain ⟨sum, hsl, hsv, hs⟩ := factor_addRound (max (P.length + 1) B.length) (B := B)
        (P := false :: P) (X := X) (A := A) (r := some true) (s := none) (by simp) (by simp)
      obtain ⟨out, ho, hv, h⟩ := ih sum none (by omega)
      refine ⟨out, ho, ?_, (((FactorRuns.step (b :=
        factorCfg (some addUp) false (some true) none [] X A B (false :: P) []) ?_).trans
          hs).trans h).mono (by simp [Nat.succ_mul]; omega)⟩
      · rw [hv, hsv, List.reverse_cons, binaryValue_append]
        simp [binaryValue, pow_succ]
        ring
      · simp [factorCfg, factorProgram]
        funext k; fin_cases k <;> simp [Function.update]

theorem factor_turnX (X B P T : List Bool) (c : Bool) (r s : Option Bool) :
    FactorRuns (X.length + 1) (factorCfg (some turnX) c r s [] X [] B P T)
      (factorCfg (some compareBits) c none s [] [] [] B P (X.reverse ++ T)) := by
  induction X generalizing T r with
  | nil =>
    refine .step ?_
    simp [factorCfg, factorProgram, factorMove]
  | cons b X ih =>
    refine (FactorRuns.step (b := factorCfg (some turnX) c (some b) s [] X [] B P (b :: T))
      ?_).trans (by simpa using ih (b :: T) (some b))
    simp [factorCfg, factorProgram, factorMove]
    funext k; fin_cases k <;> simp [Function.update]

/-- Comparing the product with the input: the answer is whether the two values agree. -/
theorem factor_compare (n : ℕ) : ∀ {c : Bool} {r s : Option Bool} {B P T : List Bool},
    P.length ≤ n → T.length ≤ n →
      FactorRuns (n + 1) (factorCfg (some compareBits) c r s [] [] [] B P T)
        (factorCfg (some clearAll) (!c && decide (binaryValue P = binaryValue T)) none none
          [] [] [] B [] []) := by
  induction n with
  | zero =>
    intro c r s B P T hP hT
    simp only [Nat.le_zero, List.length_eq_zero_iff] at hP hT
    subst_vars
    refine .step ?_
    simp [factorCfg, factorProgram, binaryValue]
    funext k; fin_cases k <;> simp [Function.update]
  | succ n ih =>
    intro c r s B P T hP hT
    by_cases he : P = [] ∧ T = []
    · obtain ⟨rfl, rfl⟩ := he
      refine (FactorRuns.step ?_).mono (by omega)
      simp [factorCfg, factorProgram, binaryValue]
      funext k; fin_cases k <;> simp [Function.update]
    · have h := ih (c := c || (P.headD false).xor (T.headD false)) (r := none) (s := none) (B := B)
        (P := P.tail) (T := T.tail) (by simp; omega) (by simp; omega)
      have h1 : FactorRuns 1 (factorCfg (some compareBits) c r s [] [] [] B P T)
          (factorCfg (some compareBits) (c || (P.headD false).xor (T.headD false)) none none
            [] [] [] B P.tail T.tail) := by
        refine .step ?_
        rcases P with _ | ⟨u, P⟩ <;> rcases T with _ | ⟨v, T⟩ <;>
          simp [factorCfg, factorProgram] at he ⊢ <;>
          (funext k; fin_cases k <;> simp [Function.update])
      have e : (!(c || (P.headD false).xor (T.headD false)) &&
            decide (binaryValue P.tail = binaryValue T.tail)) =
          (!c && decide (binaryValue P = binaryValue T)) := by
        rw [Bool.eq_iff_iff]
        rcases P with _ | ⟨u, P⟩ <;> rcases T with _ | ⟨v, T⟩ <;> cases c <;>
          (try cases u) <;> (try cases v) <;>
          simp [binaryValue] at he ⊢ <;>
          first | exact decide_eq_true_iff | omega
      exact e ▸ h1.trans h

/-- A string that decodes to a pair is the code of that pair. -/
theorem eq_pairCode_of_pairDecode {w x y : List Bool} (h : pairDecode w = some (x, y)) :
    w = pairCode x y := by
  match w with
  | [] => simp [pairDecode] at h
  | false :: w =>
    simp [pairDecode] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [pairCode]
  | [true] => simp [pairDecode] at h
  | true :: b :: w =>
    simp [pairDecode] at h
    obtain ⟨x', hd, rfl⟩ := h
    simp [pairCode, eq_pairCode_of_pairDecode hd]

/-- The running time of the machine. -/
def factorTime (n : ℕ) : ℕ :=
  9 * n * n + 40 * n + 40

/-- The machine answers `factorVerdict` within the stated time. -/
theorem factor_spec (w : List Bool) :
    FactorRuns (factorTime w.length)
      (factorCfg (some readX) false none none w [] [] [] [] [])
      (factorCfg none false none none [factorVerdict w] [] [] [] [] []) := by
  rcases factor_readX w [] none none with
    ⟨x, y, hd, r, s, h⟩ | ⟨hd, S₀, S₁, l₀, l₁, h⟩
  swap
  · have hc := factor_clear w.length (c := false) (r := none) (s := none) (S₂ := []) (S₃ := [])
      (S₄ := []) (S₅ := []) l₀ (by simpa using l₁) (by simp) (by simp) (by simp) (by simp)
    simpa [factorVerdict, hd] using (h.trans hc).mono (t' := factorTime w.length)
      (by simp [factorTime]; omega)
  have hw : 2 * x.length + 1 + y.length = w.length := by
    rw [eq_pairCode_of_pairDecode hd, length_pairCode]
  rw [List.append_nil] at h
  match y with
  | [] =>
    have hr : FactorRuns 1 (factorCfg (some firstA) false r s [] x.reverse [] [] [] [])
        (factorCfg (some clearAll) false none none [] x.reverse [] [] [] []) := by
      refine .step ?_
      simp [factorCfg, factorProgram, factorReject]
    simpa [factorVerdict, hd, pairDecode] using ((h.trans hr).trans (factor_clear w.length
      (c := false) (by simp) (by simp; omega) (by simp) (by simp) (by simp) (by simp))).mono
      (t' := factorTime w.length) (by simp [factorTime]; omega)
  | false :: z =>
    have hr : FactorRuns 1 (factorCfg (some firstA) false r s (false :: z) x.reverse [] [] [] [])
        (factorCfg (some clearAll) false none none z x.reverse [] [] [] []) := by
      refine .step ?_
      simp [factorCfg, factorProgram, factorReject]
      funext k; fin_cases k <;> simp [Function.update]
    simp only [List.length_cons] at hw
    simpa [factorVerdict, hd, pairDecode] using ((h.trans hr).trans (factor_clear w.length
      (c := false) (by omega) (by simp; omega) (by simp) (by simp) (by simp) (by simp))).mono
      (t' := factorTime w.length) (by simp [factorTime]; omega)
  | [true] =>
    have hr : FactorRuns 2 (factorCfg (some firstA) false r s [true] x.reverse [] [] [] [])
        (factorCfg (some clearAll) false none none [] x.reverse [] [] [] []) := by
      refine (FactorRuns.step (b :=
        factorCfg (some bitA) false (some true) s [] x.reverse [] [] [] []) ?_).trans (.step ?_)
      · simp [factorCfg, factorProgram]
        funext k; fin_cases k <;> simp [Function.update]
      · simp [factorCfg, factorProgram, factorReadBit, factorReject]
    simpa [factorVerdict, hd, pairDecode] using ((h.trans hr).trans (factor_clear w.length
      (c := false) (by simp) (by simp; omega) (by simp) (by simp) (by simp) (by simp))).mono
      (t' := factorTime w.length) (by simp [factorTime]; omega)
  | true :: b :: z =>
    simp only [List.length_cons] at hw
    have h1 : FactorRuns 2
        (factorCfg (some firstA) false r s (true :: b :: z) x.reverse [] [] [] [])
        (factorCfg (some readA) false (some b) s z x.reverse [b] [] [] []) := by
      refine (FactorRuns.step (b :=
        factorCfg (some bitA) false (some true) s (b :: z) x.reverse [] [] [] []) ?_).trans
          (.step ?_)
      · simp [factorCfg, factorProgram]
        funext k; fin_cases k <;> simp [Function.update]
      · simp [factorCfg, factorProgram, factorReadBit]
        funext k; fin_cases k <;> simp [Function.update]
    rcases factor_readA z x.reverse [b] (some b) s with
      ⟨a, v, hd2, r', s', h2⟩ | ⟨hd2, S₀, S₂, l₀, l₂, h2⟩
    swap
    · have hc := factor_clear w.length (c := false) (r := none) (s := none) (S₀ := S₀)
        (S₁ := x.reverse) (S₂ := S₂) (S₃ := []) (S₄ := []) (S₅ := []) (by omega) (by simp; omega)
        (by simp at l₂; omega) (by simp) (by simp) (by simp)
      simpa [factorVerdict, hd, pairDecode, hd2] using (((h.trans h1).trans h2).trans hc).mono
        (t' := factorTime w.length) (by simp [factorTime]; omega)
    have hz : 2 * a.length + 1 + v.length = z.length := by
      rw [eq_pairCode_of_pairDecode hd2, length_pairCode]
    match v with
    | [] =>
      have hr : FactorRuns 1
          (factorCfg (some firstB) false r' s' [] x.reverse (a.reverse ++ [b]) [] [] [])
          (factorCfg (some clearAll) false none none [] x.reverse (a.reverse ++ [b]) [] [] []) := by
        refine .step ?_
        simp [factorCfg, factorProgram, factorReadBit, factorReject]
      simpa [factorVerdict, hd, pairDecode, hd2] using ((((h.trans h1).trans h2).trans hr).trans
        (factor_clear w.length (c := false) (by simp) (by simp; omega) (by simp; omega) (by simp)
          (by simp) (by simp))).mono (t' := factorTime w.length) (by simp [factorTime]; omega)
    | e :: v =>
      simp only [List.length_cons] at hz
      have h3 : FactorRuns 1
          (factorCfg (some firstB) false r' s' (e :: v) x.reverse (a.reverse ++ [b]) [] [] [])
          (factorCfg (some readB) false (some e) s' v x.reverse (a.reverse ++ [b]) [] [] [e]) := by
        refine .step ?_
        simp [factorCfg, factorProgram, factorReadBit]
        funext k; fin_cases k <;> simp [Function.update]
      have h4 := factor_readB v [e] x.reverse (a.reverse ++ [b]) (some e) s'
      obtain ⟨first, hfl, hfv, h5⟩ := factor_addRound (v.length + 2)
        (B := [e].reverse ++ v ++ [true])
        (P := []) (X := x.reverse) (A := a.reverse ++ [b]) (r := none) (s := s') (by simp)
        (by simp)
      obtain ⟨out, hol, hov, h6⟩ := factor_horner (3 * w.length + 3)
        ([e].reverse ++ v ++ [true]) x.reverse (by simp; omega) (a.reverse ++ [b]) first none
        (by simp; omega)
      have h7 := factor_turnX x.reverse ([e].reverse ++ v ++ [true]) out [] false none none
      have h8 := factor_compare (3 * w.length + 3) (c := false) (r := none) (s := none)
        (B := [e].reverse ++ v ++ [true]) (P := out) (T := x.reverse.reverse ++ []) hol
        (by simp; omega)
      have h9 := factor_clear (3 * w.length + 3) (r := none) (s := none)
        (c := !false && decide (binaryValue out = binaryValue (x.reverse.reverse ++ [])))
        (S₀ := []) (S₁ := []) (S₂ := []) (S₃ := [e].reverse ++ v ++ [true]) (S₄ := []) (S₅ := [])
        (by simp) (by simp) (by simp) (by simp; omega) (by simp) (by simp)
      have hans : (!false && decide (binaryValue out = binaryValue (x.reverse.reverse ++ []))) =
          factorVerdict w := by
        simp [factorVerdict, hd, pairDecode, hd2, binaryValue_append, binaryValue_cons, hov, hfv,
          binaryValue, pow_succ]
        ring_nf
      rw [hans] at h8 h9
      refine ((((((((((h.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).trans
        h7).trans h8)).trans h9).mono ?_
      have ha : a.length + 1 ≤ w.length := by omega
      have := Nat.mul_le_mul_right (3 * (3 * w.length + 3) + 5) ha
      simp [factorTime] at this ⊢
      nlinarith

/-- The multiplying machine. -/
def factorMachine : FinTM2 where
  K := Fin 6
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := FactorLabel
  main := readX
  σ := FactorState
  initialState := (none, none, false)
  m := factorProgram

theorem factorVerdict_polyTime : PolyTimeComputableOn id encodeBool factorVerdict := by
  refine ⟨{
    tm := factorMachine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 9 * Polynomial.X * Polynomial.X + 40 * Polynomial.X + 40
    outputsFun := fun w => Classical.choice ?_ }⟩
  obtain ⟨h⟩ := factor_spec w
  have hi : initList factorMachine w =
      factorCfg (some readX) false none none w [] [] [] [] [] := by
    unfold factorCfg initList
    congr 1
    funext (k : Fin 6)
    fin_cases k <;> rfl
  have hh : haltList factorMachine [factorVerdict w] =
      factorCfg none false none none [factorVerdict w] [] [] [] [] [] := by
    unfold factorCfg haltList
    congr 1
    funext (k : Fin 6)
    fin_cases k <;> rfl
  refine ⟨?_⟩
  dsimp only [id_eq, Equiv.invFun_as_coe, Equiv.refl_symm, Equiv.coe_refl]
  erw [List.map_id, List.map_id]
  change EvalsToInTime _ _ (some (haltList factorMachine [factorVerdict w])) _
  erw [hi, hh]
  have e : (9 * Polynomial.X * Polynomial.X + 40 * Polynomial.X + 40 : Polynomial ℕ).eval
      w.length =
      factorTime w.length := by simp [factorTime]
  rw [e]
  exact h

/-- The strings with the value of a product of two numbers greater than one form a language in NP:
a pair of factors is a certificate. -/
theorem compositeStrings_mem_NP : compositeStrings ∈ NP := by
  refine ⟨3 * Polynomial.X + 1, {w | factorVerdict w = true},
    ⟨factorVerdict, factorVerdict_polyTime, fun _ => Iff.rfl⟩, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨m, n, hm, hn, he⟩
    obtain ⟨a, ha, rfl⟩ := exists_binaryValue_append_true m hm
    obtain ⟨b, hb, rfl⟩ := exists_binaryValue_append_true n hn
    refine ⟨pairCode a b, ?_, ?_⟩
    · have hx := binaryValue_lt x
      have la : 2 ^ a.length < 2 ^ x.length := by
        refine lt_of_le_of_lt (le_trans ?_ (Nat.le_mul_of_pos_right _ (by omega))) (he ▸ hx)
        simp [binaryValue_append_true]
      have lb : 2 ^ b.length < 2 ^ x.length := by
        refine lt_of_le_of_lt (le_trans ?_ (Nat.le_mul_of_pos_left _ (by omega))) (he ▸ hx)
        simp [binaryValue_append_true]
      rw [Nat.pow_lt_pow_iff_right (by norm_num)] at la lb
      simp [length_pairCode]
      omega
    · show factorVerdict (pairCode x (pairCode a b)) = true
      simp [factorVerdict, ha, hb, he]
  · rintro ⟨y, -, hy⟩
    change factorVerdict (pairCode x y) = true at hy
    simp only [factorVerdict, pairDecode_pairCode] at hy
    split at hy
    · simp at hy
    · rename_i a b _
      simp only [ne_eq, decide_eq_true_eq] at hy
      refine ⟨_, _, ?_, ?_, hy.2.2⟩ <;> rw [binaryValue_append_true]
      · have := Nat.one_lt_two_pow (n := a.length) (by simpa using hy.1)
        omega
      · have := Nat.one_lt_two_pow (n := b.length) (by simpa using hy.2.1)
        omega

end Canon.Complexity

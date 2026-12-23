import Canon.Lemmas.TM2.Run
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Vector
import Mathlib.SetTheory.Cardinal.Finite

/-!
# A stack machine that compares two binary words letter by letter

`Turing.FinTM2.submaskComputer` reads the marked concatenation of two binary words `x` and `y`
(the letters of `x` marked left, then the letters of `y` marked right) and outputs one letter:
whether `y` is a submask of the mirror image of `x`, that is, whether the two words have the same
length and `y` has the letter `true` only where the mirrored `x` has it. It halts after
`x.length + max x.length y.length + 2` steps. A word with `k` letters `true` has `2 ^ k`
submasks, so this machine is a verifier that really reads both words and whose number of accepted
certificates is not a function of the length alone.

The file starts with the count of all words of a given length.

## Main declarations

* `List.card_length_eq`, `List.card_length_eq_and_le`: over an alphabet with `c` letters there
  are `c ^ n` words of length `n`, and at most `c ^ n` of them have a given property.
* `Turing.submask`, `Turing.submasks`, `Turing.card_submask`: submasks and their number.
* `Turing.FinTM2.submaskComputer`, `Turing.FinTM2.submaskAux`: the machine, bare and with its
  alphabets.
* `Turing.FinTM2.submaskComputer_stepsTo`, `Turing.FinTM2.submaskAux_outputsInTime`: its run.
-/

namespace List

variable (α : Type*) [Fintype α]

/-- There are `(Fintype.card α) ^ n` words of length `n` over a finite alphabet `α`. -/
theorem card_length_eq (n : ℕ) :
    Nat.card {y : List α // y.length = n} = Fintype.card α ^ n := by
  have h : Nat.card (List.Vector α n) = Fintype.card α ^ n := by
    rw [Nat.card_eq_fintype_card, card_vector]
  exact h

/-- At most `(Fintype.card α) ^ n` words of length `n` have a given property. -/
theorem card_length_eq_and_le (n : ℕ) (P : List α → Prop) :
    Nat.card {y : List α // y.length = n ∧ P y} ≤ Fintype.card α ^ n := by
  rw [← card_length_eq α n]
  have : Finite {y : List α // y.length = n} := inferInstanceAs (Finite (List.Vector α n))
  exact Nat.card_le_card_of_injective
    (fun y : {y : List α // y.length = n ∧ P y} => (⟨y.1, y.2.1⟩ : {y : List α // y.length = n}))
    (fun y y' h => Subtype.ext (by simpa using congrArg Subtype.val h))

/-- If every word of length `n` has the property `P`, then `(Fintype.card α) ^ n` words of
length `n` have it. -/
theorem card_length_eq_and_of_forall (n : ℕ) (P : List α → Prop) (h : ∀ y, y.length = n → P y) :
    Nat.card {y : List α // y.length = n ∧ P y} = Fintype.card α ^ n := by
  rw [← card_length_eq α n]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun y => ⟨fun h' => h'.1, fun h' => ⟨h', h y h'⟩⟩)

end List

namespace Turing

/-- `submask l y`: the binary words `l` and `y` have the same length and, position by position,
`y` has the letter `true` only where `l` has it. -/
def submask : List Bool → List Bool → Bool
  | [], [] => true
  | a :: l, b :: y => (!b || a) && submask l y
  | _, _ => false

namespace FinTM2

open StateTransition TM2

/-- The alphabets of `submaskComputer`: the input stack `none` holds marked bits, the output
stack `some true` and the work stack `some false` hold bits. -/
abbrev submaskΓ : Option Bool → Type
  | none => Bool ⊕ Bool
  | some _ => Bool

/-- The stacks of `submaskComputer`: `i` on the input stack, `o` on the output stack and `l` on
the work stack. -/
def submaskStk (i : List (Bool ⊕ Bool)) (o l : List Bool) : ∀ k, List (submaskΓ k)
  | none => i
  | some true => o
  | some false => l

/-- The verdict on a pair of popped letters: both are present and the bit from the input is
`true` only if the bit from the work stack is. -/
def submaskLeq : Option (Bool ⊕ Bool) → Option Bool → Bool
  | some c, some a => !(c.elim id id) || a
  | _, _ => false

/-- The program of `submaskComputer`. At the label `false` it pops an input letter: a letter
marked left is pushed, without its mark, on the work stack and the label is kept; any other
outcome leads to the label `true`. At the label `true` it pops the work stack; if neither this
pop nor the last pop of the input found a letter, it writes the verdict and halts; otherwise it
updates the verdict by comparing the two popped letters and pops the next input letter. -/
def submaskProg : Bool →
    TM2.Stmt submaskΓ Bool (Option (Bool ⊕ Bool) × Option Bool × Bool)
  | false =>
    Stmt.pop none (fun s o => (o, s.2))
      (Stmt.branch (fun s => s.1.elim false Sum.isLeft)
        (Stmt.push (some false) (fun s => s.1.elim false (Sum.elim id id))
          (Stmt.goto fun _ => false))
        (Stmt.goto fun _ => true))
  | true =>
    Stmt.pop (some false) (fun s o => (s.1, o, s.2.2))
      (Stmt.branch (fun s => s.1.isNone && s.2.1.isNone)
        (Stmt.push (some true) (fun s => s.2.2)
          (Stmt.load (fun _ => (none, none, true)) Stmt.halt))
        (Stmt.load (fun s => (s.1, s.2.1, s.2.2 && submaskLeq s.1 s.2.1))
          (Stmt.pop none (fun s o => (o, s.2)) (Stmt.goto fun _ => true))))

/-- The machine that, on the marked concatenation of two binary words `x` and `y`, decides
whether `y` is a submask of the mirror image of `x`. -/
abbrev submaskComputer : FinTM2 where
  K := Option Bool
  k₀ := none
  k₁ := some true
  Γ := submaskΓ
  Λ := Bool
  main := false
  σ := Option (Bool ⊕ Bool) × Option Bool × Bool
  initialState := (none, none, true)
  Γk₀Fin := (inferInstance : Fintype (Bool ⊕ Bool))
  m := submaskProg

/-- The input stack of `submaskStk i o l`. -/
@[simp] theorem submaskStk_none (i : List (Bool ⊕ Bool)) (o l : List Bool) :
    submaskStk i o l none = i := rfl

/-- The output stack of `submaskStk i o l`. -/
@[simp] theorem submaskStk_true (i : List (Bool ⊕ Bool)) (o l : List Bool) :
    submaskStk i o l (some true) = o := rfl

/-- The work stack of `submaskStk i o l`. -/
@[simp] theorem submaskStk_false (i : List (Bool ⊕ Bool)) (o l : List Bool) :
    submaskStk i o l (some false) = l := rfl

/-- Replacing the input stack. -/
@[simp] theorem update_submaskStk_none (i i' : List (Bool ⊕ Bool)) (o l : List Bool) :
    Function.update (submaskStk i o l) none i' = submaskStk i' o l := by
  funext k; rcases k with _ | _ | _ <;> rfl

/-- Replacing the output stack. -/
@[simp] theorem update_submaskStk_true (i : List (Bool ⊕ Bool)) (o o' l : List Bool) :
    Function.update (submaskStk i o l) (some true) o' = submaskStk i o' l := by
  funext k; rcases k with _ | _ | _ <;> rfl

/-- Replacing the work stack. -/
@[simp] theorem update_submaskStk_false (i : List (Bool ⊕ Bool)) (o l l' : List Bool) :
    Function.update (submaskStk i o l) (some false) l' = submaskStk i o l' := by
  funext k; rcases k with _ | _ | _ <;> rfl

/-- The initial configuration of `submaskComputer`. -/
theorem submaskComputer_initList (w : List (Bool ⊕ Bool)) :
    initList submaskComputer w = ⟨some false, (none, none, true), submaskStk w [] []⟩ := by
  unfold initList
  congr 1
  funext k
  rcases k with _ | _ | _ <;> rfl

/-- The halting configurations of `submaskComputer`. -/
theorem submaskComputer_haltList (v : List Bool) :
    haltList submaskComputer v = ⟨none, (none, none, true), submaskStk [] v []⟩ := by
  unfold haltList
  congr 1
  funext k
  rcases k with _ | _ | _ <;> rfl

/-- First loop, a letter marked left: its bit goes to the work stack. -/
theorem submaskComputer_step_inl (s : Option (Bool ⊕ Bool) × Option Bool × Bool) (b : Bool)
    (w : List (Bool ⊕ Bool)) (l : List Bool) :
    submaskComputer.step ⟨some false, s, submaskStk (Sum.inl b :: w) [] l⟩ =
      some ⟨some false, (some (Sum.inl b), s.2), submaskStk w [] (b :: l)⟩ := by
  simp [FinTM2.step, TM2.step, submaskProg, TM2.stepAux]
  rfl

/-- First loop, a letter marked right: the machine keeps it in its state and enters the second
loop. -/
theorem submaskComputer_step_inr (s : Option (Bool ⊕ Bool) × Option Bool × Bool) (b : Bool)
    (w : List (Bool ⊕ Bool)) (l : List Bool) :
    submaskComputer.step ⟨some false, s, submaskStk (Sum.inr b :: w) [] l⟩ =
      some ⟨some true, (some (Sum.inr b), s.2), submaskStk w [] l⟩ := by
  simp [FinTM2.step, TM2.step, submaskProg, TM2.stepAux]
  rfl

/-- First loop, empty input: the machine enters the second loop. -/
theorem submaskComputer_step_nil (s : Option (Bool ⊕ Bool) × Option Bool × Bool)
    (l : List Bool) :
    submaskComputer.step ⟨some false, s, submaskStk [] [] l⟩ =
      some ⟨some true, (none, s.2), submaskStk [] [] l⟩ := by
  simp [FinTM2.step, TM2.step, submaskProg, TM2.stepAux]
  rfl

/-- Second loop, nothing left to compare: the machine writes its verdict and halts. -/
theorem submaskComputer_step_done (a : Option Bool) (ok : Bool) :
    submaskComputer.step ⟨some true, (none, a, ok), submaskStk [] [] []⟩ =
      some (haltList submaskComputer [ok]) := by
  rw [submaskComputer_haltList]
  simp [FinTM2.step, TM2.step, submaskProg, TM2.stepAux]
  rfl

/-- Second loop, a letter of the second word in hand or a letter on the work stack: the machine
updates its verdict and takes the next letter of the second word in hand. -/
theorem submaskComputer_step_compare (c : Option (Bool ⊕ Bool)) (a : Option Bool) (ok : Bool)
    (w : List (Bool ⊕ Bool)) (l : List Bool) (h : c.isSome = true ∨ l ≠ []) :
    submaskComputer.step ⟨some true, (c, a, ok), submaskStk w [] l⟩ =
      some ⟨some true, (w.head?, l.head?, ok && submaskLeq c l.head?),
        submaskStk w.tail [] l.tail⟩ := by
  have h' : (c.isNone && l.head?.isNone) = false := by
    rcases h with h | h
    · cases c <;> simp_all
    · cases l <;> simp_all
  simp [FinTM2.step, TM2.step, submaskProg, TM2.stepAux, h']
  rfl

/-- The first loop: the first word is moved, mirrored and without marks, to the work stack,
and the first letter of the second word is taken in hand. -/
theorem submaskComputer_stepsTo_split (s : Option (Bool ⊕ Bool) × Option Bool × Bool)
    (x y l : List Bool) :
    StepsTo submaskComputer.step (x.length + 1)
      ⟨some false, s, submaskStk (x.map Sum.inl ++ y.map Sum.inr) [] l⟩
      ⟨some true, ((y.map Sum.inr).head?, s.2),
        submaskStk (y.map Sum.inr).tail [] (x.reverse ++ l)⟩ := by
  induction x generalizing s l with
  | nil =>
    cases y with
    | nil => exact StepsTo.single (submaskComputer_step_nil s l)
    | cons b y => exact StepsTo.single (submaskComputer_step_inr s b _ l)
  | cons a x ih =>
    have h := ih (some (Sum.inl a), s.2) (a :: l)
    rw [List.reverse_cons, List.append_assoc]
    exact StepsTo.head (submaskComputer_step_inl s a _ l) h

/-- The second loop: the word `y` (its first letter in hand, the rest on the input stack) is
compared with the word `l` on the work stack, and the verdict is written. -/
theorem submaskComputer_stepsTo_compare (a : Option Bool) (ok : Bool) (y l : List Bool) :
    StepsTo submaskComputer.step (max l.length y.length + 1)
      ⟨some true, ((y.map Sum.inr).head?, a, ok), submaskStk (y.map Sum.inr).tail [] l⟩
      (haltList submaskComputer [ok && submask l y]) := by
  induction y generalizing l a ok with
  | nil =>
    induction l generalizing a ok with
    | nil =>
      have h := submaskComputer_step_done a ok
      simp only [submask, Bool.and_true]
      exact StepsTo.single h
    | cons a' l ih =>
      have h := submaskComputer_step_compare none a ok [] (a' :: l) (Or.inr (by simp))
      have h' := ih (some a') (ok && submaskLeq none (some a'))
      have e : (ok && submaskLeq none (some a') && submask l []) = (ok && submask (a' :: l) []) := by
        simp [submask, submaskLeq]
      rw [e] at h'
      have e' : max (a' :: l).length ([] : List Bool).length + 1 =
          max l.length ([] : List Bool).length + 1 + 1 := by simp
      rw [e']
      exact StepsTo.head h h'
  | cons b y ih =>
    cases l with
    | nil =>
      have h := submaskComputer_step_compare (some (Sum.inr b)) a ok ((y.map Sum.inr)) []
        (Or.inl rfl)
      have h' := ih none (ok && submaskLeq (some (Sum.inr b)) none) []
      have e : (ok && submaskLeq (some (Sum.inr b)) none && submask [] y) =
          (ok && submask [] (b :: y)) := by
        simp [submask, submaskLeq]
      rw [e] at h'
      have e' : max ([] : List Bool).length (b :: y).length + 1 =
          max ([] : List Bool).length y.length + 1 + 1 := by simp
      rw [e']
      exact StepsTo.head h h'
    | cons a' l =>
      have h := submaskComputer_step_compare (some (Sum.inr b)) a ok ((y.map Sum.inr)) (a' :: l)
        (Or.inl rfl)
      have h' := ih (some a') (ok && submaskLeq (some (Sum.inr b)) (some a')) l
      have e : (ok && submaskLeq (some (Sum.inr b)) (some a') && submask l y) =
          (ok && submask (a' :: l) (b :: y)) := by
        simp [submask, submaskLeq, Bool.and_assoc]
      rw [e] at h'
      have e' : max (a' :: l).length (b :: y).length + 1 = max l.length y.length + 1 + 1 := by
        simp
      rw [e']
      exact StepsTo.head h h'

/-- On the marked concatenation of `x` and `y`, `submaskComputer` halts with the one-letter
output `submask x.reverse y` after `x.length + max x.length y.length + 2` steps. -/
theorem submaskComputer_stepsTo (x y : List Bool) :
    StepsTo submaskComputer.step (x.length + 1 + (max x.length y.length + 1))
      (initList submaskComputer (x.map Sum.inl ++ y.map Sum.inr))
      (haltList submaskComputer [submask x.reverse y]) := by
  rw [submaskComputer_initList]
  have h₁ := submaskComputer_stepsTo_split (none, none, true) x y []
  have h₂ := submaskComputer_stepsTo_compare none true y (x.reverse ++ [])
  rw [List.append_nil] at h₁ h₂
  rw [List.length_reverse, Bool.true_and] at h₂
  exact h₁.trans h₂

/-- `submaskComputer` with its input and output alphabets. -/
def submaskAux : TM2ComputableAux (Bool ⊕ Bool) Bool where
  tm := submaskComputer
  inputAlphabet := Equiv.refl (Bool ⊕ Bool)
  outputAlphabet := Equiv.refl Bool

/-- In terms of the alphabets: on the marked concatenation of `x` and `y`, the machine
`submaskAux` outputs the letter `submask x.reverse y` within `2 * (x.length + y.length) + 2`
steps. -/
theorem submaskAux_outputsInTime (x y : List Bool) :
    Nonempty (TM2OutputsInTime submaskAux.tm
      ((x.map Sum.inl ++ y.map Sum.inr).map submaskAux.inputAlphabet.invFun)
      (some ([submask x.reverse y].map submaskAux.outputAlphabet.invFun))
      (2 * (x.length + y.length) + 2)) := by
  have e₁ : (x.map Sum.inl ++ y.map Sum.inr).map submaskAux.inputAlphabet.invFun =
      x.map Sum.inl ++ y.map Sum.inr := List.map_id _
  have e₂ : [submask x.reverse y].map submaskAux.outputAlphabet.invFun =
      [submask x.reverse y] := List.map_id _
  rw [e₁, e₂]
  refine nonempty_outputsInTime_iff.2 ⟨_, ?_, submaskComputer_stepsTo x y⟩
  have := max_le_iff.2 ⟨Nat.le_add_right x.length y.length, Nat.le_add_left y.length x.length⟩
  omega

end FinTM2

/-- A submask has the length of its mask. -/
theorem length_eq_of_submask {l y : List Bool} (h : submask l y = true) : y.length = l.length := by
  induction l generalizing y with
  | nil => cases y with
    | nil => rfl
    | cons b y => simp [submask] at h
  | cons a l ih => cases y with
    | nil => simp [submask] at h
    | cons b y =>
      simp only [submask, Bool.and_eq_true] at h
      simp [ih h.2]

/-- The set of submasks of a binary word. -/
def submasks : List Bool → Finset (List Bool)
  | [] => {[]}
  | a :: l => (((if a then Finset.univ else {false}) ×ˢ submasks l).image fun p => p.1 :: p.2)

/-- A word lies in `submasks l` exactly when it is a submask of `l`. -/
theorem mem_submasks {l y : List Bool} : y ∈ submasks l ↔ submask l y = true := by
  induction l generalizing y with
  | nil => cases y <;> simp [submasks, submask]
  | cons a l ih =>
    cases y with
    | nil => simp [submasks, submask]
    | cons b y =>
      simp only [submasks, Finset.mem_image, Finset.mem_product, Prod.exists, List.cons.injEq,
        submask, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨b', y', ⟨hb, hy⟩, rfl, rfl⟩
        refine ⟨?_, hy⟩
        cases a <;> simp_all
      · rintro ⟨hb, hy⟩
        refine ⟨b, y, ⟨?_, hy⟩, rfl, rfl⟩
        cases a <;> simp_all

/-- A binary word with `k` letters `true` has `2 ^ k` submasks. -/
theorem card_submasks (l : List Bool) : (submasks l).card = 2 ^ l.count true := by
  induction l with
  | nil => simp [submasks]
  | cons a l ih =>
    rw [submasks, Finset.card_image_of_injective _ (fun p q h => by
      simp only [List.cons.injEq] at h
      exact Prod.ext h.1 h.2), Finset.card_product, ih]
    cases a
    · simp
    · simp [pow_succ, mul_comm]

/-- The number of submasks of a binary word with `k` letters `true`, counted among the words of
its length, is `2 ^ k`. -/
theorem card_submask (l : List Bool) :
    Nat.card {y : List Bool // y.length = l.length ∧ submask l y = true} = 2 ^ l.count true := by
  rw [← card_submasks l, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun y => by
    rw [mem_submasks]
    exact ⟨fun h => h.2, fun h => ⟨length_eq_of_submask h, h⟩⟩)

end Turing

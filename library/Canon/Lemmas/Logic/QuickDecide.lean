/-
Decisions about finitely many cases that the kernel runs fast.
-/
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Sigma.Basic
import Mathlib.Data.Sum.Basic

/-!
# Decisions that the kernel runs fast

To decide a statement about all elements of a finite type by `decide +kernel`, the instances of
Mathlib go through finite sets of elements.  The instances here run through the numbers below a
bound, the entries of a list or the cases of a type by the recursor, which takes the kernel a
fraction of the time.  `attribute [local instance 5000]` makes them available.

## Main definitions

* `QuickDecide.allBelow`, `QuickDecide.anyBelow`, `QuickDecide.allOf`: whether a check holds for all
  or for some numbers below a bound or on a list.
-/

namespace QuickDecide

/-- Whether a check holds for all numbers below `n`. -/
def allBelow (n : ℕ) (p : ℕ → Bool) : Bool :=
  Nat.rec true (fun i h => Bool.rec false h (p i)) n

/-- Whether a check holds for some number below `n`. -/
def anyBelow (n : ℕ) (p : ℕ → Bool) : Bool :=
  Nat.rec false (fun i h => Bool.rec h true (p i)) n

/-- Whether a check holds for all elements of a list. -/
def allOf {α : Type*} (L : List α) (p : α → Bool) : Bool :=
  List.rec true (fun a _ h => Bool.rec false h (p a)) L

theorem allBelow_iff {n : ℕ} {p : ℕ → Bool} : allBelow n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
  | succ n ih =>
    have : allBelow (n + 1) p = (p n && allBelow n p) := by
      cases h : p n <;> simp [allBelow, h]
    rw [this, Bool.and_eq_true, ih]
    exact ⟨fun h i hi => (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (h.2 i) fun e => e ▸ h.1,
      fun h => ⟨h n n.lt_succ_self, fun i hi => h i (hi.trans n.lt_succ_self)⟩⟩

theorem anyBelow_iff {n : ℕ} {p : ℕ → Bool} : anyBelow n p = true ↔ ∃ i < n, p i = true := by
  induction n with
  | zero =>
    exact ⟨fun h => absurd h Bool.false_ne_true, fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    have : anyBelow (n + 1) p = (p n || anyBelow n p) := by
      cases h : p n <;> simp [anyBelow, h]
    rw [this, Bool.or_eq_true, ih]
    exact ⟨fun h => h.elim (fun h => ⟨n, n.lt_succ_self, h⟩) fun ⟨i, hi, h⟩ =>
      ⟨i, hi.trans n.lt_succ_self, h⟩, fun ⟨i, hi, h⟩ => (Nat.lt_succ_iff_lt_or_eq.1 hi).elim
        (fun hi => .inr ⟨i, hi, h⟩) fun e => .inl (e ▸ h)⟩

theorem allOf_iff {α : Type*} {L : List α} {p : α → Bool} :
    allOf L p = true ↔ ∀ a ∈ L, p a = true := by
  induction L with
  | nil => exact ⟨fun _ _ h => absurd h List.not_mem_nil, fun _ => rfl⟩
  | cons a L ih =>
    have : allOf (a :: L) p = (p a && allOf L p) := by
      cases h : p a <;> simp [allOf, h]
    rw [this, Bool.and_eq_true, ih, List.forall_mem_cons]

/-- All elements of `Fin n`, by the numbers below `n`. -/
abbrev forallFin {n : ℕ} [NeZero n] {p : Fin n → Prop} [DecidablePred p] :
    Decidable (∀ i, p i) :=
  decidable_of_bool (allBelow n fun i => decide (p (Fin.ofNat n i))) <| by
    simp only [allBelow_iff, decide_eq_true_eq]
    exact ⟨fun h i => Fin.ofNat_val_eq_self i ▸ h i i.2, fun h i _ => h _⟩

/-- Some element of `Fin n`, by the numbers below `n`. -/
abbrev existsFin {n : ℕ} [NeZero n] {p : Fin n → Prop} [DecidablePred p] :
    Decidable (∃ i, p i) :=
  decidable_of_bool (anyBelow n fun i => decide (p (Fin.ofNat n i))) <| by
    simp only [anyBelow_iff, decide_eq_true_eq]
    exact ⟨fun ⟨_, _, h⟩ => ⟨_, h⟩, fun ⟨i, h⟩ => ⟨i, i.2, (Fin.ofNat_val_eq_self i).symm ▸ h⟩⟩

/-- All entries of a list. -/
abbrev forallMem {α : Type*} {L : List α} {p : α → Prop} [DecidablePred p] :
    Decidable (∀ a ∈ L, p a) :=
  decidable_of_bool (allOf L fun a => decide (p a)) <| by simp only [allOf_iff, decide_eq_true_eq]

/-- All numbers below a bound. -/
abbrev forallLt {n : ℕ} {p : ℕ → Prop} [DecidablePred p] :
    Decidable (∀ i < n, p i) :=
  decidable_of_bool (allBelow n fun i => decide (p i)) <| by
    simp only [allBelow_iff, decide_eq_true_eq]

/-- Both truth values. -/
abbrev forallBool {p : Bool → Prop} [DecidablePred p] : Decidable (∀ b, p b) :=
  decidable_of_iff (p false ∧ p true) Bool.forall_bool.symm

/-- All elements of a sum of types, by its two parts. -/
abbrev forallSum {α β : Type*} {p : α ⊕ β → Prop}
    [Decidable (∀ a, p (.inl a))] [Decidable (∀ b, p (.inr b))] : Decidable (∀ x, p x) :=
  decidable_of_iff ((∀ a, p (.inl a)) ∧ ∀ b, p (.inr b)) Sum.forall.symm

/-- All elements of a sum of a family of types. -/
abbrev forallSigma {α : Type*} {β : α → Type*} {p : (Σ a, β a) → Prop}
    [Decidable (∀ a b, p ⟨a, b⟩)] : Decidable (∀ x, p x) :=
  decidable_of_iff (∀ a b, p ⟨a, b⟩) Sigma.forall.symm

/-- A function on `Fin (n + 1)` by its first value and the others. -/
def consFun {n : ℕ} {α : Type*} (a : α) (f : Fin n → α) : Fin (n + 1) → α
  | ⟨0, _⟩ => a
  | ⟨i + 1, h⟩ => f ⟨i, Nat.lt_of_succ_lt_succ h⟩

theorem forall_consFun {n : ℕ} {α : Type*} {p : (Fin (n + 1) → α) → Prop} :
    (∀ a f, p (consFun a f)) ↔ ∀ f, p f :=
  ⟨fun h f => (funext fun | ⟨0, _⟩ => rfl | ⟨_ + 1, _⟩ => rfl :
    consFun (f 0) (fun i => f i.succ) = f) ▸ h _ _, fun h _ _ => h _⟩

/-- The function on no element. -/
abbrev forallFunZero {α : Type*} {p : (Fin 0 → α) → Prop}
    [Decidable (p Fin.elim0)] : Decidable (∀ f, p f) :=
  decidable_of_iff (p Fin.elim0) ⟨fun h f => Subsingleton.elim Fin.elim0 f ▸ h, fun h => h _⟩

/-- All functions on `Fin (n + 1)`, by their first values. -/
abbrev forallFunSucc {n : ℕ} {α : Type*} {p : (Fin (n + 1) → α) → Prop}
    [Decidable (∀ a f, p (consFun a f))] : Decidable (∀ f, p f) :=
  decidable_of_iff _ forall_consFun

end QuickDecide

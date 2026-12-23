import Canon.Other.Proofs.Lemmas.Category.Frobenius.NormalForm.Word
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Setoid.Basic

/-!
# The invariant of a word of Frobenius operations

Read as a surface, a word from `0` to `m` has closed components, each with a genus, and components
that meet a class of the `m` outputs, again each with a genus. This is the invariant of the word. It
is computed operation by operation: a product within a component raises its genus and between two
components joins them, a coproduct adds an output, and a counit removes one.

## Main definitions

* `FrobeniusWord.Invariant m`: closed genera and components meeting the outputs.
* `FrobeniusWord.act`: the effect of a word on invariants.
* `FrobeniusWord.invariant`: the invariant of a word from `0`.
-/

namespace Canon.FrobeniusWord

/-- The genera of closed components, and components meeting `m` outputs with their genera. -/
@[ext]
structure Invariant (m : ℕ) where
  /-- The genera of the components that meet no output. -/
  closed : Multiset ℕ
  /-- Two outputs are related when they lie on one component. -/
  rel : Setoid (Fin m)
  /-- The genus of the component of an output. -/
  genus : Fin m → ℕ
  genus_congr : ∀ ⦃i j⦄, rel i j → genus i = genus j

namespace Invariant

variable {m k : ℕ}

/-- No component at all. -/
def empty : Invariant 0 where
  closed := 0
  rel := ⊥
  genus := fun i => i.elim0
  genus_congr i := i.elim0

/-- The invariant with its outputs relabelled along a map. -/
def comap (f : Fin k → Fin m) (U : Invariant m) : Invariant k where
  closed := U.closed
  rel := U.rel.comap f
  genus := U.genus ∘ f
  genus_congr _ _ h := U.genus_congr h

/-- The invariant with the first output forgotten. -/
def tail (U : Invariant (m + 1)) : Invariant m :=
  U.comap Fin.succ

/-- One more closed component. -/
def addClosed (g : ℕ) (U : Invariant m) : Invariant m :=
  { U with closed := g ::ₘ U.closed }

/-- One more component, meeting a new first output alone. -/
def cons (g : ℕ) (U : Invariant m) : Invariant (m + 1) where
  closed := U.closed
  rel :=
    { r := fun i j =>
        Fin.cases (j = 0) (fun i => Fin.cases False (fun j => U.rel i j) j) i
      iseqv := by
        refine ⟨fun i => ?_, fun {i j} => ?_, fun {i j l} => ?_⟩
        · induction i using Fin.cases with
          | zero => simp
          | succ i => simp
        · induction i using Fin.cases <;> induction j using Fin.cases <;>
            simp [Fin.succ_ne_zero]
          exact U.rel.symm
        · induction i using Fin.cases <;> induction j using Fin.cases <;>
            induction l using Fin.cases <;> simp [Fin.succ_ne_zero]
          exact U.rel.trans }
  genus := Fin.cons g U.genus
  genus_congr i j := by
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact fun _ => rfl
    · exact fun h => absurd h (Fin.succ_ne_zero _)
    · exact False.elim
    · exact fun h => by simpa using U.genus_congr h

/-- A new first output on the component of the output `i`. -/
def join (i : Fin m) (U : Invariant m) : Invariant (m + 1) :=
  U.comap (Fin.cases i fun j => j)

open Classical in
/-- `n` more handles on the component of the output `i`. -/
noncomputable def addGenus (i : Fin m) (n : ℕ) (U : Invariant m) : Invariant m where
  closed := U.closed
  rel := U.rel
  genus k := if U.rel i k then U.genus k + n else U.genus k
  genus_congr a b h := by
    have : U.rel i a ↔ U.rel i b :=
      ⟨fun h' => U.rel.trans h' h, fun h' => U.rel.trans h' (U.rel.symm h)⟩
    simp only [this, U.genus_congr h]

open Classical in
/-- The components of two outputs joined by a product. -/
noncomputable def merge (a b : Fin m) (U : Invariant m) : Invariant m where
  closed := U.closed
  rel :=
    { r := fun x y => U.rel x y ∨ (U.rel x a ∧ U.rel b y) ∨ (U.rel x b ∧ U.rel a y)
      iseqv := by
        refine ⟨fun x => Or.inl (U.rel.refl x), fun {x y} h => ?_, fun {x y z} h h' => ?_⟩
        · rcases h with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · exact Or.inl (U.rel.symm h)
          · exact Or.inr (Or.inr ⟨U.rel.symm h₂, U.rel.symm h₁⟩)
          · exact Or.inr (Or.inl ⟨U.rel.symm h₂, U.rel.symm h₁⟩)
        · rcases h with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases h' with h' | ⟨h₁', h₂'⟩ | ⟨h₁', h₂'⟩
          · exact Or.inl (U.rel.trans h h')
          · exact Or.inr (Or.inl ⟨U.rel.trans h h₁', h₂'⟩)
          · exact Or.inr (Or.inr ⟨U.rel.trans h h₁', h₂'⟩)
          · exact Or.inr (Or.inl ⟨h₁, U.rel.trans h₂ h'⟩)
          · exact Or.inr (Or.inl ⟨h₁, h₂'⟩)
          · exact Or.inl (U.rel.trans h₁ h₂')
          · exact Or.inr (Or.inr ⟨h₁, U.rel.trans h₂ h'⟩)
          · exact Or.inl (U.rel.trans h₁ h₂')
          · exact Or.inr (Or.inr ⟨h₁, h₂'⟩) }
  genus x :=
    if U.rel a x ∨ U.rel b x then
      if U.rel a b then U.genus a + 1 else U.genus a + U.genus b
    else U.genus x
  genus_congr x y h := by
    have hx (h : U.rel x y) (c : Fin m) : U.rel c x ↔ U.rel c y :=
      ⟨fun h' => U.rel.trans h' h, fun h' => U.rel.trans h' (U.rel.symm h)⟩
    rcases h with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simp only [hx h, U.genus_congr h]
    · rw [if_pos (Or.inl (U.rel.symm h₁)), if_pos (Or.inr h₂)]
    · rw [if_pos (Or.inr (U.rel.symm h₁)), if_pos (Or.inl h₂)]

open Classical in
/-- The first output capped off. -/
noncomputable def counit (U : Invariant (m + 1)) : Invariant m :=
  if ∃ i : Fin m, U.rel 0 i.succ then U.tail else U.tail.addClosed (U.genus 0)

/-- The first two outputs multiplied. -/
noncomputable def mul (U : Invariant (m + 1 + 1)) : Invariant (m + 1) :=
  (U.merge 0 1).tail

/-- Relabelling along two maps with related values gives one invariant. -/
theorem comap_congr {f f' : Fin k → Fin m} (U : Invariant m) (h : ∀ x, U.rel (f x) (f' x)) :
    U.comap f = U.comap f' := by
  ext1
  · rfl
  · ext x y
    exact ⟨fun e => U.rel.trans (U.rel.trans (U.rel.symm (h x)) e) (h y),
      fun e => U.rel.trans (U.rel.trans (h x) e) (U.rel.symm (h y))⟩
  · funext x
    exact U.genus_congr (h x)

/-- Forgetting a new output of any component gives back the invariant. -/
@[simp]
theorem tail_join (i : Fin m) (U : Invariant m) : (U.join i).tail = U :=
  rfl

/-- The new output of `join i` lies on the component of `i`. -/
theorem join_rel (i : Fin m) (U : Invariant m) : (U.join i).rel 0 i.succ :=
  U.rel.refl i

/-- Forgetting the output of a new component gives back the invariant. -/
@[simp]
theorem tail_cons (g : ℕ) (U : Invariant m) : (U.cons g).tail = U :=
  rfl

/-- The new output of `cons g` is alone. -/
theorem cons_not_rel (g : ℕ) (U : Invariant m) (i : Fin m) : ¬(U.cons g).rel 0 i.succ :=
  Fin.succ_ne_zero i

open Classical in
/-- Handles may be put at any output of a component. -/
theorem addGenus_congr {i j : Fin m} (n : ℕ) (U : Invariant m) (h : U.rel i j) :
    U.addGenus i n = U.addGenus j n := by
  ext1
  · rfl
  · rfl
  · funext x
    have : U.rel i x ↔ U.rel j x :=
      ⟨fun h' => U.rel.trans (U.rel.symm h) h', fun h' => U.rel.trans h h'⟩
    exact if_congr this rfl rfl

/-- Handles on the component of the first output leave the others when it is alone. -/
theorem tail_addGenus_zero (n : ℕ) (U : Invariant (m + 1))
    (h : ∀ i : Fin m, ¬U.rel 0 i.succ) : (U.addGenus 0 n).tail = U.tail := by
  ext1
  · rfl
  · rfl
  · funext x
    exact if_neg (h x)

open Classical in
/-- Outputs may be chosen within the components that are joined. -/
theorem merge_congr {a a' b b' : Fin m} (U : Invariant m) (ha : U.rel a a') (hb : U.rel b b') :
    U.merge a b = U.merge a' b' := by
  have hl (x : Fin m) : (U.rel x a ↔ U.rel x a') ∧ (U.rel x b ↔ U.rel x b') :=
    ⟨⟨fun h => U.rel.trans h ha, fun h => U.rel.trans h (U.rel.symm ha)⟩,
      ⟨fun h => U.rel.trans h hb, fun h => U.rel.trans h (U.rel.symm hb)⟩⟩
  have hr (x : Fin m) : (U.rel a x ↔ U.rel a' x) ∧ (U.rel b x ↔ U.rel b' x) :=
    ⟨⟨fun h => U.rel.trans (U.rel.symm ha) h, fun h => U.rel.trans ha h⟩,
      ⟨fun h => U.rel.trans (U.rel.symm hb) h, fun h => U.rel.trans hb h⟩⟩
  ext1
  · rfl
  · ext x y
    exact or_congr Iff.rfl
      (or_congr (and_congr (hl x).1 (hr y).2) (and_congr (hl x).2 (hr y).1))
  · funext x
    exact if_congr (or_congr (hr x).1 (hr x).2) (if_congr ((hr b).1.trans (hl a').2)
      (by rw [U.genus_congr ha]) (by rw [U.genus_congr ha, U.genus_congr hb])) rfl

open Classical in
/-- Joining is symmetric. -/
theorem merge_comm (a b : Fin m) (U : Invariant m) : U.merge a b = U.merge b a := by
  ext1
  · rfl
  · ext x y
    exact or_congr Iff.rfl or_comm
  · funext x
    have : U.rel a b ↔ U.rel b a := ⟨fun h => U.rel.symm h, fun h => U.rel.symm h⟩
    refine if_congr or_comm ?_ rfl
    by_cases hab : U.rel b a
    · rw [if_pos hab, if_pos (this.2 hab), U.genus_congr hab]
    · rw [if_neg hab, if_neg (mt this.1 hab), Nat.add_comm]

open Classical in
/-- Joining a component that meets the first output alone is adding its genus to the other. -/
theorem tail_merge_zero (q : Fin m) (U : Invariant (m + 1))
    (h : ∀ i : Fin m, ¬U.rel 0 i.succ) :
    (U.merge 0 q.succ).tail = U.tail.addGenus q (U.genus 0) := by
  have h' (i : Fin m) : ¬U.rel i.succ 0 := fun e => h i (U.rel.symm e)
  ext1
  · rfl
  · ext x y
    exact ⟨fun e => e.resolve_right fun e => e.elim (fun e => h' x e.1) (fun e => h y e.2),
      Or.inl⟩
  · funext x
    by_cases hx : U.rel q.succ x.succ
    · exact (if_pos (Or.inr hx)).trans ((if_neg (h q)).trans
        (((congrArg _ (U.genus_congr hx)).trans (Nat.add_comm _ _)).trans (if_pos hx).symm))
    · exact (if_neg fun e => e.elim (h x) hx).trans (if_neg hx).symm

open Classical in
/-- Multiplying two outputs of one component adds a handle. -/
theorem mul_of_rel (U : Invariant (m + 1 + 1)) (h : U.rel 0 1) :
    U.mul = U.tail.addGenus 0 1 := by
  ext1
  · rfl
  · ext x y
    exact ⟨fun e => e.elim (fun e => e) fun e => e.elim
      (fun e => U.rel.trans (U.rel.trans e.1 h) e.2)
      (fun e => U.rel.trans (U.rel.trans e.1 (U.rel.symm h)) e.2), Or.inl⟩
  · funext x
    have hx : U.rel 0 x.succ ↔ U.rel 1 x.succ :=
      ⟨fun e => U.rel.trans (U.rel.symm h) e, fun e => U.rel.trans h e⟩
    by_cases hx' : U.rel 1 x.succ
    · exact (if_pos (Or.inr hx')).trans ((if_pos h).trans
        ((congrArg (· + 1) ((U.genus_congr h).trans (U.genus_congr hx'))).trans
          (if_pos hx').symm))
    · exact (if_neg fun e => e.elim (mt hx.1 hx') hx').trans (if_neg hx').symm

/-- The product does not depend on the order of its two outputs. -/
theorem mul_comap_swap (U : Invariant (m + 1 + 1)) :
    (U.comap (Equiv.swap 0 1)).mul = U.mul := by
  have hm : ((U.comap (Equiv.swap 0 1)).merge 0 1) =
      (U.merge (Equiv.swap 0 1 0) (Equiv.swap 0 1 1)).comap (Equiv.swap 0 1) :=
    rfl
  rw [mul, mul, hm, Equiv.swap_apply_left, Equiv.swap_apply_right, merge_comm 1 0]
  show (U.merge 0 1).comap (Equiv.swap 0 1 ∘ Fin.succ) = (U.merge 0 1).comap Fin.succ
  refine comap_congr _ fun x => ?_
  induction x using Fin.cases with
  | zero =>
    simp only [Function.comp_apply, Fin.succ_zero_eq_one, Equiv.swap_apply_right]
    exact Or.inr (Or.inl ⟨U.rel.refl _, U.rel.refl _⟩)
  | succ x =>
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
      (by simp [Fin.ext_iff])]

end Invariant

open Invariant in
/-- The effect of a word on invariants. -/
noncomputable def act : ∀ {a b : ℕ}, FrobeniusWord a b → Invariant a → Invariant b
  | _, _, .id _, U => U
  | _, _, .unit _, U => U.cons 0
  | _, _, .counit _, U => U.counit
  | _, _, .mul _, U => U.mul
  | _, _, .comul _, U => U.join 0
  | _, _, .swap k, U => U.comap (Equiv.swap k.castSucc k.succ)
  | _, _, .comp f g, U => g.act (f.act U)

/-- The invariant of a word from `0`. -/
noncomputable def invariant {m : ℕ} (w : FrobeniusWord 0 m) : Invariant m :=
  w.act .empty

end Canon.FrobeniusWord

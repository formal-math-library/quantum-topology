import Canon.Lemmas.SatakeTheory.Existence.Exchange.Operations

/-!
# Joins of two and three colours with given labels

Colours of Hecke kind with one cluster each are joined to one such colour by an order and by maps of
their labels that reach all labels.  Three colours may be joined at once or two of them first.  This
file has the operations of the factorisation operad for this, with their parts and composites.

## Main definitions and results

* `SatakeTheory.MainEquivalence.joinPair`: two colours joined.
* `SatakeTheory.MainEquivalence.joinFirst`, `SatakeTheory.MainEquivalence.joinOuter`,
  `SatakeTheory.MainEquivalence.joinLast`: two of three colours joined.
* `SatakeTheory.MainEquivalence.joinFirst_joinPair`,
  `SatakeTheory.MainEquivalence.joinFirst_swap_joinPair`,
  `SatakeTheory.MainEquivalence.joinOuter_swap_joinPair`: the ways to join three colours.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad
open FactorisationColour (whole)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {X Y Y' Z : FactorisationOperad.{w}}

/-- Two colours with one cluster each. -/
abbrev pairColours (r s : ℕ) : FactorisationOperad.{w} := couple (whole r true) (whole s true)

/-- Three colours with one cluster each. -/
abbrev tripleColours (r s t : ℕ) : FactorisationOperad.{w} where
  index := FinPtd.of 3
  colour := (fun a => match a with
    | 0 => whole r true
    | 1 => whole s true
    | 2 => whole t true : Fin 3 → FactorisationColour.{w})

variable {r s t m n n₁ n₂ : ℕ}

/-- The maps of labels reach all labels. -/
def AreJointlySurjective (φ : Fin (r + 1) → Fin (n + 1)) (ψ : Fin (s + 1) → Fin (n + 1)) : Prop :=
  ∀ j, (∃ i, φ i = j) ∨ ∃ i, ψ i = j

/-- Two colours joined in a given order, with given labels. -/
def joinPair {φ : Fin (r + 1) → Fin (n + 1)} {ψ : Fin (s + 1) → Fin (n + 1)}
    (h : AreJointlySurjective φ ψ) (o : Equiv.Perm (Fin 2)) :
    pairColours.{w} r s ⟶ single (whole n true) :=
  ofOrder (fun _ : Fin 2 => some (0 : Fin 1))
    (fun (a : Fin 2) _ _ => match a with | 0 => φ | 1 => ψ)
    (fun a : Fin 2 => (o a).val) (Fin.val_injective.comp o.injective)
    (fun a : Fin 2 => match a with | 0 => rfl | 1 => rfl) (fun _ => rfl)
    (fun (a : Fin 2) _ _ => match a with
      | 0 => fun _ _ _ => trivial
      | 1 => fun _ _ _ => trivial)
    (fun _ j => (h j).elim
      (fun ⟨i, hi⟩ => ⟨(0 : Fin 2), congrArg some (Subsingleton.elim (α := Fin 1) _ _), i, hi⟩)
      fun ⟨i, hi⟩ => ⟨(1 : Fin 2), congrArg some (Subsingleton.elim (α := Fin 1) _ _), i, hi⟩)


/-- The first two of three colours. -/
def selectFirst : tripleColours.{w} r s t ⟶ pairColours r s :=
  ofOrder (fun a : Fin 3 => (![some 0, some 1, none] a : Option (Fin 2)))
    (fun (a : Fin 3) (b : Fin 2) _ => match a, b with
      | 0, 0 => id
      | 1, 1 => id
      | _, _ => fun _ => 0)
    (fun a : Fin 3 => a.val) Fin.val_injective
    (fun a : Fin 3 => match a with | 0 => rfl | 1 => rfl | 2 => rfl)
    (fun a : Fin 2 => match a with | 0 => rfl | 1 => rfl)
    (fun (a : Fin 3) _ _ _ _ _ => match a with | 0 => trivial | 1 => trivial | 2 => trivial)
    (fun b : Fin 2 => match b with
      | 0 => fun j => ⟨(0 : Fin 3), rfl, j, rfl⟩
      | 1 => fun j => ⟨(1 : Fin 3), rfl, j, rfl⟩)

/-- The outer two of three colours. -/
def selectOuter : tripleColours.{w} r s t ⟶ pairColours r t :=
  ofOrder (fun a : Fin 3 => (![some 0, none, some 1] a : Option (Fin 2)))
    (fun (a : Fin 3) (b : Fin 2) _ => match a, b with
      | 0, 0 => id
      | 2, 1 => id
      | _, _ => fun _ => 0)
    (fun a : Fin 3 => a.val) Fin.val_injective
    (fun a : Fin 3 => match a with | 0 => rfl | 1 => rfl | 2 => rfl)
    (fun a : Fin 2 => match a with | 0 => rfl | 1 => rfl)
    (fun (a : Fin 3) _ _ _ _ _ => match a with | 0 => trivial | 1 => trivial | 2 => trivial)
    (fun b : Fin 2 => match b with
      | 0 => fun j => ⟨(0 : Fin 3), rfl, j, rfl⟩
      | 1 => fun j => ⟨(2 : Fin 3), rfl, j, rfl⟩)

/-- The last two of three colours. -/
def selectLast : tripleColours.{w} r s t ⟶ pairColours s t :=
  ofOrder (fun a : Fin 3 => (![none, some 0, some 1] a : Option (Fin 2)))
    (fun (a : Fin 3) (b : Fin 2) _ => match a, b with
      | 1, 0 => id
      | 2, 1 => id
      | _, _ => fun _ => 0)
    (fun a : Fin 3 => a.val) Fin.val_injective
    (fun a : Fin 3 => match a with | 0 => rfl | 1 => rfl | 2 => rfl)
    (fun a : Fin 2 => match a with | 0 => rfl | 1 => rfl)
    (fun (a : Fin 3) _ _ _ _ _ => match a with | 0 => trivial | 1 => trivial | 2 => trivial)
    (fun b : Fin 2 => match b with
      | 0 => fun j => ⟨(1 : Fin 3), rfl, j, rfl⟩
      | 1 => fun j => ⟨(2 : Fin 3), rfl, j, rfl⟩)

section

variable {φ : Fin (r + 1) → Fin (n + 1)} {ψ : Fin (s + 1) → Fin (n + 1)}
  (h : AreJointlySurjective φ ψ) (o : Equiv.Perm (Fin 2))

/-- The first two of three colours joined, and the third. -/
def joinFirst : tripleColours.{w} r s t ⟶ pairColours n t :=
  ofOrder (fun a : Fin 3 => some (![0, 0, 1] a : Fin 2))
    (fun (a : Fin 3) (b : Fin 2) _ => match a, b with
      | 0, 0 => φ
      | 1, 0 => ψ
      | 2, 1 => id
      | _, _ => fun _ => 0)
    (fun a : Fin 3 => ![(o 0).val, (o 1).val, 2] a) (by
      revert o
      exact of_decide_eq_true rfl)
    (fun a : Fin 3 => match a with | 0 => rfl | 1 => rfl | 2 => rfl)
    (fun a : Fin 2 => match a with | 0 => rfl | 1 => rfl)
    (fun (a : Fin 3) _ _ _ _ _ => match a with | 0 => trivial | 1 => trivial | 2 => trivial)
    (fun b : Fin 2 => match b with
      | 0 => fun j => (h j).elim (fun ⟨i, hi⟩ => ⟨(0 : Fin 3), rfl, i, hi⟩)
          fun ⟨i, hi⟩ => ⟨(1 : Fin 3), rfl, i, hi⟩
      | 1 => fun j => ⟨(2 : Fin 3), rfl, j, rfl⟩)

/-- The second of three colours, and the outer two joined. -/
def joinOuter : tripleColours.{w} r t s ⟶ pairColours t n :=
  ofOrder (fun a : Fin 3 => some (![1, 0, 1] a : Fin 2))
    (fun (a : Fin 3) (b : Fin 2) _ => match a, b with
      | 0, 1 => φ
      | 1, 0 => id
      | 2, 1 => ψ
      | _, _ => fun _ => 0)
    (fun a : Fin 3 => ![(o 0).val + 1, 0, (o 1).val + 1] a) (by
      revert o
      exact of_decide_eq_true rfl)
    (fun a : Fin 3 => match a with | 0 => rfl | 1 => rfl | 2 => rfl)
    (fun a : Fin 2 => match a with | 0 => rfl | 1 => rfl)
    (fun (a : Fin 3) _ _ _ _ _ => match a with | 0 => trivial | 1 => trivial | 2 => trivial)
    (fun b : Fin 2 => match b with
      | 0 => fun j => ⟨(1 : Fin 3), rfl, j, rfl⟩
      | 1 => fun j => (h j).elim (fun ⟨i, hi⟩ => ⟨(0 : Fin 3), rfl, i, hi⟩)
          fun ⟨i, hi⟩ => ⟨(2 : Fin 3), rfl, i, hi⟩)

/-- The first of three colours, and the last two joined. -/
def joinLast : tripleColours.{w} t r s ⟶ pairColours t n :=
  ofOrder (fun a : Fin 3 => some (![0, 1, 1] a : Fin 2))
    (fun (a : Fin 3) (b : Fin 2) _ => match a, b with
      | 0, 0 => id
      | 1, 1 => φ
      | 2, 1 => ψ
      | _, _ => fun _ => 0)
    (fun a : Fin 3 => ![0, (o 0).val + 1, (o 1).val + 1] a) (by
      revert o
      exact of_decide_eq_true rfl)
    (fun a : Fin 3 => match a with | 0 => rfl | 1 => rfl | 2 => rfl)
    (fun a : Fin 2 => match a with | 0 => rfl | 1 => rfl)
    (fun (a : Fin 3) _ _ _ _ _ => match a with | 0 => trivial | 1 => trivial | 2 => trivial)
    (fun b : Fin 2 => match b with
      | 0 => fun j => ⟨(0 : Fin 3), rfl, j, rfl⟩
      | 1 => fun j => (h j).elim (fun ⟨i, hi⟩ => ⟨(1 : Fin 3), rfl, i, hi⟩)
          fun ⟨i, hi⟩ => ⟨(2 : Fin 3), rfl, i, hi⟩)

end

/-- One position has any order. -/
theorem isOrderedBy_positionMap (b : Fin X.index.card) (o : Fin X.index.card → ℕ) :
    IsOrderedBy (positionMap X b) o :=
  isOrderedBy_of_injective (fun _ _ _ h h' =>
    (index_positionMap.1 h).trans (index_positionMap.1 h').symm) o

instance (f : X ⟶ Y) (o : Fin X.index.card → ℕ) (p : Fin Y.index.card → ℕ)
    (q : Fin X.index.card → ℕ) : Decidable (IsLexOrder f o p q) :=
  inferInstanceAs (Decidable (∀ a a' b b', f.index a = some b → f.index a' = some b' →
    (q a < q a' ↔ p b < p b' ∨ b.val = b'.val ∧ o a < o a')))

section

variable {φ : Fin (r + 1) → Fin (n + 1)} {ψ : Fin (s + 1) → Fin (n + 1)}
  (h : AreJointlySurjective φ ψ) (o : Equiv.Perm (Fin 2))

/-- The first part of `joinFirst`. -/
theorem joinFirst_positionMap_zero : joinFirst.{w} (t := t) h o ≫
    positionMap (pairColours n t) (0 : Fin 2) = selectFirst ≫ joinPair h o := by
  refine (isOrderedBy_ofOrder _ _ _ _ _ _ _ _).comp_eq_comp
    (isOrderedBy_positionMap _ fun a => a.val) (isOrderedBy_ofOrder _ _ _ _ _ _ _ _)
    (isOrderedBy_ofOrder _ _ _ _ _ _ _ _)
    (q := fun a : Fin 3 => ![(o 0).val, (o 1).val, 2] a) ?_ ?_ ?_
    fun (a : Fin 3) (b : Fin 2) (b' : Fin 2) _ hb hb' _ _ _ => match a, b, b', hb, hb' with
      | 0, 0, 0, _, _ => rfl
      | 1, 0, 1, _, _ => rfl
      | 2, _, _, _, h => nomatch h
  all_goals revert o; exact of_decide_eq_true rfl

/-- The second part of `joinFirst`. -/
theorem joinFirst_positionMap_one : joinFirst.{w} (t := t) h o ≫
    positionMap (pairColours n t) (1 : Fin 2) = positionMap (tripleColours r s t) (2 : Fin 3) := by
  refine comp_positionMap_eq_of_injective ?_ ?_ fun (a : Fin 3) e _ _ => match a, e with
    | 2, _ => rfl
  · revert o
    exact of_decide_eq_true rfl
  · exact (by decide : ∀ a : Fin 3, some (![0, 0, 1] a : Fin 2) = some 1 ↔
      positionIndex 2 a = some (0 : Fin 1))

/-- The first part of `joinOuter`. -/
theorem joinOuter_positionMap_zero : joinOuter.{w} (t := t) h o ≫
    positionMap (pairColours t n) (0 : Fin 2) = positionMap (tripleColours r t s) (1 : Fin 3) := by
  refine comp_positionMap_eq_of_injective ?_ ?_ fun (a : Fin 3) e _ _ => match a, e with
    | 1, _ => rfl
  · revert o
    exact of_decide_eq_true rfl
  · exact (by decide : ∀ a : Fin 3, some (![1, 0, 1] a : Fin 2) = some 0 ↔
      positionIndex 1 a = some (0 : Fin 1))

/-- The second part of `joinOuter`. -/
theorem joinOuter_positionMap_one : joinOuter.{w} (t := t) h o ≫
    positionMap (pairColours t n) (1 : Fin 2) = selectOuter ≫ joinPair h o := by
  refine (isOrderedBy_ofOrder _ _ _ _ _ _ _ _).comp_eq_comp
    (isOrderedBy_positionMap _ fun a => a.val) (isOrderedBy_ofOrder _ _ _ _ _ _ _ _)
    (isOrderedBy_ofOrder _ _ _ _ _ _ _ _)
    (q := fun a : Fin 3 => ![(o 0).val + 1, 0, (o 1).val + 1] a) ?_ ?_ ?_
    fun (a : Fin 3) (b : Fin 2) (b' : Fin 2) _ hb hb' _ _ _ => match a, b, b', hb, hb' with
      | 0, 1, 0, _, _ => rfl
      | 1, _, _, _, h => nomatch h
      | 2, 1, 1, _, _ => rfl
  all_goals revert o; exact of_decide_eq_true rfl

/-- The first part of `joinLast`. -/
theorem joinLast_positionMap_zero : joinLast.{w} (t := t) h o ≫
    positionMap (pairColours t n) (0 : Fin 2) = positionMap (tripleColours t r s) (0 : Fin 3) := by
  refine comp_positionMap_eq_of_injective ?_ ?_ fun (a : Fin 3) e _ _ => match a, e with
    | 0, _ => rfl
  · revert o
    exact of_decide_eq_true rfl
  · exact (by decide : ∀ a : Fin 3, some (![0, 1, 1] a : Fin 2) = some 0 ↔
      positionIndex 0 a = some (0 : Fin 1))

/-- The second part of `joinLast`. -/
theorem joinLast_positionMap_one : joinLast.{w} (t := t) h o ≫
    positionMap (pairColours t n) (1 : Fin 2) = selectLast ≫ joinPair h o := by
  refine (isOrderedBy_ofOrder _ _ _ _ _ _ _ _).comp_eq_comp
    (isOrderedBy_positionMap _ fun a => a.val) (isOrderedBy_ofOrder _ _ _ _ _ _ _ _)
    (isOrderedBy_ofOrder _ _ _ _ _ _ _ _)
    (q := fun a : Fin 3 => ![0, (o 0).val + 1, (o 1).val + 1] a) ?_ ?_ ?_
    fun (a : Fin 3) (b : Fin 2) (b' : Fin 2) _ hb hb' _ _ _ => match a, b, b', hb, hb' with
      | 0, _, _, _, h => nomatch h
      | 1, 1, 0, _, _ => rfl
      | 2, 1, 1, _, _ => rfl
  all_goals revert o; exact of_decide_eq_true rfl

end

theorem selectFirst_positionMap_zero : selectFirst.{w} ≫ positionMap (pairColours r s) (0 : Fin 2) =
    positionMap (tripleColours r s t) (0 : Fin 3) := by
  refine comp_positionMap_eq_of_injective (of_decide_eq_true rfl) ?_
    fun (a : Fin 3) e _ _ => match a, e with
      | 0, _ => rfl
  exact (by decide : ∀ a : Fin 3, (![some 0, some 1, none] a : Option (Fin 2)) = some 0 ↔
    positionIndex 0 a = some (0 : Fin 1))

theorem selectFirst_positionMap_one : selectFirst.{w} ≫ positionMap (pairColours r s) (1 : Fin 2) =
    positionMap (tripleColours r s t) (1 : Fin 3) := by
  refine comp_positionMap_eq_of_injective (of_decide_eq_true rfl) ?_
    fun (a : Fin 3) e _ _ => match a, e with
      | 1, _ => rfl
  exact (by decide : ∀ a : Fin 3, (![some 0, some 1, none] a : Option (Fin 2)) = some 1 ↔
    positionIndex 1 a = some (0 : Fin 1))

theorem selectOuter_positionMap_zero : selectOuter.{w} ≫ positionMap (pairColours r t) (0 : Fin 2) =
    positionMap (tripleColours r s t) (0 : Fin 3) := by
  refine comp_positionMap_eq_of_injective (of_decide_eq_true rfl) ?_
    fun (a : Fin 3) e _ _ => match a, e with
      | 0, _ => rfl
  exact (by decide : ∀ a : Fin 3, (![some 0, none, some 1] a : Option (Fin 2)) = some 0 ↔
    positionIndex 0 a = some (0 : Fin 1))

theorem selectOuter_positionMap_one : selectOuter.{w} ≫ positionMap (pairColours r t) (1 : Fin 2) =
    positionMap (tripleColours r s t) (2 : Fin 3) := by
  refine comp_positionMap_eq_of_injective (of_decide_eq_true rfl) ?_
    fun (a : Fin 3) e _ _ => match a, e with
      | 2, _ => rfl
  exact (by decide : ∀ a : Fin 3, (![some 0, none, some 1] a : Option (Fin 2)) = some 1 ↔
    positionIndex 2 a = some (0 : Fin 1))

theorem selectLast_positionMap_zero : selectLast.{w} ≫ positionMap (pairColours s t) (0 : Fin 2) =
    positionMap (tripleColours r s t) (1 : Fin 3) := by
  refine comp_positionMap_eq_of_injective (of_decide_eq_true rfl) ?_
    fun (a : Fin 3) e _ _ => match a, e with
      | 1, _ => rfl
  exact (by decide : ∀ a : Fin 3, (![none, some 0, some 1] a : Option (Fin 2)) = some 0 ↔
    positionIndex 1 a = some (0 : Fin 1))

theorem selectLast_positionMap_one : selectLast.{w} ≫ positionMap (pairColours s t) (1 : Fin 2) =
    positionMap (tripleColours r s t) (2 : Fin 3) := by
  refine comp_positionMap_eq_of_injective (of_decide_eq_true rfl) ?_
    fun (a : Fin 3) e _ _ => match a, e with
      | 2, _ => rfl
  exact (by decide : ∀ a : Fin 3, (![none, some 0, some 1] a : Option (Fin 2)) = some 1 ↔
    positionIndex 2 a = some (0 : Fin 1))

section

variable {l₁ l₂ l₃ : ℕ} {φ₁ : Fin (r + 1) → Fin (l₁ + 1)} {ψ₁ : Fin (s + 1) → Fin (l₁ + 1)}
  (h₁ : AreJointlySurjective φ₁ ψ₁) {φ₂ : Fin (r + 1) → Fin (l₂ + 1)}
  {ψ₂ : Fin (t + 1) → Fin (l₂ + 1)} (h₂ : AreJointlySurjective φ₂ ψ₂)
  {φ₃ : Fin (s + 1) → Fin (l₃ + 1)} {ψ₃ : Fin (t + 1) → Fin (l₃ + 1)}
  (h₃ : AreJointlySurjective φ₃ ψ₃) {χ₁ : Fin (l₁ + 1) → Fin (n + 1)}
  {χ₂ : Fin (l₂ + 1) → Fin (n + 1)} {χ₃ : Fin (l₃ + 1) → Fin (n + 1)}
  {ω₁ : Fin (r + 1) → Fin (n + 1)} {ω₂ : Fin (s + 1) → Fin (n + 1)}
  {ω₃ : Fin (t + 1) → Fin (n + 1)} (k₁ : AreJointlySurjective χ₁ ω₃)
  (k₂ : AreJointlySurjective ω₂ χ₂) (k₃ : AreJointlySurjective ω₁ χ₃)

/-- **Three colours in their order**: the first two, or the last two, may be joined first. -/
theorem joinFirst_joinPair (e₁ : ∀ i, χ₁ (φ₁ i) = ω₁ i) (e₂ : ∀ i, χ₁ (ψ₁ i) = χ₃ (φ₃ i))
    (e₃ : ∀ i, ω₃ i = χ₃ (ψ₃ i)) : joinFirst.{w} h₁ (Equiv.refl _) ≫ joinPair k₁ (Equiv.refl _) =
      joinLast h₃ (Equiv.refl _) ≫ joinPair k₃ (Equiv.refl _) :=
  (isOrderedBy_ofOrder _ _ _ _ _ _ _ _).comp_eq_comp (isOrderedBy_ofOrder _ _ _ _ _ _ _ _)
    (isOrderedBy_ofOrder _ _ _ _ _ _ _ _) (isOrderedBy_ofOrder _ _ _ _ _ _ _ _)
    (q := fun a : Fin 3 => a.val) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)
    fun (a : Fin 3) (b : Fin 2) (b' : Fin 2) _ hb hb' _ _ i => match a, b, b', hb, hb' with
      | 0, 0, 0, _, _ => e₁ i
      | 1, 0, 1, _, _ => e₂ i
      | 2, 1, 1, _, _ => e₃ i

/-- **The second of three colours first**, then the first and the third. -/
theorem joinFirst_swap_joinPair (e₁ : ∀ i, χ₁ (φ₁ i) = χ₂ (φ₂ i)) (e₂ : ∀ i, χ₁ (ψ₁ i) = ω₂ i)
    (e₃ : ∀ i, ω₃ i = χ₂ (ψ₂ i)) :
    joinFirst.{w} h₁ (Equiv.swap 0 1) ≫ joinPair k₁ (Equiv.refl _) =
      joinOuter h₂ (Equiv.refl _) ≫ joinPair k₂ (Equiv.refl _) :=
  (isOrderedBy_ofOrder _ _ _ _ _ _ _ _).comp_eq_comp (isOrderedBy_ofOrder _ _ _ _ _ _ _ _)
    (isOrderedBy_ofOrder _ _ _ _ _ _ _ _) (isOrderedBy_ofOrder _ _ _ _ _ _ _ _)
    (q := fun a : Fin 3 => ![1, 0, 2] a) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)
    fun (a : Fin 3) (b : Fin 2) (b' : Fin 2) _ hb hb' _ _ i => match a, b, b', hb, hb' with
      | 0, 0, 1, _, _ => e₁ i
      | 1, 0, 0, _, _ => e₂ i
      | 2, 1, 1, _, _ => e₃ i

/-- **The first of three colours last**, after the second and the third. -/
theorem joinOuter_swap_joinPair (e₁ : ∀ i, χ₂ (φ₂ i) = ω₁ i) (e₂ : ∀ i, ω₂ i = χ₃ (φ₃ i))
    (e₃ : ∀ i, χ₂ (ψ₂ i) = χ₃ (ψ₃ i)) :
    joinOuter.{w} h₂ (Equiv.swap 0 1) ≫ joinPair k₂ (Equiv.refl _) =
      joinLast h₃ (Equiv.refl _) ≫ joinPair k₃ (Equiv.swap 0 1) :=
  (isOrderedBy_ofOrder _ _ _ _ _ _ _ _).comp_eq_comp (isOrderedBy_ofOrder _ _ _ _ _ _ _ _)
    (isOrderedBy_ofOrder _ _ _ _ _ _ _ _) (isOrderedBy_ofOrder _ _ _ _ _ _ _ _)
    (q := fun a : Fin 3 => ![2, 0, 1] a) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)
    fun (a : Fin 3) (b : Fin 2) (b' : Fin 2) _ hb hb' _ _ i => match a, b, b', hb, hb' with
      | 0, 1, 0, _, _ => e₁ i
      | 1, 0, 1, _, _ => e₂ i
      | 2, 1, 1, _, _ => e₃ i

end

end SatakeTheory.MainEquivalence

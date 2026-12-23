import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Set.Card

/-!
# Classes in a disjoint union that is glued along a common part

## Main definitions

* `Quot.pushoutClass`: the class of an element of a disjoint union of two families, when classes of
  the second family are identified with classes of the first.

## Main results

* `Quot.mk_eq_of_mk_inl_eq`, `Quot.mk_eq_of_mk_inr_eq`, `Quot.exists_of_mk_inl_eq_mk_inr`: what is
  identified in the union.
-/

open Function

/-- A set in a disjoint union of two families has the elements of both parts. -/
theorem Set.ncard_sigma_sum {P Q : Type} {f : P → Type} {g : Q → Type}
    [Finite (Σ p, f p)] [Finite (Σ q, g q)] (Z : Set (Σ p, Sum.elim f g p)) :
    Z.ncard = {x : Σ p, f p | (⟨.inl x.1, x.2⟩ : Σ p, Sum.elim f g p) ∈ Z}.ncard +
      {y : Σ q, g q | (⟨.inr y.1, y.2⟩ : Σ p, Sum.elim f g p) ∈ Z}.ncard := by
  have : Finite (Σ p : P, Sum.elim f g (.inl p)) := ‹Finite (Σ p, f p)›
  have : Finite (Σ q : Q, Sum.elim f g (.inr q)) := ‹Finite (Σ q, g q)›
  have h := (Equiv.subtypeEquivOfSubtype (Equiv.sumSigmaDistrib (Sum.elim f g)).symm
    (p := (· ∈ Z))).symm.trans Equiv.subtypeSum
  exact (Nat.card_congr h).trans Nat.card_sum

namespace Quot

variable {P Q T : Type} {f : P → Type} {g : Q → Type} {r : (Σ p, f p) → (Σ p, f p) → Prop}
  {s : (Σ q, g q) → (Σ q, g q) → Prop}
  {t : (Σ p, Sum.elim f g p) → (Σ p, Sum.elim f g p) → Prop} (α : T → Quot r) (β : T → Quot s)

open Classical in
/-- The class of an element of a disjoint union, where the class `β τ` of the second part is
identified with the class `α τ` of the first. -/
noncomputable def pushoutClass : (Σ p, Sum.elim f g p) → Quot r ⊕ Quot s
  | ⟨.inl p, x⟩ => .inl (Quot.mk r ⟨p, x⟩)
  | ⟨.inr q, y⟩ => if h : ∃ τ, β τ = Quot.mk s ⟨q, y⟩ then .inl (α h.choose)
    else .inr (Quot.mk s ⟨q, y⟩)

theorem pushoutClass_inr_of_eq (hβ : Injective β) {y : Σ q, g q} {τ : T} (h : β τ = Quot.mk s y) :
    pushoutClass α β ⟨.inr y.1, y.2⟩ = .inl (α τ) := by
  have h' : ∃ τ, β τ = Quot.mk s y := ⟨τ, h⟩
  exact (dif_pos h').trans (congrArg (fun τ => Sum.inl (α τ)) (hβ (h'.choose_spec.trans h.symm)))

theorem pushoutClass_inr_of_notMem {y : Σ q, g q} (h : ¬ ∃ τ, β τ = Quot.mk s y) :
    pushoutClass α β ⟨.inr y.1, y.2⟩ = .inr (Quot.mk s y) :=
  dif_neg h

theorem pushoutClass_inr_congr {y y' : Σ q, g q} (h : Quot.mk s y = Quot.mk s y') :
    pushoutClass α β ⟨.inr y.1, y.2⟩ = pushoutClass α β ⟨.inr y'.1, y'.2⟩ := by
  classical
  exact congrArg (fun c => if h : ∃ τ, β τ = c then (.inl (α h.choose) : Quot r ⊕ Quot s)
    else .inr c) h

variable {α β} (ht : ∀ z z', t z z' → pushoutClass α β z = pushoutClass α β z')
include ht

/-- Elements of the first part that are identified in the union have the same class. -/
theorem mk_eq_of_mk_inl_eq {x x' : Σ p, f p}
    (h : Quot.mk t ⟨.inl x.1, x.2⟩ = Quot.mk t ⟨.inl x'.1, x'.2⟩) : Quot.mk r x = Quot.mk r x' :=
  Sum.inl.inj (congrArg (Quot.lift (pushoutClass α β) ht) h)

/-- Elements of the two parts are identified in the union only along the common part. -/
theorem exists_of_mk_inl_eq_mk_inr (hβ : Injective β) {x : Σ p, f p} {y : Σ q, g q}
    (h : Quot.mk t ⟨.inl x.1, x.2⟩ = Quot.mk t ⟨.inr y.1, y.2⟩) :
    ∃ τ, α τ = Quot.mk r x ∧ β τ = Quot.mk s y := by
  have h' : pushoutClass α β ⟨.inl x.1, x.2⟩ = pushoutClass α β ⟨.inr y.1, y.2⟩ :=
    congrArg (Quot.lift (pushoutClass α β) ht) h
  by_cases hy : ∃ τ, β τ = Quot.mk s y
  · obtain ⟨τ, hτ⟩ := hy
    rw [pushoutClass_inr_of_eq α β hβ hτ] at h'
    exact ⟨τ, (Sum.inl.inj h').symm, hτ⟩
  · rw [pushoutClass_inr_of_notMem α β hy] at h'
    exact absurd h' Sum.inl_ne_inr

/-- Elements of the second part that are identified in the union have the same class. -/
theorem mk_eq_of_mk_inr_eq (hα : Injective α) (hβ : Injective β) {y y' : Σ q, g q}
    (h : Quot.mk t ⟨.inr y.1, y.2⟩ = Quot.mk t ⟨.inr y'.1, y'.2⟩) :
    Quot.mk s y = Quot.mk s y' := by
  have h' : pushoutClass α β ⟨.inr y.1, y.2⟩ = pushoutClass α β ⟨.inr y'.1, y'.2⟩ :=
    congrArg (Quot.lift (pushoutClass α β) ht) h
  by_cases hy : ∃ τ, β τ = Quot.mk s y <;> by_cases hy' : ∃ τ, β τ = Quot.mk s y'
  · obtain ⟨τ, hτ⟩ := hy
    obtain ⟨τ', hτ'⟩ := hy'
    rw [pushoutClass_inr_of_eq α β hβ hτ, pushoutClass_inr_of_eq α β hβ hτ'] at h'
    rw [← hτ, ← hτ', hα (Sum.inl.inj h')]
  · obtain ⟨τ, hτ⟩ := hy
    rw [pushoutClass_inr_of_eq α β hβ hτ, pushoutClass_inr_of_notMem α β hy'] at h'
    exact absurd h' Sum.inl_ne_inr
  · obtain ⟨τ, hτ⟩ := hy'
    rw [pushoutClass_inr_of_eq α β hβ hτ, pushoutClass_inr_of_notMem α β hy] at h'
    exact absurd h' Sum.inr_ne_inl
  · rw [pushoutClass_inr_of_notMem α β hy, pushoutClass_inr_of_notMem α β hy'] at h'
    exact Sum.inr.inj h'

end Quot

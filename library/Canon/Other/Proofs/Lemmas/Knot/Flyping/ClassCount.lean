import Canon.Other.Proofs.Lemmas.Knot.Flyping.Frame
import Mathlib.Data.Fintype.EquivFin

/-!
# Numbers of classes

Monotonicity of the number of classes, isolated points and classes set aside.
-/

namespace Canon.Flyping

open Relation

variable {α β : Type*}

/-- A finer relation has at least as many classes. -/
theorem classCount_le_of_forall [Finite α] {r r' : α → α → Prop}
    (h : ∀ x y, r x y → EqvGen r' x y) : classCount r' ≤ classCount r :=
  Nat.card_le_card_of_surjective
    (Quotient.map' id fun _ _ hxy => Setoid.eqvGen_le (s := EqvGen.setoid r') h hxy)
    fun q => Quotient.inductionOn' q fun x => ⟨Quotient.mk'' x, rfl⟩

/-- Points related to none are classes by themselves. -/
theorem classCount_sum_isolated [Finite α] [Finite β] (r : α → α → Prop) :
    classCount (fun x y : α ⊕ β => ∃ a a', r a a' ∧ x = .inl a ∧ y = .inl a') =
      classCount r + Nat.card β := by
  let s := EqvGen.setoid fun x y : α ⊕ β => ∃ a a', r a a' ∧ x = .inl a ∧ y = .inl a'
  rw [classCount, classCount, ← Nat.card_sum]
  let f : α ⊕ β → Quotient (EqvGen.setoid r) ⊕ β := Sum.map (Quotient.mk _) id
  have hf : s ≤ Setoid.ker f := Setoid.eqvGen_le <| by
    rintro _ _ ⟨a, a', h, rfl, rfl⟩
    exact congrArg Sum.inl (Quotient.sound (EqvGen.rel _ _ h))
  have hinl : ∀ a a', EqvGen r a a' → s (.inl a) (.inl a') := fun a a' h =>
    Setoid.eqvGen_le (s := s.comap Sum.inl) (fun a a' h => .rel _ _ ⟨a, a', h, rfl, rfl⟩) h
  refine Nat.card_eq_of_bijective (Quotient.lift f fun _ _ h => hf h) ⟨?_, ?_⟩
  · intro p q h
    induction p, q using Quotient.inductionOn₂ with | _ x y => ?_
    refine Quotient.sound ?_
    rcases x with a | b <;> rcases y with a' | b'
    · exact hinl a a' (Quotient.exact (Sum.inl_injective h))
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · obtain rfl : b = b' := Sum.inr_injective h
      exact s.refl _
  · rintro (q | b)
    · induction q using Quotient.inductionOn with | _ a => ?_
      exact ⟨Quotient.mk _ (.inl a), rfl⟩
    · exact ⟨Quotient.mk _ (.inr b), rfl⟩

/-- Setting one class aside leaves one class less. -/
theorem classCount_ne_add_one [Finite α] (r : α → α → Prop) (q : Quotient (EqvGen.setoid r)) :
    classCount (fun x y : {x // Quotient.mk (EqvGen.setoid r) x ≠ q} => r x.1 y.1) + 1 =
      classCount r := by
  classical
  let s := EqvGen.setoid fun x y : {x // Quotient.mk (EqvGen.setoid r) x ≠ q} => r x.1 y.1
  have hlift : ∀ x y, EqvGen r x y → ∀ hx hy, s ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y h
    induction h with
    | rel x y h => exact fun _ _ => .rel _ _ h
    | refl x => exact fun _ _ => .refl _
    | symm x y _ ih => exact fun hy hx => s.symm (ih hx hy)
    | trans x z y h _ ih ih' =>
      intro hx hy
      have hz : Quotient.mk (EqvGen.setoid r) z ≠ q := by
        rwa [← show Quotient.mk (EqvGen.setoid r) x = Quotient.mk _ z from Quotient.sound h]
      exact s.trans (ih hx hz) (ih' hz hy)
  let f : Quotient s → {c : Quotient (EqvGen.setoid r) // c ≠ q} :=
    Quotient.lift (fun x => ⟨Quotient.mk _ x.1, x.2⟩) fun x y h => Setoid.eqvGen_le
      (s := Setoid.ker fun x : {x // Quotient.mk (EqvGen.setoid r) x ≠ q} =>
        (⟨Quotient.mk _ x.1, x.2⟩ : {c : Quotient (EqvGen.setoid r) // c ≠ q}))
      (fun x y h => Subtype.ext (Quotient.sound (EqvGen.rel _ _ h))) h
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      induction x, y using Quotient.inductionOn₂ with | _ x y => ?_
      exact Quotient.sound (hlift _ _ (Quotient.exact (congrArg Subtype.val h)) x.2 y.2)
    · rintro ⟨c, hc⟩
      induction c using Quotient.inductionOn with | _ x => ?_
      exact ⟨Quotient.mk _ ⟨x, hc⟩, rfl⟩
  let := Fintype.ofFinite (Quotient (EqvGen.setoid r))
  have := Fintype.card_pos_iff.2 (⟨q⟩ : Nonempty (Quotient (EqvGen.setoid r)))
  change Nat.card (Quotient s) + 1 = Nat.card (Quotient (EqvGen.setoid r))
  rw [Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  omega

end Canon.Flyping

/-
Orbit counting with parity: the lifts of a relation with signs.
-/
import Mathlib.Data.Set.Function
import Mathlib.Logic.Relation

/-!
# Lifts of a relation with signs

A relation on pieces in which each related pair carries a sign is seen on the two lifts of the
pieces.  When the pieces are numbered, the lifts joined are the lifts of the numbers joined.

## Main definitions

* `OrbitCount.LiftedRel`: the relation on the lifts.

## Main results

* `OrbitCount.exists_liftedRel`: chains lift.
* `OrbitCount.eqvGen_position_iff`: the lifts of the numbers.
-/

namespace NormalSurfaces.OrbitCount

open Relation

variable {α : Type*} (R : α → α → Bool → Prop)

/-- A related pair seen on the lifts: the sign is added. -/
def LiftedRel (u v : α × Bool) : Prop :=
  ∃ o, R u.1 v.1 o ∧ v.2 = Bool.xor u.2 o

variable {R}

/-- Lifted classes project to classes. -/
theorem eqvGen_of_eqvGen_liftedRel {u v : α × Bool} (h : EqvGen (LiftedRel R) u v) :
    EqvGen (fun b c => ∃ o, R b c o) u.1 v.1 := by
  induction h with
  | rel u v h => exact .rel _ _ ⟨h.choose, h.choose_spec.1⟩
  | refl u => exact .refl _
  | symm u v _ ih => exact .symm _ _ ih
  | trans u v w _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- A chain of related pieces lifts from either lift of either end. -/
theorem exists_liftedRel {a b : α} (h : EqvGen (fun b c => ∃ o, R b c o) a b) :
    (∀ s, ∃ s', EqvGen (LiftedRel R) (a, s) (b, s')) ∧
      ∀ s, ∃ s', EqvGen (LiftedRel R) (b, s) (a, s') := by
  induction h with
  | rel a b h =>
    obtain ⟨o, ho⟩ := h
    exact ⟨fun s => ⟨Bool.xor s o, .rel _ _ ⟨o, ho, rfl⟩⟩,
      fun s => ⟨Bool.xor s o, .symm _ _ (.rel _ _ ⟨o, ho, by cases s <;> cases o <;> rfl⟩)⟩⟩
  | refl a => exact ⟨fun s => ⟨s, .refl _⟩, fun s => ⟨s, .refl _⟩⟩
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ =>
    refine ⟨fun s => ?_, fun s => ?_⟩
    · obtain ⟨s', h⟩ := ih₁.1 s
      obtain ⟨s'', h'⟩ := ih₂.1 s'
      exact ⟨s'', .trans _ _ _ h h'⟩
    · obtain ⟨s', h⟩ := ih₂.2 s
      obtain ⟨s'', h'⟩ := ih₁.2 s'
      exact ⟨s'', .trans _ _ _ h h'⟩

/-- When pieces are numbered without repetition and a relation on the numbers is that of the
related pieces, the numbers of two pieces are in one orbit exactly when their lifts are. -/
theorem eqvGen_position_iff {G : ℕ × Bool → ℕ × Bool → Prop} {pos : α → ℕ} {A : Set α}
    (hpos : A.InjOn pos) (hmem : ∀ a b o, R a b o → a ∈ A ∧ b ∈ A)
    (hG : ∀ u v, G u v ↔ ∃ a b o, R a b o ∧ u.1 = pos a ∧ v.1 = pos b ∧ v.2 = Bool.xor u.2 o)
    {a b : α} (ha : a ∈ A) (hb : b ∈ A) (s s' : Bool) :
    EqvGen G (pos a, s) (pos b, s') ↔ EqvGen (LiftedRel R) (a, s) (b, s') := by
  constructor
  · intro h
    have key : ∀ u v : ℕ × Bool, EqvGen G u v → u = v ∨ ∃ a b, a ∈ A ∧ b ∈ A ∧
        u.1 = pos a ∧ v.1 = pos b ∧ EqvGen (LiftedRel R) (a, u.2) (b, v.2) := by
      intro u v h
      induction h with
      | rel u v h =>
        obtain ⟨a, b, o, ho, hu, hv, hs⟩ := (hG u v).1 h
        exact .inr ⟨a, b, (hmem a b o ho).1, (hmem a b o ho).2, hu, hv, .rel _ _ ⟨o, ho, hs⟩⟩
      | refl u => exact .inl rfl
      | symm u v _ ih =>
        rcases ih with rfl | ⟨a, b, hA, hB, hu, hv, h⟩
        exacts [.inl rfl, .inr ⟨b, a, hB, hA, hv, hu, .symm _ _ h⟩]
      | trans u v w _ _ ih₁ ih₂ =>
        rcases ih₁ with rfl | ⟨a, b, hA, hB, hu, hv, h⟩
        · exact ih₂
        · rcases ih₂ with rfl | ⟨b', c, hB', hC, hv', hw, h'⟩
          · exact .inr ⟨a, b, hA, hB, hu, hv, h⟩
          · obtain rfl := hpos hB hB' (hv.symm.trans hv')
            exact .inr ⟨a, c, hA, hC, hu, hw, .trans _ _ _ h h'⟩
    rcases key _ _ h with h' | ⟨a', b', hA, hB, ea, eb, h'⟩
    · obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 h'
      obtain rfl := hpos ha hb h₁
      exact .refl _
    · obtain rfl := hpos ha hA ea
      obtain rfl := hpos hb hB eb
      exact h'
  · intro h
    have key : ∀ u v, EqvGen (LiftedRel R) u v →
        EqvGen G (pos u.1, u.2) (pos v.1, v.2) := by
      intro u v h
      induction h with
      | rel u v h =>
        obtain ⟨o, ho, hs⟩ := h
        exact .rel _ _ ((hG _ _).2 ⟨u.1, v.1, o, ho, rfl, rfl, hs⟩)
      | refl u => exact .refl _
      | symm u v _ ih => exact .symm _ _ ih
      | trans u v w _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    exact key _ _ h

end NormalSurfaces.OrbitCount

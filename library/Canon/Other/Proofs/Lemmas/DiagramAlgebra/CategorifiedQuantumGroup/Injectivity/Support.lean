import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Injectivity.TopTest
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Basic

/-!
# Where a lowest vector tensor a highest one can go

On a lowest vector tensor a highest one each letter of a sequence acts on one of the two factors.
An upward letter raises the lowest factor or takes a strand off the other, a downward letter the
reverse. So a sequence reaches `ν` raised and `ν'` lowered strands only if it has at least as many
letters, and with no more letters only if it is a rearrangement of the sorted sequences.

## Main definitions

* `Canon.CategorifiedQuantumGroup.Reaches`: the components that a sequence reaches.

## Main statements

* `Canon.CategorifiedQuantumGroup.IsLower.not_reaches`: a lower sequence does not reach the layer.
* `Canon.CategorifiedQuantumGroup.vanishes_of_not_reaches`: the other components vanish.
-/

noncomputable section

namespace Canon

variable {I : Type*}

namespace CategorifiedQuantumGroup

open SignedIndex
open scoped Classical

/-- The sequence can carry a lowest tensor a highest vector to `ν` raised and `ν'` lowered
strands. -/
def Reaches : SignedSequence I → (I →₀ ℕ) → (I →₀ ℕ) → Prop
  | [], ν, ν' => ν = 0 ∧ ν' = 0
  | pos i :: z, ν, ν' =>
    (0 < ν i ∧ Reaches z (ν - Finsupp.single i 1) ν') ∨ Reaches z ν (ν' + Finsupp.single i 1)
  | neg i :: z, ν, ν' =>
    Reaches z (ν + Finsupp.single i 1) ν' ∨ (0 < ν' i ∧ Reaches z ν (ν' - Finsupp.single i 1))

lemma toMultiset_eq_cons {ν : I →₀ ℕ} {i : I} (h : 0 < ν i) :
    Finsupp.toMultiset ν = i ::ₘ Finsupp.toMultiset (ν - Finsupp.single i 1) := by
  have hle : Finsupp.single i 1 ≤ ν := Finsupp.single_le_iff.2 h
  conv_lhs => rw [← add_tsub_cancel_of_le hle]
  simp

/-- A sequence has a letter for each strand that it reaches, and no others only if it is a
rearrangement. -/
lemma Reaches.length_le : ∀ {z : SignedSequence I} {ν ν' : I →₀ ℕ}, Reaches z ν ν' →
    (Finsupp.toMultiset ν).card + (Finsupp.toMultiset ν').card ≤ z.length ∧
      (z.length ≤ (Finsupp.toMultiset ν).card + (Finsupp.toMultiset ν').card →
        (z : Multiset (SignedIndex I)) =
          (Finsupp.toMultiset ν).map pos + (Finsupp.toMultiset ν').map neg)
  | [], _, _, ⟨rfl, rfl⟩ => by simp
  | pos i :: z, ν, ν', h => by
    rcases h with ⟨hi, h⟩ | h
    · obtain ⟨h₁, h₂⟩ := h.length_le
      rw [toMultiset_eq_cons hi]
      refine ⟨by simpa [add_right_comm] using Nat.succ_le_succ h₁, fun hle => ?_⟩
      simp only [Multiset.card_cons, List.length_cons] at hle
      rw [Multiset.map_cons, Multiset.cons_add, ← h₂ (by omega)]
      rfl
    · have h₁ := h.length_le.1
      simp only [map_add, Finsupp.toMultiset_single, one_smul, Multiset.card_add,
        Multiset.card_singleton] at h₁
      simp only [List.length_cons]
      exact ⟨by omega, fun hle => by omega⟩
  | neg i :: z, ν, ν', h => by
    rcases h with h | ⟨hi, h⟩
    · have h₁ := h.length_le.1
      simp only [map_add, Finsupp.toMultiset_single, one_smul, Multiset.card_add,
        Multiset.card_singleton] at h₁
      simp only [List.length_cons]
      exact ⟨by omega, fun hle => by omega⟩
    · obtain ⟨h₁, h₂⟩ := h.length_le
      rw [toMultiset_eq_cons hi]
      refine ⟨by simpa [add_assoc] using Nat.succ_le_succ h₁, fun hle => ?_⟩
      simp only [Multiset.card_cons, List.length_cons] at hle
      rw [Multiset.map_cons, Multiset.add_cons, ← h₂ (by omega)]
      rfl

/-- A lower sequence does not reach the layer. -/
theorem IsLower.not_reaches {ν ν' : I →₀ ℕ} {z : SignedSequence I} (hz : IsLower ν ν' z) :
    ¬Reaches z ν ν' := fun h => hz.2 (h.length_le.2 hz.1)

universe v w z'

variable {k : Type z'} [CommRing k] {C : Type v} [CategoryTheory.Category.{w} C]
  [CategoryTheory.Preadditive C] [CategoryTheory.Linear k C]

/-- A property of the components that holds outside `(0, 0)` for the vacuum and moves as the
letters do holds for each component that a sequence does not reach. -/
theorem vanishes_of_not_reaches (A : TwoKacMoody.Action k C I) {M : C}
    (V : (I →₀ ℕ) → (I →₀ ℕ) → C → Prop)
    (hnil : ∀ ν ν', ¬(ν = 0 ∧ ν' = 0) → V ν ν' M)
    (hpos : ∀ i ν ν' N, (0 < ν i → V (ν - Finsupp.single i 1) ν' N) →
      V ν (ν' + Finsupp.single i 1) N → V ν ν' ((A.G (pos i)).obj N))
    (hneg : ∀ i ν ν' N, V (ν + Finsupp.single i 1) ν' N →
      (0 < ν' i → V ν (ν' - Finsupp.single i 1) N) → V ν ν' ((A.G (neg i)).obj N)) :
    ∀ (z : SignedSequence I) (ν ν' : I →₀ ℕ), ¬Reaches z ν ν' → V ν ν' (A.pathObj z M)
  | [], ν, ν', h => hnil ν ν' h
  | pos i :: z, ν, ν', h => hpos i ν ν' _
      (fun hi => vanishes_of_not_reaches A V hnil hpos hneg z _ _ fun hr => h (.inl ⟨hi, hr⟩))
      (vanishes_of_not_reaches A V hnil hpos hneg z _ _ fun hr => h (.inr hr))
  | neg i :: z, ν, ν', h => hneg i ν ν' _
      (vanishes_of_not_reaches A V hnil hpos hneg z _ _ fun hr => h (.inl hr))
      (fun hi => vanishes_of_not_reaches A V hnil hpos hneg z _ _ fun hr => h (.inr ⟨hi, hr⟩))

end CategorifiedQuantumGroup

end Canon

end

/-
The colourings that are constant on the arcs of a pairing.
-/
import Canon.Lemmas.TemperleyLieb.Semantics
import Mathlib.Data.Fintype.Pi

/-!
# Counting the colourings of a pairing

The two-colourings that are constant on the arcs of a pairing of `2 N` points without fixed
points are chosen freely at one end of each arc, so there are `2 ^ N` of them.

## Main results

* `TemperleyLiebB.natCard_compat_bool`.
-/

namespace TemperleyLiebB

/-- A pairing of `2 N` points without fixed points has `2 ^ N` compatible two-colourings. -/
theorem natCard_compat_bool {W : Type*} [Finite W] {σ : W → W} (h : IsPairing σ ∅) {N : ℕ}
    (hW : Nat.card W = 2 * N) : Nat.card {c : W → Bool // Compat σ c} = 2 ^ N := by
  classical
  have hne : ∀ w, σ w ≠ w := fun w hw => (h.2 w).1 hw
  let p : W → ℕ := fun w => (Finite.equivFin W w : ℕ)
  have hp : Function.Injective p := Fin.val_injective.comp (Finite.equivFin W).injective
  have hdich : ∀ w, ¬ p w < p (σ w) → p (σ w) < p (σ (σ w)) := fun w hw => by
    rw [h.1]
    exact lt_of_le_of_ne (not_lt.1 hw) fun e => hne w (hp e)
  let T := {w : W // p w < p (σ w)}
  let split : W ≃ T ⊕ T :=
    { toFun := fun w => if hw : p w < p (σ w) then .inl ⟨w, hw⟩ else .inr ⟨σ w, hdich w hw⟩
      invFun := fun t => t.elim (fun t => t.1) fun t => σ t.1
      left_inv := fun w => by by_cases hw : p w < p (σ w) <;> simp [hw, h.1]
      right_inv := by
        rintro (⟨t, ht⟩ | ⟨t, ht⟩)
        · simp [ht]
        · have ht' : ¬ p (σ t) < p t := not_lt.2 ht.le
          simp [ht', h.1] }
  let choice : {c : W → Bool // Compat σ c} ≃ (T → Bool) :=
    { toFun := fun c t => c.1 t.1
      invFun := fun d => ⟨fun w => (split w).elim d d, fun w => by
        by_cases hw : p w < p (σ w)
        · have hw' : ¬ p (σ w) < p w := not_lt.2 hw.le
          simp [split, hw, hw', h.1]
        · simp [split, hw, hdich w hw]⟩
      left_inv := fun c => Subtype.ext (funext fun w => by
        by_cases hw : p w < p (σ w) <;> simp [split, hw, c.2 w])
      right_inv := fun d => funext fun t => by simp [split, t.2] }
  have hT : Nat.card T = N := by
    rw [Nat.card_congr split, Nat.card_sum] at hW
    omega
  rw [Nat.card_congr choice, Nat.card_fun, hT, Nat.card_eq_fintype_card, Fintype.card_bool]

end TemperleyLiebB

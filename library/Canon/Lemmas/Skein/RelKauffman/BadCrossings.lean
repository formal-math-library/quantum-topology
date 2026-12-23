/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.PlaneCrossings

/-!
# Crossings of a plane diagram against a height function

A height function on the parameters of the curves of a plane diagram orders the two branches at
every crossing where it separates them.  The *bad crossings* are those at which the upper
branch of the diagram is not the higher one.  Changing a bad crossing removes it and creates no
other.

## Main results

* `Skein.RelKauffmanCylinder.isOver_iff_of_badCrossings_eq_empty`: without bad crossings the
  diagram agrees with the height function.
* `Skein.RelKauffmanCylinder.badCrossings_crossingChange`: changing a bad crossing.
-/

open Set Diagram

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-- The crossings of a plane diagram at which the upper branch is not the one that the height
function `H` puts higher. -/
def badCrossings {k : ℕ} (D : PlaneDiagram k) (H : Fin k → ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ i j s t, D i s = p ∧ D j t = p ∧ ¬ SameParam i j s t ∧ D.IsOver i s ∧
    ¬ H j (t / (2 * Real.pi)) < H i (s / (2 * Real.pi))}

/-- The bad crossings are crossings. -/
theorem badCrossings_subset {k : ℕ} (D : PlaneDiagram k) (H : Fin k → ℝ → ℝ) :
    badCrossings D H ⊆ D.crossings := by
  rintro p ⟨i, j, s, t, h1, h2, h3, -, -⟩
  exact ⟨i, j, s, t, h1, h2, h3⟩

/-- A height function of period `1` takes the same value at the rescaled parameters of one point
of the circles. -/
theorem apply_div_eq_of_sameParam {k : ℕ} {H : Fin k → ℝ → ℝ}
    (hper : ∀ i s, H i (s + 1) = H i s) {i j : Fin k} {s t : ℝ} (h : SameParam i j s t) :
    H i (s / (2 * Real.pi)) = H j (t / (2 * Real.pi)) := by
  obtain ⟨rfl, m, hm⟩ := h
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h1 : s / (2 * Real.pi) = t / (2 * Real.pi) + m * 1 := by
    field_simp
    linarith
  have hp : Function.Periodic (H i) 1 := hper i
  rw [h1]
  exact hp.int_mul m _

/-- Without bad crossings the crossings agree with the height function. -/
theorem isOver_iff_of_badCrossings_eq_empty {k : ℕ} {D : PlaneDiagram k} {H : Fin k → ℝ → ℝ}
    (hB : badCrossings D H = ∅) {i j : Fin k} {s t : ℝ} (hst : D i s = D j t)
    (hne : ¬ SameParam i j s t) :
    D.IsOver i s ↔ H j (t / (2 * Real.pi)) < H i (s / (2 * Real.pi)) := by
  constructor
  · intro ho
    by_contra hlt
    have hmem : D i s ∈ badCrossings D H := ⟨i, j, s, t, rfl, hst.symm, hne, ho, hlt⟩
    rw [hB] at hmem
    exact hmem
  · intro hlt
    by_contra ho
    have hne' : ¬ SameParam j i t s := fun h => hne h.symm
    have ho' : D.IsOver j t := by
      by_contra hj
      exact ho ((D.isOver_xor hst hne).2 hj)
    have hmem : D j t ∈ badCrossings D H :=
      ⟨j, i, t, s, rfl, hst, hne', ho', fun h => absurd hlt (not_lt.2 h.le)⟩
    rw [hB] at hmem
    exact hmem

/-- Changing a bad crossing removes it from the bad crossings and adds none; the
crossings of two bands on which the diagram agrees with `H` keep agreeing. -/
theorem badCrossings_crossingChange {k : ℕ} {D D' : PlaneDiagram k} {H : Fin k → ℝ → ℝ}
    (hper : ∀ i s, H i (s + 1) = H i s)
    (hsep : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
      H i (s / (2 * Real.pi)) ≠ H j (t / (2 * Real.pi)))
    {i₁ i₂ : Fin k} {s₁ s₂ : ℝ} (hx : D i₁ s₁ = D i₂ s₂) (hne : ¬ SameParam i₁ i₂ s₁ s₂)
    (hov : D.IsOver i₁ s₁) (hbad : ¬ H i₂ (s₂ / (2 * Real.pi)) < H i₁ (s₁ / (2 * Real.pi)))
    (hc' : ∀ i t, D' i t = D i t)
    (hov' : ∀ i t, D'.IsOver i t ↔ (D.IsOver i t ↔ D i t ≠ D i₁ s₁)) :
    badCrossings D' H ⊆ badCrossings D H \ {D i₁ s₁} ∧
    ∀ (C : Fin k → Prop), (∀ i j s t, D i s = D j t → ¬ SameParam i j s t → C i → C j →
        (D.IsOver i s ↔ H j (t / (2 * Real.pi)) < H i (s / (2 * Real.pi)))) →
      ∀ i j s t, D' i s = D' j t → ¬ SameParam i j s t → C i → C j →
        (D'.IsOver i s ↔ H j (t / (2 * Real.pi)) < H i (s / (2 * Real.pi))) := by
  -- two different points of the circles over the changed crossing are its two branches
  have hbranch : ∀ i j s t, D i s = D i₁ s₁ → D j t = D i s → ¬ SameParam i j s t →
      (SameParam i i₁ s s₁ ∧ SameParam j i₂ t s₂) ∨
        (SameParam i i₂ s s₂ ∧ SameParam j i₁ t s₁) := by
    intro i j s t hi hj hij
    rcases D.sameParam_or_sameParam hx hi hne with h1 | h1 <;>
      rcases D.sameParam_or_sameParam hx (hj.trans hi) hne with h2 | h2
    · exact absurd (h1.trans h2.symm) hij
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) hij
  constructor
  · rintro p ⟨i, j, s, t, hi, hj, hij, ho, hlt⟩
    rw [hc'] at hi hj
    rw [hov'] at ho
    by_cases hp : D i s = D i₁ s₁
    · exfalso
      have hnot : ¬ D.IsOver i s := fun h => (ho.1 h) hp
      rcases hbranch i j s t hp (hj.trans hi.symm) hij with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact hnot ((D.over_iff_of_sameParam h1).2 hov)
      · rw [apply_div_eq_of_sameParam hper h1, apply_div_eq_of_sameParam hper h2] at hlt
        exact hsep i₁ i₂ s₁ s₂ hx hne (le_antisymm (not_lt.1 hbad) (not_lt.1 hlt))
    · refine ⟨⟨i, j, s, t, hi, hj, hij, ho.2 hp, hlt⟩, ?_⟩
      rw [← hi]
      exact hp
  · intro C hC i j s t hst hij hCi hCj
    rw [hc', hc'] at hst
    rw [hov']
    by_cases hp : D i s = D i₁ s₁
    · exfalso
      have key : C i₁ ∧ C i₂ := by
        rcases hbranch i j s t hp hst.symm hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1.1 ▸ hCi, h2.1 ▸ hCj⟩
        · exact ⟨h2.1 ▸ hCj, h1.1 ▸ hCi⟩
      exact hbad ((hC i₁ i₂ s₁ s₂ hx hne key.1 key.2).1 hov)
    · rw [← hC i j s t hst hij hCi hCj]
      exact ⟨fun h => h.2 hp, fun h => ⟨fun _ => hp, fun _ => h⟩⟩

end RelKauffmanCylinder

end Skein

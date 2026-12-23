import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Linarith

/-!
# A nice map carries no non-negative periodic weight

The combinatorial core of "a nice diagram is admissible". On darts with the four involutions `sA`,
`sB` (to the other end of the alpha, resp. beta edge in the same face) and `fA`, `fB` (across the
alpha, resp. beta axis at the same crossing) a periodic weight is constant on faces and balanced at
every crossing. If all unbased faces are bigons or squares and every part off alpha, and every part
off beta, has a based face, then a non-negative periodic weight vanishes: a positive jump across an
alpha edge would spread over a whole part off alpha and keep the base points out of it.

## Main results

* `Canon.Floer.Heegaard.periodicWeight_eq_zero`.
-/

namespace Canon.Floer.Heegaard

variable {D : Type*}

/-- The weight does not drop across an alpha edge, if all unbased faces have at most four darts and
each part off alpha has a based face. -/
theorem periodicWeight_le_flip (sA sB fA fB : D → D) (φ : D → ℤ) (based : D → Prop)
    (hsB : Function.Involutive sB) (hsfA : ∀ d, sA (fA d) = fA (sA d))
    (hsfB : ∀ d, sB (fB d) = fB (sB d))
    (hφA : ∀ d, φ (sA d) = φ d) (hφB : ∀ d, φ (sB d) = φ d)
    (hvertex : ∀ d, φ d - φ (fA d) = φ (fB d) - φ (fA (fB d))) (hpos : ∀ d, 0 ≤ φ d)
    (hzero : ∀ d, based d → φ d = 0) (hnice : ∀ d, ¬based d → sA (sB d) = sB (sA d))
    (hreach : ∀ T : Set D, T.Nonempty → (∀ d ∈ T, sA d ∈ T ∧ sB d ∈ T ∧ fB d ∈ T) →
      ∃ d ∈ T, based d)
    (d : D) : φ d ≤ φ (fA d) := by
  by_contra hd
  push Not at hd
  set high : D → Prop := fun x => φ (fA x) < φ x with hhigh
  have highA : ∀ x, high x → high (sA x) := fun x hx => by
    simp only [hhigh, hφA, ← hsfA]
    exact hx
  have highB : ∀ x, high x → high (fB x) := fun x hx => by
    simp only [hhigh] at hx ⊢
    have := hvertex x
    omega
  have hnb : ∀ x, high x ∨ high (sB x) → ¬based x := fun x hx hb => by
    have h0 := hzero x hb
    have h1 := hpos (fA x)
    have h2 := hpos (fA (sB x))
    rcases hx with hx | hx <;> simp only [hhigh, hφB] at hx <;> omega
  obtain ⟨x, hx, hb⟩ := hreach {x | high x ∨ high (sB x)} ⟨d, Or.inl hd⟩ fun x hx => by
    refine ⟨?_, ?_, ?_⟩
    · rcases hx with hx | hx
      · exact Or.inl (highA x hx)
      · exact Or.inr (hnice x (hnb x (Or.inr hx)) ▸ highA _ hx)
    · rcases hx with hx | hx
      · exact Or.inr ((hsB x).symm ▸ hx)
      · exact Or.inl hx
    · rcases hx with hx | hx
      · exact Or.inl (highB x hx)
      · exact Or.inr ((hsfB x).symm ▸ highB _ hx)
  exact hnb x hx hb

/-- A non-negative periodic weight on a nice map vanishes. -/
theorem periodicWeight_eq_zero (sA sB fA fB : D → D) (φ : D → ℤ) (based : D → Prop)
    (hsA : Function.Involutive sA) (hsB : Function.Involutive sB)
    (hfB : Function.Involutive fB)
    (hsfA : ∀ d, sA (fA d) = fA (sA d)) (hsfB : ∀ d, sB (fB d) = fB (sB d))
    (hfAB : ∀ d, fA (fB d) = fB (fA d))
    (hφA : ∀ d, φ (sA d) = φ d) (hφB : ∀ d, φ (sB d) = φ d)
    (hvertex : ∀ d, φ d - φ (fA d) = φ (fB d) - φ (fA (fB d))) (hpos : ∀ d, 0 ≤ φ d)
    (hzero : ∀ d, based d → φ d = 0) (hnice : ∀ d, ¬based d → sA (sB d) = sB (sA d))
    (hreachA : ∀ T : Set D, T.Nonempty → (∀ d ∈ T, sA d ∈ T ∧ sB d ∈ T ∧ fB d ∈ T) →
      ∃ d ∈ T, based d)
    (hreachB : ∀ T : Set D, T.Nonempty → (∀ d ∈ T, sA d ∈ T ∧ sB d ∈ T ∧ fA d ∈ T) →
      ∃ d ∈ T, based d)
    (d : D) : φ d = 0 := by
  have hleA : ∀ x, φ x ≤ φ (fA x) :=
    periodicWeight_le_flip sA sB fA fB φ based hsB hsfA hsfB hφA hφB hvertex hpos hzero
      hnice hreachA
  have hleB : ∀ x, φ x ≤ φ (fB x) :=
    periodicWeight_le_flip sB sA fB fA φ based hsA hsfB hsfA hφB hφA
      (fun x => by have := hvertex x; rw [← hfAB x]; omega) hpos hzero
      (fun x hx => (hnice x hx).symm) fun T hT h => hreachB T hT fun x hx =>
        ⟨(h x hx).2.1, (h x hx).1, (h x hx).2.2⟩
  have heqB : ∀ x, φ (fB x) = φ x := fun x =>
    le_antisymm (by simpa [hfB x] using hleB (fB x)) (hleB x)
  obtain ⟨x, hx, hb⟩ := hreachA {x | φ x = φ d} ⟨d, rfl⟩ fun x (hx : φ x = φ d) =>
    ⟨(hφA x).trans hx, (hφB x).trans hx, (heqB x).trans hx⟩
  rw [← (hx : φ x = φ d), hzero x hb]

end Canon.Floer.Heegaard

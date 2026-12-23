/-
Formal functionals are determined on separated lists.
-/
import Canon.Lemmas.FieldTheory.BVBFV.VectorField

/-!
# Formal functionals on separated lists

If every entry is the sum of entries of two kinds, a formal functional is determined by its
values on lists with the entries of the first kind first.

## Main results

* `QuantisationTheory.BVBFV.Union.eq_of_forall_append`: **two formal functionals are equal.**
-/

open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

variable {W : GradedSpace.{0}} {R : Type*} [CommRing R] [Algebra ℝ R] {f g : List W.Point → R}

/-- An entry moves to the end of a middle part keeping an equality. -/
theorem eq_of_move (hf : f ∈ formalFunctionals W R) (hg : g ∈ formalFunctionals W R)
    (x : W.Point) (l : List W.Point) :
    ∀ pre post, f (pre ++ l ++ x :: post) = g (pre ++ l ++ x :: post) →
      f (pre ++ x :: (l ++ post)) = g (pre ++ x :: (l ++ post)) := by
  induction l with
  | nil =>
    intro pre post h
    rwa [List.append_nil] at h
  | cons y l ih =>
    intro pre post h
    rw [List.cons_append, hf.2.2 pre (l ++ post) x y, hg.2.2 pre (l ++ post) x y]
    have e := ih (pre ++ [y]) post (by simpa using h)
    simp only [List.append_assoc, List.singleton_append] at e
    rw [e]

/-- **Two formal functionals that agree on separated lists agree.** -/
theorem eq_of_forall_append (hf : f ∈ formalFunctionals W R) (hg : g ∈ formalFunctionals W R)
    {p q : W.Point → Prop}
    (hdec : ∀ x : W.Point, p x ∨ q x ∨ ∃ v v' : W.space x.1,
      x.2 = v + v' ∧ p ⟨x.1, v⟩ ∧ q ⟨x.1, v'⟩)
    (h : ∀ l₁ l₂, (∀ x ∈ l₁, p x) → (∀ x ∈ l₂, q x) → f (l₁ ++ l₂) = g (l₁ ++ l₂)) : f = g := by
  suffices key : ∀ (l l₁ l₂ : List W.Point), (∀ x ∈ l₁, p x) → (∀ x ∈ l₂, q x) →
      f (l₁ ++ (l ++ l₂)) = g (l₁ ++ (l ++ l₂)) by
    funext l
    simpa using key l [] [] (by simp) (by simp)
  intro l
  induction l with
  | nil => exact h
  | cons x l ih =>
    intro l₁ l₂ h₁ h₂
    have hp : ∀ z, p z → f (l₁ ++ z :: (l ++ l₂)) = g (l₁ ++ z :: (l ++ l₂)) := fun z hz => by
      have e := ih (l₁ ++ [z]) l₂ (fun u hu => by
        rcases List.mem_append.1 hu with hu | hu
        exacts [h₁ u hu, List.mem_singleton.1 hu ▸ hz]) h₂
      simpa using e
    have hq : ∀ z, q z → f (l₁ ++ z :: (l ++ l₂)) = g (l₁ ++ z :: (l ++ l₂)) := fun z hz =>
      eq_of_move hf hg z l l₁ l₂ (by
        rw [List.append_assoc]
        exact ih l₁ (z :: l₂) h₁ fun u hu => by
          rcases List.mem_cons.1 hu with rfl | hu
          exacts [hz, h₂ u hu])
    rw [List.cons_append]
    rcases hdec x with hx | hx | ⟨v, v', hv, hx, hx'⟩
    · exact hp x hx
    · exact hq x hx
    · rw [show x = ⟨x.1, v + v'⟩ from Sigma.ext rfl (heq_of_eq hv), hf.1, hg.1, hp _ hx, hq _ hx']

end QuantisationTheory.BVBFV.Union

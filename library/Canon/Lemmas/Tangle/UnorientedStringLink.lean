/-
Unoriented string links have one orientation from the top to the bottom.
-/
import Canon.Lemmas.Tangle.ReverseArcs
import Canon.Tangle.StringLink

/-!
# Unoriented string links

A string link on `n` strings is an unoriented tangle without closed components in a box of unit
width whose `i`-th interval connects the point `(p i, 0, height)` of the top with the point
`(p i, 0, 0)` below it. Such a tangle has exactly one orientation in which all strings run from the
top to the bottom.

## Main results

* `TangleB.existsUnique_isStringLink_reverseArcs_iff`
-/

namespace TangleB

/-- **The string links are the unoriented tangles whose `i`-th interval connects the `i`-th point
of the top with the point below it**: such a tangle, in a box of unit width, is oriented in exactly
one way as a string link in the sense of `TangleB.IsStringLink`. -/
theorem existsUnique_isStringLink_reverseArcs_iff {n : ℕ} {p : Fin n → ℝ} {T : TangleB n 0} :
    (∃! s, (T.reverseArcs s).IsStringLink p) ↔ T.width = 1 ∧ ∀ i,
      ({T.arc i 0, T.arc i 1} : Set (ℝ × ℝ × ℝ)) = {(p i, 0, T.height), (p i, 0, 0)} := by
  have hne : ∀ x : ℝ, ((x, 0, T.height) : ℝ × ℝ × ℝ) ≠ (x, 0, 0) := fun x h =>
    T.height_pos.ne' (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h)
  have hs : ∀ s, (T.reverseArcs s).IsStringLink p ↔ T.width = 1 ∧ ∀ i,
      T.arc i (if s i then 1 else 0) = (p i, 0, T.height) ∧
        T.arc i (if s i then 0 else 1) = (p i, 0, 0) := fun s => by
    refine and_congr_right fun _ => forall_congr' fun i => ?_
    rw [reverseArcs_arc, reverseArcs_arc, reverseArcs_height]
    cases s i <;> simp
  simp only [hs, Set.pair_eq_pair_iff]
  constructor
  · rintro ⟨s, ⟨hw, h⟩, -⟩
    exact ⟨hw, fun i => by have := h i; revert this; cases s i <;> simp +contextual⟩
  · rintro ⟨hw, h⟩
    classical
    refine ⟨fun i => decide (T.arc i 0 = (p i, 0, 0)), ⟨hw, fun i => ?_⟩, fun s ⟨_, h'⟩ => ?_⟩
    · rcases h i with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1, hne]
    · funext i
      have := h' i
      revert this
      cases hi : s i <;> simp +contextual [hne]

end TangleB

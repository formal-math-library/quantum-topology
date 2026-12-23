/-
Crossing data without crossings are recorded by the Gauss diagrams without arrows.  Support for
the tests on Gauss diagrams of projections.
-/
import Canon.GaussDiagram.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Crossing data without crossings  It provides `no_crossings_iff`: crossing data on `n` circles without
crossings are recorded exactly by the Gauss diagrams without arrows.  The condition that a Gauss
diagram records crossing data is written out, so that the statement can be used for every notion
of a Gauss diagram of a projection and for its variants.
-/

namespace Virtual.Witnesses

/-- A cyclic word over an empty alphabet is the empty word. -/
theorem cycle_eq_nil_of_isEmpty {α : Type*} [IsEmpty α] (c : Cycle α) : c = Cycle.nil := by
  induction c using Cycle.induction_on with
  | nil => rfl
  | cons a l _ => exact isEmptyElim a

/-- Crossing data without crossings in `[0, 2π)` are recorded exactly by the Gauss diagrams
without arrows.  The condition that a Gauss diagram records the data is written out: lists of ends
and parameters in `[0, 2π)`, increasing along each circle, such that every arrow joins the two
points of a crossing and has the sign of the crossing, and every crossing has an arrow. -/
theorem no_crossings_iff {n : ℕ} (cross pos : Fin n → ℝ → Fin n → ℝ → Prop)
    (hno : ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi → ¬ cross i s j t)
    (G : GaussDiagramB n) :
    (∃ (ends : Fin n → List (Fin G.arrows × Bool)) (θ : Fin G.arrows × Bool → ℝ),
      (∀ i, G.circle i = (ends i : Cycle (Fin G.arrows × Bool))) ∧
        (∀ i, (ends i).Pairwise fun e e' => θ e < θ e') ∧
        (∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi) ∧
        (∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
          cross i (θ (a, false)) j (θ (a, true)) ∧
            (G.sign a = 1 ↔ pos i (θ (a, false)) j (θ (a, true)))) ∧
        ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi → cross i s j t →
          ∃ a, (a, false) ∈ ends i ∧ (a, true) ∈ ends j ∧ θ (a, false) = s ∧ θ (a, true) = t) ↔
      G.arrows = 0 := by
  constructor
  · rintro ⟨ends, θ, hc, -, hθ, harr, -⟩
    by_contra h0
    let a : Fin G.arrows := ⟨0, Nat.pos_of_ne_zero h0⟩
    obtain ⟨i, hi⟩ := G.mem_iff (a, false)
    obtain ⟨j, hj⟩ := G.mem_iff (a, true)
    have hi' : (a, false) ∈ ends i := by
      rw [← Cycle.mem_coe_iff, ← hc i]
      exact (hi i).2 rfl
    have hj' : (a, true) ∈ ends j := by
      rw [← Cycle.mem_coe_iff, ← hc j]
      exact (hj j).2 rfl
    exact hno _ _ _ _ (hθ _).1 (hθ _).2 (hθ _).1 (hθ _).2 (harr a i j hi' hj').1
  · intro h0
    have hE : IsEmpty (Fin G.arrows × Bool) := by
      rw [h0]
      infer_instance
    refine ⟨fun _ => [], fun _ => 0, fun i => cycle_eq_nil_of_isEmpty _, fun _ => List.Pairwise.nil,
      fun e => isEmptyElim e, fun a => isEmptyElim (a, false), ?_⟩
    intro i s j t hs hs' ht ht' hc
    exact absurd hc (hno i s j t hs hs' ht ht')

end Virtual.Witnesses

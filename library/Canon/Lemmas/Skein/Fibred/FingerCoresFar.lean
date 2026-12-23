/-
The cores of the finger near the cut and beyond the box lie on the line `far`.
-/
import Canon.Lemmas.Skein.Fibred.FingerCores
import Canon.Lemmas.Skein.TwoStrand.CoresModel

/-!
# The cores of the finger near the cut and beyond the box

The cores of the finger in unwrapped coordinates (`Skein.Fibred.fingerCores`) consist of the
line `far` and of pieces which stay between the two ends of the cut of the zone `A`, at least
`8 μ` away from them, and which lie at non-positive positions across above the zone `B`.  So a
point of the cores near an end of the cut, or above the zone `B` at a positive position across,
is a point of the line `far` (`Skein.Fibred.eq_far_of_mem_fingerCores`).
-/

open Set

noncomputable section

namespace Skein.Fibred

/-- **The cores of the finger near the cut and beyond the box are the line `far`.**  A point of
the cores of the finger whose height is within `8 μ` of the cut, or which lies above the height
`11 a / 12` at a positive position across, lies on the line `far`. -/
theorem eq_far_of_mem_fingerCores {s μ a P : ℝ} (hs : 0 < s) (hμ : 0 < μ)
    (hμs : 16 * μ ≤ 5 * s) (hμa : 64 * μ < 3 * a) (hP : 2 * a ≤ P)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ fingerCores s μ a P)
    (h : p 0 < -(a / 2) + 8 * μ ∨ P - a / 2 - 8 * μ < p 0 ∨ (11 * a / 12 < p 0 ∧ 0 < p 1)) :
    p 1 = 3 * s ∧ p 2 = 0 := by
  have ha : 0 < a := by linarith
  rcases hp with ((((hp | hp) | hp) | ⟨q, hq, hpq⟩) | ⟨q, ⟨hq, hq0⟩, hpq⟩) | ⟨q, ⟨hq, hq0⟩, hpq⟩
  · exact ⟨hp.1, hp.2.1⟩
  · -- the line `inn`
    obtain ⟨h1, -, -, h4, h5⟩ := hp
    exfalso
    rcases h with h | h | ⟨-, h⟩
    · linarith
    · linarith
    · linarith
  · -- the line `out`
    obtain ⟨h1, -, h4, h5⟩ := hp
    exfalso
    rcases h with h | h | ⟨-, h⟩
    · linarith
    · linarith
    · have h3 : 0 < 3 * s := mul_pos (by norm_num) hs
      linarith
  · -- the turn-backs of the zone `B`
    have hp0 : p 0 = a / 2 + q 0 := by rw [← hpq]; rfl
    have h1 := abs_le.1 hq.2.2.1
    exfalso
    rcases h with h | h | ⟨h, -⟩
    · linarith [h1.1]
    · linarith [h1.2]
    · linarith [h1.2]
  · -- the upper half of the turn-backs of the zone `A`
    have hp0 : p 0 = -(a / 2) + q 0 := by rw [← hpq]; rfl
    have hq0' : (0 : ℝ) < q 0 := hq0
    have h1 := hq.2.1
    have h2 := hq.2.2.1
    rw [abs_of_pos hq0'] at h1 h2
    exfalso
    rcases h with h | h | ⟨h, -⟩
    · linarith
    · linarith
    · linarith
  · -- the lower half of the turn-backs of the zone `A`
    have hp0 : p 0 = P - a / 2 + q 0 := by rw [← hpq]; rfl
    have hp1 : p 1 = -(3 * s / 2) + 3 / 5 * q 1 := by rw [← hpq]; rfl
    have hq0' : q 0 < 0 := hq0
    have h1 := hq.2.1
    have h2 := hq.2.2.1
    rw [abs_of_neg hq0'] at h1 h2
    have h3 := (abs_le.1 (TwoStrand.abs_le_of_mem_turnBackCores hμ (by linarith) hq)).2
    exfalso
    rcases h with h | h | ⟨-, h⟩
    · linarith
    · linarith
    · linarith

end Skein.Fibred

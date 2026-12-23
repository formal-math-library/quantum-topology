/-
Lipschitz constants for the sheets of curves at their ends.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SheetBound
import Canon.Lemmas.SeibergWitten.VortexEnd.SheetPolynomial

/-!
# The slopes of sheets

The sheets of a holomorphic curve at an end are Lipschitz functions on half-planes, and their
constants tend to zero.

## Main result

* `SeibergWitten.VortexPosition.exists_norm_sub_le_of_isSheets`: the constants.
-/

open Complex SeibergWitten.VortexEnd

namespace SeibergWitten.VortexPosition

/-- **Sheets have small slopes** far out, and bounded ones everywhere. -/
theorem exists_norm_sub_le_of_isSheets {τ φ S : ℝ} (hτ : 0 < τ) {m : ℕ} {a : Fin m → ℂ → ℂ}
    (h : IsSheets τ φ S a) :
    (∀ S' > S, ∃ M, ∀ i b b', S' ≤ b.re → S' ≤ b'.re → ‖a i b - a i b'‖ ≤ M * ‖b - b'‖) ∧
      ∀ η > 0, ∃ S' > S, ∀ i b b', S' ≤ b.re → S' ≤ b'.re → ‖a i b - a i b'‖ ≤ η * ‖b - b'‖ := by
  have h1 {S' M : ℝ} (hS : S < S') (hM : ∀ i b, S' ≤ b.re → ‖deriv (a i) b‖ ≤ M) (i : Fin m)
      (b b' : ℂ) (hb : S' ≤ b.re) (hb' : S' ≤ b'.re) : ‖a i b - a i b'‖ ≤ M * ‖b - b'‖ :=
    (convex_halfSpace_re_ge S').norm_image_sub_le_of_norm_deriv_le (fun c hc =>
      (h.differentiableOn i).differentiableAt
        ((isOpen_lt continuous_const continuous_re).mem_nhds (hS.trans_le hc))) (hM i) hb' hb
  refine ⟨fun S' hS => ?_, fun η hη => ?_⟩
  · obtain ⟨K, -, hK⟩ := h.exists_norm_le_of_le hτ (sub_pos.2 hS)
    exact ⟨K, h1 hS fun i b hb => (hK i b (by linarith)).2⟩
  · obtain ⟨S', hS, hK⟩ := h.exists_norm_deriv_sheet_le hη
    exact ⟨S' + 1, by linarith, h1 (by linarith) fun i b hb => hK i b (by linarith)⟩

end SeibergWitten.VortexPosition

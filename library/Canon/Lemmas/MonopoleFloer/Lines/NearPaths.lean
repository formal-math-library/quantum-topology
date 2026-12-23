/-
Perturbations near a moving one-form that rest off finitely many short intervals.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Basic

/-!
# Perturbations near moving one-forms

The Seiberg-Witten equations on the product of the line with a closed three-manifold are perturbed
by an exact one-form that moves for a bounded time. The regular equations near them have
perturbations that move near the times at which the one-form moves, and at finitely many other
places.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.IsNearPath`
-/

open Manifold MonopoleFloer Set

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- The perturbations `p t` are near the moving one-form `w`, up to `ρ`. Off `N` intervals of length
one both rest. -/
structure IsNearPath (D : SliceDatum) (w : ℝ → D.Slice → Fin 3 → ℝ) (ρ : ℝ) (N : ℕ)
    (p : ℝ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice) : Prop where
  fieldNorm_sub_le (t : ℝ) (x : MonopoleFloer.Field D.Slice) : IsSmoothField x →
    fieldNorm D.frame 0 (p t x - (w t, 0)) ≤
      ρ * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) + 1)
  exists_eq : ∃ s : Fin N → ℝ, ∀ a b, a ≤ b → (∀ i, s i + 1 < a ∨ b < s i) →
    ∃ r, IsTame D.isLocalFrameOn D.field r ∧ ∀ t ∈ Icc a b, p t = r ∧ w t = w a

end FurtherProofs.MonopoleKnot.SliceDatum

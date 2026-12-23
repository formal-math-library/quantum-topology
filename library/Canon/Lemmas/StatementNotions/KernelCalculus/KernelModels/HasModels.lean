/-
The models of the layers on the varieties of Cautis and Kamnitzer have bubbles and square zero
dots, with short kernel checks.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelModels.CapSquare
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelModels.NeighbourDots

/-!
# The models of the layers have bubbles and dots of square zero

When the kernels of caps, cups, resolutions and crossings exchange the dots of the directions that
their lifts relate, the layers on the varieties of Cautis and Kamnitzer have models: moves of
height, values at the empty row, resolutions, bubbles and squares of the dots.

The files beside this one prove what is needed for it in forms that the kernel checks quickly, so
that they do not import the modules on free kernels and on the transform of the point by a cap.

## Main results

* `KernelCalculus.KhovanovStudies.KernelModels.layerFunctors_hasModels`
-/

noncomputable section

open CategoryTheory Diagram

open CautisKamnitzer KernelCalculus.CautisKamnitzer KhovanovStudies.KernelShift
  KernelCalculus.KhovanovStudies.KernelShift

namespace KernelCalculus.KhovanovStudies.KernelModels

variable {w : Fin 2 → ℤ} {N : ℕ}

/-- **The models of the layers from the exchanges of the dots.** -/
theorem layerFunctors_hasModels (hN : 0 < N) (hE : HasDotExchanges w N)
    (hlift : LiftsExchange w N) :
    (layerFunctors w hN).HasModels (pointBase w hN) where
  moves := layerFunctors_hasMoves w hN
  base X hX := exists_span_rowValue w hN X hX
  still hi hX := isModel_still w hN hi hX
  turn hi hX hdown := isModel_turn w hN hi hX hdown
  bubble := exists_generates_bubble hN (isBubbleDots_rowPlaceTheta hE hlift)
  turnBubble := exists_generates_turnBubble hN (isBubbleDots_rowPlaceTheta hE hlift)
  square n X hX := by
    refine LayerFunctors.dotEnd_sq_eq_zero (Base := pointBase w hN) ?_ ?_ ?_ n X hX
    · intro i B k a Y hpath hY ha
      have hR := layerFunctors_hasRelations hN hE
      rcases lt_or_ge a i with h | h
      · rw [if_pos h]
        exact hR.left hY hpath h
      · rw [if_neg (not_lt.2 h)]
        obtain ⟨b, rfl⟩ : ∃ b, a = i + b := ⟨a - i, by omega⟩
        have h' := hR.right (a := b) hY hpath (by simpa [StateLayers.place, StateLayers.layerEnds]
          using ha)
        simpa [StateLayers.place, StateLayers.layerEnds, add_assoc, add_comm b 2] using h'
    · exact fun hY a ha B _ => dotEnd_sq_eq_succ w hN hE hlift hY a ha B
    · exact fun Y hY B _ => dotEnd_sq_pairUp_eq_zero hN hY B 0

end KernelCalculus.KhovanovStudies.KernelModels

end

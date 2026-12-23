import Canon.Lemmas.WFoam.Eval.UnzipClear
import Canon.Lemmas.WFoam.Eval.UnzipDiscValue

/-!
# The value of the unzip of a capped edge without wens

The unzip of a capped edge without wens commutes with the value: clear the edge of its
crossings and unzip the bare edge.

## Main results

* `WFoamB.ArrowSpace.value_discUnzipFrom_of_wenFree`.
-/

namespace WFoamB

open Diagram

namespace ArrowSpace

open ArrowAlgebra

variable (K : Type*) [Field K] [CharZero K] (o : Bool)

/-- **The unzip of a capped edge without wens commutes with the value.** -/
theorem value_discUnzipFrom_of_wenFree {W W' : ℕ → Series K 2} {C : Series K 1}
    (hW : ∀ u, IsVertexSeries (W u)) {d : Diagram Bool} (hd : d.Valid) {v c : ℕ}
    {w : List Mark} (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c))
    (hw : Mark.wen ∉ w) (hu : DiscUnzippable v c d)
    (hcap : IsCapSeries (W v)
      (if d.vertices.getD v true then C else tailSignSeries K (fun _ => true) C))
    (hW' : ∀ u, u ≠ v → W' (shiftDown [v] u) = W u) :
    value K o (BoxValues.standard W' C) (discUnzipFrom v d) = fun m =>
      aux K o (Sum.inl (Sum.inr (Sum.inl (End.leg v 0))))
        (value K o (BoxValues.standard W C) d m) := by
  obtain ⟨d', hm, hse, hd', hu', hs', hr⟩ := exists_bare_discUnzip hd hu hs hw
  rw [← value_eq_of_recode K o _ hr,
    value_discUnzipFrom o hd' hs' hu' (by rwa [hse.2.1]) hW',
    value_eq_of_stemMoves K o hW C hm]

end ArrowSpace

end WFoamB

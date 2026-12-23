/-
Growing is a move that carrying homeomorphisms carry along.
-/
import Canon.Lemmas.SpineCalculus.Moves.Grow
import Canon.Lemmas.SpineCalculus.Moves.Steps

/-!
# Growing as a move

Growing the star of the mark is a flip step that keeps the mark, so a move with its mark, and a
homeomorphism that carries one marked linked triangulation to another carries its growing moves to
growing moves of the other.

## Main results

* `SpineCalculus.LinkedTriangulation.Marked.Grow.markedMove`: growing is a marked move.
* `SpineCalculus.LinkedTriangulation.Marked.Grow.of_carrying`: growing is carried along.
-/

open TuraevViro SpineCalculus.Flip

noncomputable section

namespace SpineCalculus.LinkedTriangulation.Marked

variable {M : Type*} [TopologicalSpace M] [T2Space M] {P Q : Marked M}

/-- Growing is a flip step. -/
theorem Grow.isFlipStep (h : Grow P Q) : P.base.IsFlipStep Q.base := by
  obtain ⟨-, s, ord, -, hC⟩ := h
  exact ⟨poles, s, ord, rfl, hC⟩

/-- Growing is a move with its mark. -/
theorem Grow.markedMove (h : Grow P Q) : MarkedMove IsStep P Q :=
  Or.inr ⟨Or.inl h.isFlipStep, h.1⟩

/-- Growing is a move. -/
theorem Grow.move (h : Grow P Q) : Move IsStep P.base Q.base :=
  h.markedMove.move

/-- A growing move is carried along by a homeomorphism that carries the mark. -/
theorem Grow.of_carrying {P' : Marked M} {f : M ≃ₜ M} (C : Carrying f P.base P'.base)
    (hm : f P.mark = P'.mark) (h : Grow P Q) :
    ∃ Q', Grow P' Q' ∧ f Q.mark = Q'.mark ∧ Nonempty (Carrying f Q.base Q'.base) := by
  obtain ⟨hPQ, s, ord, hs, ⟨D⟩⟩ := h
  have g : IsGrowPatch P'.base.quasiRegular P'.mark (C.mapPatch s.toPatch) := hm ▸ hs.mapPatch C
  obtain ⟨E⟩ := C.nonempty_carrying_flip s (growSite g) rfl ord
  exact ⟨_, P'.grow_grown (growSite g) ord g, (congrArg f hPQ).symm.trans hm, ⟨D.symm.trans E⟩⟩

end SpineCalculus.LinkedTriangulation.Marked

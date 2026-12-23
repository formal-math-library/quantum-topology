/-
The planar diagrams of drawn Kirby tangles.
-/
import Canon.Lemmas.StatementNotions.KirbyDrawing.Pieces
import Canon.Lemmas.StatementNotions.KirbyDrawing.Ring
import Canon.Lemmas.StatementNotions.KirbyDrawing.Stable

/-!
# Drawn Kirby tangles have planar diagrams

A Kirby tangle that is drawn by an expression in elementary diagrams is projected to a planar
diagram.  A change of the box and of the parametrisation is a planar isotopy of it.

## Main results

* `StatementNotions.KirbyDrawing.hasRegularProjection_of_draws`.
* `StatementNotions.KirbyDrawing.isPlanarIsotopic_of_isReparam`.
-/

open Kirby Set TangleB
open scoped ContDiff

namespace StatementNotions.KirbyDrawing

variable {a c m : ℕ} {K L K' : KirbyTangle a c m}

/-- A planar isotopy ends at a planar diagram. -/
theorem hasRegularProjection_of_isPlanarIsotopic (h : K.IsPlanarIsotopic K') :
    K'.HasRegularProjection := by
  obtain ⟨-, T, -, -, -, hT, -, -, h, hd⟩ := h
  exact hasRegularProjection_of_isReparam (hT 1) h hd

/-- **A drawn Kirby tangle is projected to a planar diagram.** -/
theorem hasRegularProjection_of_draws {p q : ℕ} {D : KirbyDiagram p q} (h : Draws D K) :
    K.HasRegularProjection := by
  induction h with
  | id v h => exact (isPiece_strands h).2.1
  | crossing o s t h => exact (isPiece_crossing h).2.1
  | cup s h => exact (isPiece_cup h).2.1
  | cap s h => exact (isPiece_cap h).2.1
  | ring v s => exact hasRegularProjection_ring v s
  | bundleCrossing o m n _ ih => exact ih
  | comp _ _ _ _ h | tensor _ _ _ _ h => exact h
  | planarIsotopy _ h => exact hasRegularProjection_of_isPlanarIsotopic h

/-- A Kirby tangle is a rescaling of itself. -/
theorem isRescaling_refl (K : KirbyTangle a c m) : K.IsRescaling K :=
  ⟨id, id, ⟨isIncrDiffeo_id, isIncrDiffeo_id, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
    fun _ _ => rfl⟩

/-- The planar diagram does not change when the components are parametrised in another way in a
rescaled box. -/
theorem isPlanarIsotopic_of_isReparam (hK : K.HasRegularProjection) (hL : K.IsRescaling L)
    (h : L.toFramedTangleB.IsReparam K'.toFramedTangleB) (hd : range L.disk = range K'.disk) :
    K.IsPlanarIsotopic K' :=
  ⟨L, fun _ => K', hL, FramedTangleB.isSmoothFamily_const _,
    fun i => (K'.areSpanningDisks.1 i).comp contDiff_snd,
    fun _ => hasRegularProjection_of_isReparam (hasRegularProjection_of_isRescaling hK hL) h hd,
    h, hd, .refl _, rfl⟩

end StatementNotions.KirbyDrawing

/-
The two versions of the classical trace along the itinerary of a closed curve.
-/
import Canon.Lemmas.QuantumTrace.Classical.Itinerary
import Canon.Published3.Teichmuller.ItineraryTrace

/-!
# The trace along an itinerary

The proofs on quantum traces read the itinerary of a closed curve off its pieces: the piece `j`
enters the face `f j` through the side `a j` and leaves it through the side `b j`.  The sides of a
face are numbered counterclockwise, so the side `a j + 1` lies to the right of the entering curve
and the side `a j + 2` to its left.  A piece that comes back to the side `a j` makes half a turn:
to the right if its entry point comes first on the side, and to the left otherwise.  With these
steps the matrices and the trace are those of the official notion.

## Main results

* `Published3.Links.ItineraryTrace.shearMatrix_eq`, `Published3.Links.ItineraryTrace.turnMatrix_eq`,
  `Published3.Links.ItineraryTrace.itineraryTrace_eq`.
-/

namespace Published3.Links.ItineraryTrace

/-- The shear matrices agree. -/
theorem shearMatrix_eq : _root_.Teichmuller.shearMatrix = Published3.Teichmuller.shearMatrix :=
  rfl

/-- How a piece that enters a face through the side `a` and leaves it through the side `b` passes
through the face, with the number of full turns to the left. -/
def pieceTurn (a b : Fin 3) (first : Prop) [Decidable first] : Option Bool × ℤ :=
  if b = a + 1 then (some false, 0) else if b = a + 2 then (some true, 0)
    else (none, if first then -1 else 0)

/-- The matrices of the pieces agree. -/
theorem turnMatrix_eq (a b : Fin 3) (first : Prop) [Decidable first] :
    _root_.Teichmuller.turnMatrix a b first =
      Published3.Teichmuller.turnMatrix (pieceTurn a b first).1 (pieceTurn a b first).2 := by
  unfold _root_.Teichmuller.turnMatrix pieceTurn
  split_ifs <;> simp [Published3.Teichmuller.turnMatrix]

variable {S F E : Type*} [TopologicalSpace S]

open Classical in
/-- **The traces agree**: the trace of the pieces of a closed curve is the classical trace along its
itinerary. -/
theorem itineraryTrace_eq (T : Surface.IdealTriangulation S F E) (x : E → ℝ) (m : ℕ) (t : ℤ → ℝ)
    (f : ℤ → F) (a b : ℤ → Fin 3) (y : ℤ → ℝ → Fin 3 → ℝ) :
    _root_.Teichmuller.itineraryTrace T x m t f a b y =
      Published3.Teichmuller.itineraryTrace T x (List.ofFn fun j : Fin m => (f j, a j,
        pieceTurn (a j) (b j) (y j (t j) (a j + 1) < y j (t (j + 1)) (a j + 1)))) := by
  simp only [_root_.Teichmuller.itineraryTrace, Published3.Teichmuller.itineraryTrace,
    turnMatrix_eq, shearMatrix_eq, List.map_ofFn]
  rfl

end Published3.Links.ItineraryTrace

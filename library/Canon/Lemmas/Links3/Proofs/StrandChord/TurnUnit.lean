import Canon.Lemmas.StrandChord.ClosedPlat.TurnAll
import Canon.Published3.StrandChord.ReverseAll

/-!
# Units of chord diagrams turned upside down

## Main results

* `Published3.Links.TurnUnit.val_turnUnit`: the unit `StrandChord.turnUnit x` is the unit `x` with
  all strands reversed, by the operation `Published3.StrandChord.reverseAll`.
* `Published3.Links.TurnUnit.val_inv_turnUnit`: its inverse is the inverse of `x` with all strands
  reversed.
-/

namespace Published3.Links.TurnUnit

open _root_.StrandChord

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] (x : (CompletedChordAlgebra R ι)ˣ)

/-- The unit `turnUnit x` is `x` with all strands reversed. -/
theorem val_turnUnit : (turnUnit x).val = StrandChord.reverseAll R ι x.val := rfl

/-- The inverse of the unit `turnUnit x` is the inverse of `x` with all strands reversed. -/
theorem val_inv_turnUnit : (turnUnit x)⁻¹.val = StrandChord.reverseAll R ι x⁻¹.val := rfl

end Published3.Links.TurnUnit

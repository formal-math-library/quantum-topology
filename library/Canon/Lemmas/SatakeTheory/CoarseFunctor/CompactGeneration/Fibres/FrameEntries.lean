import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Data.Matrix.Mul

/-!
# The entries of an invertible matrix and a unit

## Main definitions

* `SatakeTheory.CoarseFunctor.Fibres.frameEntries`: the entries of an invertible matrix, a unit and
  their inverses, which generate the coordinates of the frames of a bundle of which one is given.
-/

namespace SatakeTheory.CoarseFunctor.Fibres

/-- The entries of an invertible matrix, a unit and their inverses. -/
def frameEntries {n B : Type*} [Fintype n] [DecidableEq n] [CommRing B] (M : (Matrix n n B)ˣ)
    (r : Bˣ) : Set B :=
  Set.range (fun p : n × n ↦ M.1 p.1 p.2) ∪ Set.range (fun p : n × n ↦ M⁻¹.1 p.1 p.2) ∪
    {(r : B), ((r⁻¹ : Bˣ) : B)}

end SatakeTheory.CoarseFunctor.Fibres

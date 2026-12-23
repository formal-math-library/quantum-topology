/-
Strands with a direction in the plane.
-/
import Canon.Lemmas.Autonomous.WordCat.Basic
import Mathlib.Logic.Equiv.Bool

/-!
# Strands with a direction

Plane tangles with directed strings are composed of cups and caps between vertical strands.  Each
strand points up or down.

## Main definitions

* `PlaneTangle.strandSig`: the generating data of the words of cups and caps.
-/

open Autonomous.WordCat

namespace PlaneTangle

/-- Strands with a direction: `true` for a strand that points up.  There are no boxes. -/
abbrev strandSig : Sig.{0} where
  Label := Bool
  dual := Equiv.boolNot
  Box := Empty
  dom := nofun
  cod := nofun

end PlaneTangle

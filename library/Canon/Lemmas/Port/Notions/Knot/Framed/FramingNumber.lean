import Canon.Lemmas.Port.Notions.Knot.Framed.Basic
import Canon.Lemmas.Port.Notions.Knot.LinkingNumber
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Topology.Algebra.Order.Field

/-!
# Framing numbers and linking matrices

The framing number (self-linking number) of a component is its linking number with a small
shift of itself along the framing. With the linking numbers of pairs it forms the linking matrix.
-/

noncomputable section

open Filter Topology

namespace Port

namespace SpatialFramedLink

variable (F : SpatialFramedLink)

/-- The shift of a component by `ε` times its framing. -/
def pushOff (i : Fin F.numComponents) (ε : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  F.curve i t + ε • F.framing i t

/-- The framing number, or self-linking number, of a component: its linking number with a small
shift of itself in the direction of the framing.

-/
def framingNumber (i : Fin F.numComponents) : ℤ :=
  round (limUnder (𝓝[>] (0 : ℝ)) fun ε => gaussLinkingIntegral (F.curve i) (F.pushOff i ε))

end SpatialFramedLink

end Port

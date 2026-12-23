import Canon.Other.Proofs.Knot.Framed.Basic
import Canon.Other.Proofs.Knot.LinkingNumber
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Topology.Algebra.Order.Field

/-!
# Framing numbers and linking matrices

The framing number (self-linking number) of a component is its linking number with a small
shift of itself along the framing. With the linking numbers of pairs it forms the linking matrix.
-/

noncomputable section

open Filter Topology

namespace Canon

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

/-- The framed link has framing number zero on every component.
-/
def IsZeroFramed : Prop := ∀ i, F.framingNumber i = 0

/-- The linking matrix of an oriented framed link: linking numbers off the diagonal and framing
numbers on it.
-/
def linkingMatrix : Matrix (Fin F.numComponents) (Fin F.numComponents) ℤ :=
  fun i j => if h : i = j then F.framingNumber i else F.toLink.linkingNumber h

end SpatialFramedLink

end Canon

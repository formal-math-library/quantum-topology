import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide
import Canon.Other.Proofs.Manifold.EulerCharacteristic

/-!
# Sutured pieces, competitors and tautness

A sutured piece is a connected compact side and a function on it whose sign on the
edge gives the two parts `R₊` and `R₋`; its zeros on the edge are the sutures, some of which
are marked as filled. A competitor is the frontier of a region of the piece that meets the edge in
`R₊`, without sphere components, and the piece is taut when spheres in it bound balls and no
competitor has greater Euler characteristic than `R₊` and `R₋`.

The edge need not be connected: filling can disconnect it.
Tautness is read in the Euler characteristic instead of the Thurston norm, so no relative homology
is needed.

## Main definitions

* `Canon.Sutured.Piece`
* `Canon.Sutured.Piece.IsCompetitor`
* `Canon.Sutured.Piece.IsTaut`
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- A connected compact side, a function whose sign on the edge splits it into
`R₊` and `R₋`, and the sutures that are to be filled. The band `|sign| ≤ 1` of the edge is a
product neighbourhood of the sutures. -/
structure Piece (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] where
  /-- The piece is `0 ≤ height`. -/
  height : N → ℝ
  /-- The sutures are the zeros of `sign` on the edge. -/
  sign : N → ℝ
  /-- The sutures that are to be filled. -/
  filled : Set N
  isCompactSide : Chartwise.IsCompactSide height
  contMDiff_sign : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ sign
  transverse : ∀ x, height x = 0 → |sign x| ≤ 1 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (height y, sign y)) x)
  isConnected : IsConnected {x | 0 ≤ height x}
  filled_subset : filled ⊆ {x | height x = 0 ∧ sign x = 0}
  filled_components :
    ∀ x ∈ filled, connectedComponentIn {y | height y = 0 ∧ sign y = 0} x ⊆ filled

namespace Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable (P : Piece N)

/-- The piece as a set. -/
def side : Set N := {x | 0 ≤ P.height x}

/-- The edge of the piece. -/
def edge : Set N := {x | P.height x = 0}

/-- The sutures. -/
def sutures : Set N := {x | P.height x = 0 ∧ P.sign x = 0}

/-- The part `R₊` of the edge. -/
def rPlus : Set N := {x | P.height x = 0 ∧ 0 ≤ P.sign x}

/-- The part `R₋` of the edge. -/
def rMinus : Set N := {x | P.height x = 0 ∧ P.sign x ≤ 0}

/-- A competitor for `R₊` is the zero set, in the piece, of a function that on the edge has the
sign of the suture function: a surface with the sutures as boundary, without sphere components. -/
structure IsCompetitor (g : N → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g
  regular : ∀ x, 0 ≤ P.height x → g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0
  transverse : ∀ x, P.height x = 0 → g x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, g y)) x)
  zero_iff : ∀ x, P.height x = 0 → (g x = 0 ↔ P.sign x = 0)
  pos_iff : ∀ x, P.height x = 0 → (0 < g x ↔ 0 < P.sign x)
  not_sphere : ∀ x ∈ P.side ∩ g ⁻¹' {0},
    IsEmpty (connectedComponentIn (P.side ∩ g ⁻¹' {0}) x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- A taut piece: spheres in it bound balls, both parts of the edge have one Euler characteristic,
and no competitor has a greater one. -/
structure IsTaut : Prop where
  spheresBoundBalls : Chartwise.SpheresBoundBalls {x | 0 < P.height x}
  balanced : eulerCharacteristic P.rPlus = eulerCharacteristic P.rMinus
  chi_le : ∀ g, P.IsCompetitor g →
    eulerCharacteristic ↥(P.side ∩ g ⁻¹' {0}) ≤ eulerCharacteristic P.rPlus

end Piece

end Canon.Sutured

end

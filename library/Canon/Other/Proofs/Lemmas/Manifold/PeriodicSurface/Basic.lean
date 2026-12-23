import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.Basic

/-!
# Rotation discs of a periodic map of a surface

Near a point which is fixed by a power of a periodic, orientation-preserving diffeomorphism `f`
of a closed oriented surface, the least such power is a rotation in suitable coordinates. A
rotation disc is such a coordinate disc, small enough to be disjoint from its lower translates.
The quotient by `f` sees a disc wound `p` times about its centre by a rotation of order `p` as
a disc again, by the map `powTurn p`, which multiplies angles by `p` and keeps the radius.

## Main definitions

* `Canon.powTurn`: `z ↦ z ^ p / ‖z‖ ^ (p - 1)`;
* `Canon.IsRotationDisc`: a disc on which a power of `f` is a rotation;
* `Canon.RotationDiscs`: rotation discs about all points with a nontrivial stabiliser.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon

/-- Multiplication of the angle by `p`, keeping the radius. -/
def powTurn (p : ℕ) (z : ℂ) : ℂ :=
  z ^ p / ((‖z‖ : ℝ) : ℂ) ^ (p - 1)

variable {S : ClosedOrientedManifold 2}

/-- A disc in which the `k`-th power of `f` is the rotation by `r / p` of a turn, where `k * p` is
the order of `f`, disjoint from its translates by the lower powers. -/
structure IsRotationDisc (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier) (φ : ℂ → S.carrier)
    (p k : ℕ) (r : ℤ) : Prop where
  /-- The disc is positively oriented. -/
  isPositiveDiscChart : IsPositiveDiscChart S φ
  /-- The number of translates is positive. -/
  k_pos : 0 < k
  /-- The rotation has positive order. -/
  p_pos : 0 < p
  /-- The number of translates times the order of the rotation is the order of the map. -/
  mul_eq : k * p = orderOf (f.toEquiv : Equiv.Perm S.carrier)
  /-- The rotation has order exactly `p`. -/
  isCoprime : IsCoprime r (p : ℤ)
  /-- In the disc the power of `f` is a rotation. -/
  apply_eq : ∀ z, ((f.toEquiv : Equiv.Perm S.carrier) ^ k) (φ z) =
    φ (Complex.exp (2 * Real.pi * Complex.I * r / p) * z)
  /-- The disc is disjoint from its lower translates. -/
  disjoint : ∀ j, 0 < j → j < k →
    Disjoint (((f.toEquiv : Equiv.Perm S.carrier) ^ j) '' range φ) (range φ)

/-- Finitely many rotation discs with disjoint orbits, whose centres meet every orbit with fewer
points than the order of `f`. -/
structure RotationDiscs (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier) where
  /-- The number of discs. -/
  count : ℕ
  /-- The discs. -/
  disc : Fin count → ℂ → S.carrier
  /-- The orders of the rotations. -/
  p : Fin count → ℕ
  /-- The numbers of translates. -/
  k : Fin count → ℕ
  /-- The angles of the rotations, as multiples of `1 / p` of a turn. -/
  r : Fin count → ℤ
  two_le : ∀ i, 2 ≤ p i
  isRotationDisc : ∀ i, IsRotationDisc f (disc i) (p i) (k i) (r i)
  disjoint : Pairwise fun i l => ∀ j : ℕ,
    Disjoint (((f.toEquiv : Equiv.Perm S.carrier) ^ j) '' range (disc i)) (range (disc l))
  exists_eq : ∀ x j, 0 < j → j < orderOf (f.toEquiv : Equiv.Perm S.carrier) →
    ((f.toEquiv : Equiv.Perm S.carrier) ^ j) x = x →
      ∃ i, ∃ l : ℕ, ((f.toEquiv : Equiv.Perm S.carrier) ^ l) (disc i 0) = x

variable {f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier}

/-- The points of the orbits of the centres. -/
def RotationDiscs.centres (R : RotationDiscs f) : Set S.carrier :=
  ⋃ (i) (j : ℕ), {((f.toEquiv : Equiv.Perm S.carrier) ^ j) (R.disc i 0)}

theorem RotationDiscs.mem_centres {R : RotationDiscs f} {x : S.carrier} :
    x ∈ R.centres ↔
      ∃ i, ∃ j : ℕ, ((f.toEquiv : Equiv.Perm S.carrier) ^ j) (R.disc i 0) = x := by
  simp [RotationDiscs.centres, eq_comm]

end Canon

end

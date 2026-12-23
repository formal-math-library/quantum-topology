import Canon.Geometry.Hyperbolic.IsometryGroup
import Canon.Lemmas.Hyperbolic.IsometryClassification
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Minkowski

/-!
# The isometries of the two upper half-spaces

Hyperbolic 3-space is given by points of Euclidean space of positive height, with the group
`UpperHalfSpace.isometryGroup` of the bijections that keep the distance, and by pairs `(z, t)` of a
complex number and a height, on which `SL(2, ℂ)` acts by `Hyperbolic.moebius`. The coordinates
`UpperHalfSpace.toCoord` keep the distance and identify the two groups of isometries. So every
isometry of the first space is that of a matrix, or becomes so after a reflection.
-/

open scoped MatrixGroups

noncomputable section

namespace SharedLemmasB.HalfSpaceIsometries

open UpperHalfSpace (hyperbolicDist isometryGroup toCoord)

/-- The coordinates keep the hyperbolic distance. -/
theorem dist_toCoord (p q : UpperHalfSpace) :
    dist (toCoord p) (toCoord q) = hyperbolicDist p q := by
  change Hyperbolic.UpperHalfSpace.hyperbolicDist _ _ = _
  rw [Hyperbolic.UpperHalfSpace.hyperbolicDist, hyperbolicDist, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three, UpperHalfSpace.toCoord_z, UpperHalfSpace.toCoord_t,
    Complex.normSq_apply, sq]

/-- **The isometry groups of the two models are isomorphic**: a bijection that keeps the distance,
read in the coordinates. -/
def isometriesEquiv :
    isometryGroup ≃* (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) where
  toFun f := ⟨toCoord.toEquiv.permCongr f.1, Isometry.of_dist_eq fun a b => by
    obtain ⟨p, rfl⟩ := toCoord.surjective a
    obtain ⟨q, rfl⟩ := toCoord.surjective b
    simpa [Equiv.permCongr_apply, dist_toCoord] using f.2 p q⟩
  invFun g := ⟨toCoord.toEquiv.symm.permCongr g.toEquiv, fun p q => by
    rw [← dist_toCoord p q, ← g.dist_eq, ← dist_toCoord]
    simp [Equiv.permCongr_apply]⟩
  left_inv f := by ext; simp
  right_inv g := by ext; simp
  map_mul' f g := by ext; simp

/-- The isomorphism in coordinates. -/
theorem isometriesEquiv_apply (f : isometryGroup) (p : UpperHalfSpace) :
    isometriesEquiv f (toCoord p) = toCoord (f.1 p) := by
  change toCoord (f.1 (toCoord.symm (toCoord p))) = _
  rw [toCoord.symm_apply_apply]

/-- **Matrices give all isometries, up to a reflection.** -/
theorem exists_moebius (f : isometryGroup) : ∃ g : SL(2, ℂ),
    isometriesEquiv f = Hyperbolic.moebius g ∨
      isometriesEquiv f = Hyperbolic.moebius g * Hyperbolic.reflection :=
  Hyperbolic.exists_moebius_eq_or_eq_mul_reflection _

end SharedLemmasB.HalfSpaceIsometries

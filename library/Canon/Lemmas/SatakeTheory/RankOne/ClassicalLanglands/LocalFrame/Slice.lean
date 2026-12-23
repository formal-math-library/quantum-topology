import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Lift
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Frame

/-!
# Coordinate subspaces as slices

For coordinates `(x, y)` of an algebra `B` in characteristic zero the subspace `y = 0` is a slice
of the frame of the differential operators of `B`, with the frame of the differential operators of
`B/(y)` in the coordinates `x`; so Kashiwara's equivalence applies to `D(B/(y)/k)`-modules.
-/

noncomputable section

universe u

namespace SatakeTheory.RankOne.DerivedGeometry.CoordinateSystem

open _root_.DerivedGeometry

variable {k B : Type*} [CommRing k] [CommRing B] [Algebra k B] {ι κ : Type*}

/-- Coordinates with their index set renamed. -/
def reindex (c : CoordinateSystem k B ι) (e : ι ≃ κ) : CoordinateSystem k B κ where
  coord i := c.coord (e.symm i)
  basis := c.basis.reindex e
  basis_apply i := by rw [Module.Basis.reindex_apply, c.basis_apply]

end SatakeTheory.RankOne.DerivedGeometry.CoordinateSystem

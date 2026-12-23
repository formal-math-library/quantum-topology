import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Induced
import Canon.Lemmas.RingTheory.KrullDimensionMinimal
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.LocalFrame.Dimension
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.LocalFrame.Slice

/-!
# Modules supported on a coordinate subspace with connections as kernels

A module killed by powers of the coordinates vanishing on a smooth coordinate subspace whose
kernel is finite over the functions of the subspace has characteristic dimension at most the
number of coordinates.

## Main results

* `DerivedGeometry.CoordinateSystem.ringKrullDim_le`
-/

noncomputable section

universe u

namespace SatakeTheory.RankOne.DerivedGeometry.CoordinateSystem

open SatakeTheory.RankOne _root_.DerivedGeometry

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]

/-- A smooth algebra with `n` coordinates has dimension at most `n`. -/
theorem ringKrullDim_le [Algebra.Smooth k A] {n : ℕ} (c : CoordinateSystem k A (Fin n)) :
    ringKrullDim A ≤ n :=
  ringKrullDim_le_of_forall_minimalPrimes fun _ hq => (c.ringKrullDim_quotient_minimalPrime hq).le

end SatakeTheory.RankOne.DerivedGeometry.CoordinateSystem

/-
The principal nilpotent of a pinning over a based root datum.
-/
import Canon.ClassicalLanglands.Pinning.Principal

/-!
# The principal nilpotent over a based root datum

The principal nilpotent of a pinning is a sum over all characters. Over a based root datum it is
the finite sum of the pinning vectors of the base.

## Main results

* `SatakeTheory.principalNilpotent_eq_sum`.
-/

open HopfAlgebra RootPairing

universe w

namespace SatakeTheory

variable {k : Type w} [Field k] [CharZero k] [IsAlgClosed k] {H : Type w} [CommRing H]
  [HopfAlgebra k H] {X : Type w} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- The principal nilpotent is the sum of the pinning vectors over a base. -/
theorem principalNilpotent_eq_sum (P : Pinning k H X) {ι : Type*} {Y : Type w} [AddCommGroup Y]
    {R : RootDatum ι X Y} {b : R.Base} (hR : P.HasBasedRootDatum R b) :
    P.principalNilpotent = ∑ i : b.support, P.rootVector (R.root i) := by
  classical
  rw [Finset.sum_coe_sort b.support fun i => P.rootVector (R.root i),
    ← Finset.sum_image (f := P.rootVector) fun i _ j _ h => R.root.injective h]
  refine finsum_eq_sum_of_support_subset _ fun α hα => ?_
  obtain ⟨i, hi, h⟩ := hR.image_support.ge ((P.rootVector_ne_zero_iff α).1 hα)
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, hi, h⟩)

end SatakeTheory

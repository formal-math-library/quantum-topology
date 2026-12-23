import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ShiftClasses
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.TensorClasses

/-!
# The classes of shifted sheaves

A shift of a sheaf is its product with the shift of the structure sheaf of the point.

## Main definition and results

* `SatakeTheory.MainEquivalence.shiftClass`: the class of the shift of the structure sheaf of a point.
* `SatakeTheory.MainEquivalence.sheafClass_shift`: shifts are products with it.
* `SatakeTheory.MainEquivalence.shiftClass_add`: shifts compose.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

variable (k : Type u) [Field k] [CharZero k]

/-- The class of the shift of the structure sheaf of the point. -/
def shiftClass (n : ℤ) : SheafClasses (Prestack.point k) :=
  sheafClass ((CoarseFunctor.unitObject (Prestack.point k))⟦n⟧).as.as

variable {k} {Y Z : Prestack k}

/-- Inverse images of sheaves on the point do not depend on the map. -/
theorem pullbackClass_toPoint (f : Y ⟶ Z) (c : SheafClasses (Prestack.point k)) :
    pullbackClass f (pullbackClass (Prestack.toPoint Z) c) =
      pullbackClass (Prestack.toPoint Y) c := by
  rw [pullbackClass_pullbackClass, comp_toPoint]

/-- The class of the structure sheaf. -/
theorem sheafClass_unitObject : sheafClass (CoarseFunctor.unitObject Y).as.as = 1 :=
  sheafClass_structureSheaf Y

/-- **Shifts are products with the shifts of the structure sheaf.** -/
theorem sheafClass_shift (M : StableHomotopy (isStableCategory_qcoh Y)) (n : ℤ) :
    sheafClass (M⟦n⟧).as.as =
      sheafClass M.as.as * pullbackClass (Prestack.toPoint Y) (shiftClass k n) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨u, hu⟩ := exists_shift_iso_tensorClass k n
  have h {Y : Prestack k} (M : StableHomotopy (isStableCategory_qcoh Y)) :
      sheafClass (M⟦n⟧).as.as = sheafClass M.as.as * pullbackClass (Prestack.toPoint Y) u :=
    (sheafClass_eq_iff.2 ⟨(hu Y).some.app M⟩).trans (sheafClass_hoTensor _ M)
  rw [h, shiftClass, h, sheafClass_unitObject, one_mul, pullbackClass_toPoint]

/-- Shifts compose. -/
theorem shiftClass_add (a b : ℤ) : shiftClass k (a + b) = shiftClass k a * shiftClass k b := by
  let M := CoarseFunctor.unitObject (Prestack.point k)
  have h : pullbackClass (Prestack.toPoint _) (shiftClass k b) = shiftClass k b := by
    have h := sheafClass_shift M b
    rw [sheafClass_unitObject, one_mul] at h
    exact h.symm
  have i := (shiftFunctorAdd (StableHomotopy (isStableCategory_qcoh (Prestack.point k))) a b).app M
  exact (sheafClass_eq_iff.2 ⟨i⟩).trans
    ((sheafClass_shift (M⟦a⟧) b).trans (congrArg (shiftClass k a * ·) h))

end SatakeTheory.MainEquivalence

end

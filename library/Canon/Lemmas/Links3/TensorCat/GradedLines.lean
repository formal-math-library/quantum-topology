/-
Lines of different degrees are not isomorphic as graded vector spaces.
-/
import Canon.Lemmas.BraidedDualizability.FreeTest.Graded

/-!
# Graded lines

* `Published3.TensorCat.eq_of_gradedUnitAt_iso`: isomorphic graded lines have the same degree.
-/

universe u

namespace Published3.TensorCat

open CategoryTheory Limits GradedObject BraidedDualizability.FreeTest

variable {k : Type u} [Field k] {W : Type u} [DecidableEq W]

/-- Isomorphic graded lines have the same degree. -/
theorem eq_of_gradedUnitAt_iso {v w : W} (e : gradedUnitAt k W v ≅ gradedUnitAt k W w) : v = w := by
  by_contra h
  let i : gradedUnitAt k W v v ≅ gradedUnitAt k W w v := (GradedObject.eval v).mapIso e
  have h₁ : Subsingleton (gradedUnitAt k W w v) :=
    ModuleCat.subsingleton_of_isZero
      ((isZero_zero _).of_iso (IsInitial.uniqueUpToIso
        (isInitialSingleObjApply w (ModuleCat.of k k) v h) (isZero_zero _).isInitial))
  have h₂ : Subsingleton k :=
    ((singleObjApplyIso v (ModuleCat.of k k)).symm ≪≫ i).toLinearEquiv.toEquiv.subsingleton
  exact not_subsingleton k h₂

end Published3.TensorCat

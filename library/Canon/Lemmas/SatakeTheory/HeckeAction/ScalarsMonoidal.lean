import Canon.InfinityCat.CommutativeModule
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ScalarFibration
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SplitPositions

/-!
# Scalars form a symmetric monoidal infinity-category

The scalars over a tuple are the families of those over its members.

See more: Lurie, *Higher algebra*, Definition 2.0.0.7.

## Main results

* `SatakeTheory.isSymmetricMonoidal_scalarFamily`
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement LanglandsSpectral LanglandsTheory DerivedGeometry

namespace SatakeTheory

/-- **Scalars form a symmetric monoidal infinity-category.** -/
theorem isSymmetricMonoidal_scalarFamily (k : Type u) [Field k] [CharZero k] :
    IsSymmetricMonoidal (scalarFamily.proj k) where
  isCoCartesianFibration := isCoCartesianFibration_scalarFamily k
  segal n := by
    have := quasicategory_dgAlgebra k
    have hm := isCoCartesianFamily_moduleFamilyProj k
    exact splitsFibre_family (π := 𝟭 FinPtd.{u + 1}) (X := FinPtd.of n) (Y := fun _ => FinPtd.of 1)
      (f := FinPtd.rho n) (r := id) Function.bijective_id
      (fun i => ⟨rfl, fun {a s} =>
        ⟨fun h => by_contra fun h' => (by cases (if_neg h').symm.trans h),
          fun h => (if_pos h).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))⟩⟩)
      leftFibrations_scalarPairs (fun i => liftsBackwardsAlong_scalars k _) hm.1
      (hasPartitionExtensions_of_isCoCartesianFamily hm) (isCoCartesianFibration_scalarFamily k)

end SatakeTheory

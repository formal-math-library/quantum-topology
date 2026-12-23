import Canon.Lemmas.DerivedGeometry.SmoothCrystals.CharacteristicActions

/-!
# The map from a module over the operators to its inverse image

A module over the differential operators maps to its inverse image.  The map is compatible with
functions and fields, and its image generates over functions.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.unitMap`: the map, for a module isomorphic to the inverse image.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace DerivedGeometry.SmoothCrystals

attribute [local instance] functionsModule

variable {k R S : Type u} [Field k] [CommRing R] [CommRing S] [Algebra k R]
  [Algebra k S] [Algebra R S] [IsScalarTower k R S] [Algebra.Smooth k R]
  {M : ModuleCat.{u} (differentialOperators k R)} {N : ModuleCat.{u} (differentialOperators k S)}
  (v : (inverseImage k R S).obj M ≅ N)

/-- The map from a module to a module that is isomorphic to its inverse image. -/
def unitMap : M →+ N := v.hom.hom.toAddMonoidHom.comp (inverseImageUnit S M)

/-- It is compatible with functions. -/
theorem unitMap_mulOperator_smul (r : R) (x : M) :
    unitMap v ((mulOperator r : differentialOperators k R) • x) =
      (mulOperator (algebraMap R S r) : differentialOperators k S) • unitMap v x := by
  have hu : inverseImageUnit S M ((mulOperator r : differentialOperators k R) • x) =
      (mulOperator (algebraMap R S r) : differentialOperators k S) • inverseImageUnit S M x :=
    Eq.trans (TensorProduct.tmul_smul r (1 : S) x) <| Eq.trans
      (algebraMap_smul S r ((1 : S) ⊗ₜ[R] x)).symm
      (inducedAction_mulOperator M (mulOperator_smul M) _ ((1 : S) ⊗ₜ[R] x)).symm
  exact (congrArg v.hom.hom hu).trans (v.hom.hom.map_smul _ _)

/-- Fields act through the Jacobian. -/
theorem derivOperator_smul_unitMap {n m : ℕ} (c : CoordinateSystem k R (Fin n))
    (e : CoordinateSystem k S (Fin m)) (j : Fin m) (x : M) :
    e.derivOperator j • unitMap v x =
      ∑ l, (mulOperator (e.deriv j (algebraMap R S (c.coord l))) : differentialOperators k S) •
        unitMap v (c.derivOperator l • x) := by
  refine (v.hom.hom.map_smul (e.derivOperator j) (inverseImageUnit S M x)).symm.trans
    ((congrArg v.hom.hom (derivOperator_smul_inverseImageUnit c e M j x)).trans ?_)
  exact (map_sum v.hom.hom _ _).trans (Finset.sum_congr rfl fun l _ => v.hom.hom.map_smul _ _)

/-- Its image generates over functions. -/
theorem span_range_unitMap {P : AddSubgroup N} (hP : ∀ (a : S) x, x ∈ P →
    (mulOperator a : differentialOperators k S) • x ∈ P) (h : ∀ x, unitMap v x ∈ P) : P = ⊤ := by
  have key (z : S ⊗[R] M) : v.hom.hom ((inverseImageFunctions M).symm z) ∈ P := by
    induction z with
    | zero => simp
    | add z z' hz hz' =>
      rw [map_add, map_add]
      exact add_mem hz hz'
    | tmul a x =>
      have h1 : (inverseImageFunctions M).symm (a ⊗ₜ[R] x) =
          (mulOperator a : differentialOperators k S) • inverseImageUnit S M x := by
        refine Eq.trans ?_ (inducedAction_mulOperator M (mulOperator_smul M) _
          ((1 : S) ⊗ₜ[R] x)).symm
        rw [smul_tmul', smul_eq_mul, mul_one]
        rfl
      rw [h1, map_smul]
      exact hP a _ (h x)
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨y, rfl⟩ := v.toLinearEquiv.surjective y
  obtain ⟨z, rfl⟩ := (inverseImageFunctions M).symm.surjective y
  exact key z

end DerivedGeometry.SmoothCrystals

end

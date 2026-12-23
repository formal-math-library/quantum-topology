/-
The semilinear change of coefficients of the skein algebra of a surface is multiplicative.
-/
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.ModuleCoeffChange

/-!
# The change of coefficients of a skein algebra is a homomorphism of rings

For an oriented surface `F`, the change of coefficients of the skein module of the thickened
surface along a ring homomorphism `f : R → R'` with `f A = A'`
(`Skein.SkeinModule.coeffChange`) sends the class of a framed link to the class of the same
framed link.  The product of two classes is the class of the stack of the two links over either
ring, so the change of coefficients respects the stacking product and the unit.

## Main statements

* `Skein.SkeinAlgebra.coeffChange_mul`, `Skein.SkeinAlgebra.coeffChange_one`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : Manifold.Orientation I F) {R : Type*} [CommRing R] {R' : Type*} [CommRing R']
  {A : Rˣ} {A' : R'ˣ}

/-- The change of coefficients of the skein algebra of a surface respects the stacking
product. -/
theorem coeffChange_mul [T2Space F] (f : R →+* R') (hA : f (A : R) = (A' : R'))
    (x y : SkeinAlgebra o R A) :
    SkeinModule.coeffChange (thickenedOrientation o) f hA (x * y) =
      SkeinModule.coeffChange (thickenedOrientation o) f hA x *
        SkeinModule.coeffChange (thickenedOrientation o) f hA y := by
  induction x using SkeinModule.induction_on with
  | hmk L₁ =>
    induction y using SkeinModule.induction_on with
    | hmk L₂ =>
      rw [mk_mul_mk, SkeinModule.coeffChange_mk, SkeinModule.coeffChange_mk,
        SkeinModule.coeffChange_mk, mk_mul_mk]
    | hadd y₁ y₂ h₁ h₂ => rw [mul_add, map_add, map_add, mul_add, h₁, h₂]
    | hsmul r y h => rw [mul_smul_comm, map_smulₛₗ, map_smulₛₗ, mul_smul_comm, h]
  | hadd x₁ x₂ h₁ h₂ => rw [add_mul, map_add, map_add, add_mul, h₁, h₂]
  | hsmul r x h => rw [smul_mul_assoc, map_smulₛₗ, map_smulₛₗ, smul_mul_assoc, h]

/-- The change of coefficients of the skein algebra of a surface sends the unit to the unit. -/
theorem coeffChange_one [T2Space F] (f : R →+* R') (hA : f (A : R) = (A' : R')) :
    SkeinModule.coeffChange (thickenedOrientation o) f hA (1 : SkeinAlgebra o R A) = 1 := by
  rw [one_def, SkeinModule.coeffChange_mk, one_def]

end Skein.SkeinAlgebra

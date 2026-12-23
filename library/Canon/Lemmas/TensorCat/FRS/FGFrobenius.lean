import Canon.CategoryTheory.Monoidal.Frobenius
import Canon.Lemmas.Frobenius.Examples
import Canon.Lemmas.Frobenius.ModuleCatObject
import Canon.Lemmas.Frobenius.TensorSquare
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Frobenius objects of finite-dimensional vector spaces

* `FGModuleCat.frobeniusObj`: a finite-dimensional Frobenius algebra as a Frobenius object, with
  the matrices, the dual numbers and weighted functions as examples.
-/

universe u

open CategoryTheory MonoidalCategory Frobenius

namespace FGModuleCat

variable (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A] [Module.Finite k A]
  [Coalgebra k A]

/-- A finite-dimensional Frobenius algebra as a Frobenius object of the category of
finite-dimensional vector spaces. -/
noncomputable abbrev frobeniusObj [FrobeniusAlgebra k A] : FrobeniusObj (FGModuleCat.of k A) where
  one := ObjectProperty.homMk (ModuleCat.monObjOfAlgebra k A).one
  mul := ObjectProperty.homMk (ModuleCat.monObjOfAlgebra k A).mul
  one_mul := ObjectProperty.hom_ext _ (ModuleCat.monObjOfAlgebra k A).one_mul
  mul_one := ObjectProperty.hom_ext _ (ModuleCat.monObjOfAlgebra k A).mul_one
  mul_assoc := ObjectProperty.hom_ext _ (ModuleCat.monObjOfAlgebra k A).mul_assoc
  counit := ObjectProperty.homMk (ModuleCat.comonObjOfCoalgebra k A).counit
  comul := ObjectProperty.homMk (ModuleCat.comonObjOfCoalgebra k A).comul
  counit_comul := ObjectProperty.hom_ext _ (ModuleCat.comonObjOfCoalgebra k A).counit_comul
  comul_counit := ObjectProperty.hom_ext _ (ModuleCat.comonObjOfCoalgebra k A).comul_counit
  comul_assoc := ObjectProperty.hom_ext _ (ModuleCat.comonObjOfCoalgebra k A).comul_assoc
  mul_comul := ObjectProperty.hom_ext _ ModuleCat.mul_comul_of_frobeniusAlgebra
  mul_comul' := ObjectProperty.hom_ext _ ModuleCat.mul_comul'_of_frobeniusAlgebra

/-- The functions on `Fin n` with a weighted sum as counit. -/
noncomputable abbrev weightedFrobenius (k : Type) [Field k] {n : ℕ} (w : Fin n → kˣ) :
    FrobeniusObj (FGModuleCat.of k (Fin n → k)) :=
  letI := weightedCoalgebra k w
  haveI : FrobeniusAlgebra k (Fin n → k) := FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  frobeniusObj k (Fin n → k)

/-- The rational `2 × 2` matrices with the trace as counit. -/
noncomputable abbrev matrixFrobenius :
    FrobeniusObj (FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :=
  letI := matrixCoalgebra ℚ (Fin 2)
  haveI : FrobeniusAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
    FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  frobeniusObj ℚ (Matrix (Fin 2) (Fin 2) ℚ)

/-- The rational `2 × 2` matrices with the trace twisted by a shear as counit. -/
noncomputable abbrev shearFrobenius :
    FrobeniusObj (FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :=
  letI := twistedMatrixCoalgebra ℚ (Fin 2) (MatrixWitness.shear ℚ)
  haveI : FrobeniusAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
    FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  frobeniusObj ℚ (Matrix (Fin 2) (Fin 2) ℚ)

instance finite_dualNumber_rat : Module.Finite ℚ (DualNumber ℚ) :=
  DualNumberWitness.finite_dualNumber

/-- The rational dual numbers with the coefficient of the nilpotent as counit. -/
noncomputable abbrev dualNumberFrobenius : FrobeniusObj (FGModuleCat.of ℚ (DualNumber ℚ)) :=
  letI := dualNumberCoalgebra ℚ
  haveI : FrobeniusAlgebra ℚ (DualNumber ℚ) := FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  frobeniusObj ℚ (DualNumber ℚ)

end FGModuleCat

import Canon.StatementNotions.WebsterWilliamson.Coefficients
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.ObjectProperty.Shift
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Extension of scalars to the algebraic closure of the `ℓ`-adic numbers

The algebraic closure of the `ℓ`-adic numbers is algebraic over the ring of integers of every
extension in it. The shifts of a linear category are linear on full subcategories.
-/

open CategoryTheory

namespace WebsterWilliamson

section

variable {ℓ : ℕ} [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))

instance : FaithfulSMul (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) :=
  (faithfulSMul_iff_algebraMap_injective ..).2
    ((algebraMap E (AlgebraicClosure ℚ_[ℓ])).injective.comp Subtype.val_injective)

instance : Algebra.IsAlgebraic (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) :=
  have : Algebra.IsAlgebraic ℤ_[ℓ] (AlgebraicClosure ℚ_[ℓ]) :=
    (IsFractionRing.comap_isAlgebraic_iff (K := ℚ_[ℓ])).2 inferInstance
  .extendScalars (R := ℤ_[ℓ]) (.of_comp (f := algebraMap (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]))
    ((algebraMap ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])).injective.comp Subtype.val_injective))

end

theorem flat_algebraicClosure {ℓ : ℕ} [Fact ℓ.Prime]
    {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E] :
    Module.Flat (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) := by
  have h : Function.Injective (algebraMap (IntegerRing E) (AlgebraicClosure ℚ_[ℓ])) :=
    Subtype.val_injective.comp Subtype.val_injective
  have := (Module.isTorsionFree_iff_algebraMap_injective (R := IntegerRing E)
    (A := AlgebraicClosure ℚ_[ℓ])).2 h
  infer_instance

variable {R C M : Type*} [Semiring R] [Category* C] [Preadditive C] [Linear R C] [AddGroup M]
  [HasShift C M] [∀ n : M, (shiftFunctor C n).Additive] [∀ n : M, (shiftFunctor C n).Linear R]

instance (P : ObjectProperty C) [P.IsStableUnderShift M] (n : M) :
    (shiftFunctor P.FullSubcategory n).Linear R where
  map_smul f r := P.ι.map_injective ((cancel_mono ((P.ι.commShiftIso n).hom.app _)).1 (by
    rw [P.ι.commShiftIso_hom_naturality, P.ι.map_smul, Functor.map_smul, P.ι.map_smul,
      Linear.smul_comp, P.ι.commShiftIso_hom_naturality, Linear.comp_smul]))

end WebsterWilliamson

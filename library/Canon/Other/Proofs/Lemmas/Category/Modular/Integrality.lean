import Canon.Other.Proofs.Lemmas.Category.Modular.Characters
import Canon.Other.Proofs.Lemmas.Category.Fusion.GlobalDimPositive
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Integrality and non-vanishing of the dimension

The dimension of a pre-modular category is an algebraic integer and, when the S-matrix is
invertible, so are its quotients by the squared dimensions of the simple objects. In characteristic
zero the dimension of a pre-modular category is nonzero, as a case of
`globalDim_ne_zero_of_charZero`.
-/

open CategoryTheory MonoidalCategory Matrix

namespace Canon

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C] [Finite (SimpleClass C)]

/-- The dimension of a pre-modular category is an algebraic integer. -/
theorem isIntegral_sphericalDim : IsIntegral ℤ (sphericalDim k C) := by
  rw [sphericalDim_eq_globalDim, globalDim_eq_sum_qdim_sq]
  exact IsIntegral.sum _ fun s _ => (isIntegral_qdim s).pow 2

/-- The dimension of a pre-modular category is algebraic. -/
theorem isAlgebraic_sphericalDim [CharZero k] : IsAlgebraic ℚ (sphericalDim k C) :=
  (isIntegral_sphericalDim.tower_top (A := ℚ)).isAlgebraic

/-- The fusion rules applied to the vector of dimensions, summed over the right factor. -/
theorem sum_multiplicity_mul_qdim (X W : SimpleClass C) :
    ∑ Z : SimpleClass C, (multiplicity k (X.rep ⊗ Z.rep) W : k) * qdim k Z.rep =
      qdim k X.rep * qdim k W.rep := by
  calc _ = ∑ Z : SimpleClass C,
        (multiplicity k ((GrothendieckRing.dualClass k X).rep ⊗ W.rep) Z : k) * qdim k Z.rep :=
        Finset.sum_congr rfl fun Z _ => by rw [multiplicity_dualClass_tensor]
    _ = _ := by rw [← qdim_mul_eq_sum, qdim_dualClass]

/-- In characteristic zero the dimension of a pre-modular category is nonzero. -/
theorem sphericalDim_ne_zero [CharZero k] : sphericalDim k C ≠ 0 := by
  rw [sphericalDim_eq_globalDim]
  exact globalDim_ne_zero_of_charZero k

/-- In characteristic zero the dimension of a pre-modular category can serve as a denominator. -/
instance neZero_sphericalDim [CharZero k] : NeZero (sphericalDim k C) :=
  ⟨sphericalDim_ne_zero⟩

end Canon

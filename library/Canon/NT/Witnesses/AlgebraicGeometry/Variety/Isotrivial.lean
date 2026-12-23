import Canon.AlgebraicGeometry.Variety.Isotrivial
import Mathlib.FieldTheory.RatFunc.IntermediateField

open Polynomial

namespace NT.Witnesses.AlgebraicGeometry.Variety.Isotrivial

/-- The rational function field `k(t)`, the function field of the affine line `𝔸¹_k`, is a
function field with field of constants `k` (Poonen, Rational points on varieties, §9.5,
Definition 9.5.6, with `V = 𝔸¹_k`). -/
theorem isFunctionFieldWithConstants_ratFunc (k : Type*) [Field k] :
    Algebra.IsFunctionFieldWithConstants k (RatFunc k) where
  toEssFiniteType := by
    have : Algebra.EssFiniteType k[X] (RatFunc k) :=
      Algebra.EssFiniteType.of_isLocalization (RatFunc k) (nonZeroDivisors k[X])
    exact Algebra.EssFiniteType.comp k k[X] (RatFunc k)
  algebraicClosure_eq_bot := by
    refine eq_bot_iff.2 fun f hf => ?_
    rw [mem_algebraicClosure_iff] at hf
    by_contra hne
    refine RatFunc.transcendental_of_ne_C f ?_ hf
    rintro ⟨c, rfl⟩
    exact hne (IntermediateField.mem_bot.2 ⟨c, by rw [RatFunc.algebraMap_eq_C]⟩)

/-- The rational function field `ℚ(t)`, the function field of the affine line `𝔸¹_ℚ`, is a
function field with field of constants `ℚ` (Poonen, Rational points on varieties, §9.5,
Definition 9.5.6, with `k = ℚ`, `V = 𝔸¹_ℚ`). -/
theorem isFunctionFieldWithConstants_rat_ratFunc :
    Algebra.IsFunctionFieldWithConstants ℚ (RatFunc ℚ) := by
  convert isFunctionFieldWithConstants_ratFunc ℚ
  exact Subsingleton.elim _ _

end NT.Witnesses.AlgebraicGeometry.Variety.Isotrivial

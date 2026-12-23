/-
The parameters of the field of rational functions for Turaev's theorem.
-/
import Canon.Lemmas.SkeinStructure.Parameters
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# Transcendence of the two indeterminates

In a field of fractions of `ℚ[X₀, X₁]` the element `X₀` is transcendental, and `X₁` is
transcendental over a subfield which contains `X₀`: the hypotheses under which the symmetric
functions embed in the skein of the annulus.

## Main results

* `SkeinStructure.exists_subfield_transcendental_parameters`: both statements.
-/

noncomputable section

namespace SkeinStructure

open MvPolynomial

variable {K : Type*} [Field K] [Algebra (MvPolynomial (Fin 2) ℚ) K]
  [IsFractionRing (MvPolynomial (Fin 2) ℚ) K] {s v : Kˣ}
  (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (X 0))
  (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (X 1))
include hs hv

/-- The first indeterminate is transcendental and lies in a subfield over which the second is
transcendental. -/
theorem exists_subfield_transcendental_parameters :
    Transcendental ℤ (s : K) ∧ ∃ k : Subfield K, (s : K) ∈ k ∧ Transcendental k (v : K) := by
  have := charZero_of_algebra_mvPolynomial K
  have hp : AlgebraicIndependent ℚ fun i : Fin 2 => algebraMap (MvPolynomial (Fin 2) ℚ) K (X i) :=
    (algebraicIndependent_X (Fin 2) ℚ).map'
      (f := RingHom.toRatAlgHom (algebraMap (MvPolynomial (Fin 2) ℚ) K))
      (IsFractionRing.injective _ _)
  have hzero : Transcendental ℤ (s : K) := by
    rw [hs]
    exact (hp.restrictScalars (R := ℤ) Int.cast_injective).transcendental 0
  refine ⟨hzero, (IntermediateField.adjoin ℚ
    ((fun i => algebraMap (MvPolynomial (Fin 2) ℚ) K (X i)) '' {0})).toSubfield, ?_, ?_⟩
  · rw [hs]
    exact IntermediateField.subset_adjoin ℚ _ ⟨0, rfl, rfl⟩
  · rw [hv]
    exact IntermediateField.transcendental_adjoin_iff.2
      (hp.transcendental_adjoin (s := {0}) (i := 1) (by decide))

end SkeinStructure

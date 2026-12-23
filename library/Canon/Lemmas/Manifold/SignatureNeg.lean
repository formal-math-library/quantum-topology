/-
The signature of a manifold with the opposite orientation.
-/
import Canon.Lemmas.Manifold.FundamentalCycleNeg
import Canon.Lemmas.Manifold.SignaturePointValue

/-!
# Reversing the orientation

The signature changes sign with the orientation.

## Main results

* `Manifold.IsSignature.neg_orientation`
-/

open scoped Manifold
open Module AlgebraicTopology

namespace Manifold

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {W : Type u} [TopologicalSpace W] [ChartedSpace H W] [IsManifold J 1 W] {o : Orientation J W}

/-- The opposite orientation has the opposite signature. -/
theorem IsSignature.neg_orientation {k : ℕ} {s : ℤ} (h : IsSignature k o s) :
    IsSignature k (-o) (-s) := by
  obtain ⟨z, Q, hz, hQ, rfl⟩ := isSignature_iff_exists_sigPos_sub_sigNeg.1 h
  exact isSignature_iff_exists_sigPos_sub_sigNeg.2 ⟨-z, -Q, hz.neg_orientation,
    fun φ => by rw [neg_apply, hQ, map_neg], by rw [sigPos_neg, sigNeg_neg, neg_sub]⟩

end Manifold

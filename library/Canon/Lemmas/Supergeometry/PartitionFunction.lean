/-
The partition function of a Euclidean field theory of dimension 0|1.
-/
import Canon.Lemmas.Supergeometry.OddTangentForms
import Canon.Lemmas.Supergeometry.UniversalOddPathEquivalence

/-!
# Partition functions

A Euclidean field theory of dimension `0|1` over a manifold has exactly one partition function, and
this is a closed form of the parity of its degree.

## Main results

* `Supermanifold.EuclideanFieldTheory.existsUnique_hasValue`: the partition function.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace Supermanifold.EuclideanFieldTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X] {n : ℤ}

/-- **A field theory has exactly one partition function**, the form of its value on any universal
family, and it is closed and of the parity of the degree. -/
theorem existsUnique_hasValue (Φ : EuclideanFieldTheory n I X) :
    ∃! η, Φ.HasValue η ∧ η ∈ closedFormsOfParity I X n := by
  obtain ⟨U⟩ := OddTangent.nonempty_universalOddPath I X
  refine ⟨_, ⟨Φ.hasValue_of_universal U, ?_⟩, fun η h => (h.1 U).symm⟩
  exact (U.isTwistInvariant_iff (OddTangent.nonempty_universalOddPath (I.prod 𝓘(ℝ)) (X × ℝ)) _).1
    (Φ.isTwistInvariant_value U)

end Supermanifold.EuclideanFieldTheory

end

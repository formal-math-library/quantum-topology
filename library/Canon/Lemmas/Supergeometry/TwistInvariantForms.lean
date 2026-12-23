/-
Twist-invariant functions as closed forms.
-/
import Canon.Lemmas.Supergeometry.OddTangentForms
import Canon.Lemmas.Supergeometry.UniversalOddPathInvariance

/-!
# Twist-invariant functions are closed forms

* `Supermanifold.UniversalOddPath.isTwistInvariant_iff_mem_closedFormsOfParity`
-/

universe u

open scoped Manifold ContDiff

namespace Supermanifold.UniversalOddPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]

/-- **Over every manifold, the functions on the universal base that the isometries multiply by the
degree `n` twist are the closed forms whose degrees have the parity of `n`.** -/
theorem isTwistInvariant_iff_mem_closedFormsOfParity (U : UniversalOddPath I X) (n : ℤ)
    (a : U.base.functions ⊤) :
    U.IsTwistInvariant n a ↔ (U.forms a).1 ∈ closedFormsOfParity I X n :=
  U.isTwistInvariant_iff (OddTangent.nonempty_universalOddPath _ _) a

end Supermanifold.UniversalOddPath

/-
The empty `P`-link of a generalized marked surface, and the tangles with no points.
-/
import Canon.Lemmas.Skein.MullerAlgebra
import Canon.Lemmas.Skein.TangleEnds
import Canon.Lemmas.Topology.RestrictEmbedding
import Canon.Skein.GeneralizedMarkedSurfacePLink

/-!
# The empty `P`-link

The map of the empty one-dimensional manifold into a surface is a `P`-link of every generalized
marked surface on it, and a tangle with no points is the empty tangle, whose class is the unit
of the skein algebra of a marked surface.

## Main statements

* `Skein.PointedSurface.isPLink_empty`: the empty `P`-link.
* `Skein.MullerSkein.mk_eq_one_of_fst_eq_empty`: the class of a tangle with no points is `1`.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

section PLink

attribute [local instance] ChartedSpace.empty

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

/-- The map of the empty manifold is a `P`-link of every generalized marked surface: the empty
`P`-link. -/
theorem PointedSurface.isPLink_empty (S : PointedSurface F) :
    S.IsPLink (𝓡 1) (fun e : Empty => (e.elim : F)) :=
  ⟨by simp, fun e => e.elim, fun e => e.elim,
    Topology.isEmbedding_restrict_of_injOn continuous_of_discreteTopology (fun e => e.elim)
      fun e => e.elim, fun e => e.elim, fun e => e.elim⟩

end PLink

namespace MullerSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S) (R : Type*) [CommRing R] (q : Rˣ)

/-- A tangle with no points is the empty tangle, and its class is the unit of the skein algebra
of the marked surface. -/
theorem mk_eq_one_of_fst_eq_empty {T : StatedTangle I P Unit} (h : T.1.1 = ∅) :
    mk o P R q T = 1 := by
  rw [one_def, StatedTangle.ext_of_fst_eq (T' := StatedTangle.empty I P Unit) h]

end MullerSkein

end Skein

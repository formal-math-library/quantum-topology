import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Tangent maps of maps that agree near a point

Stated for arbitrary maps, so that a use with explicit maps does not have to compare their values
when the types of the two tangent vectors are checked.
-/

open Filter
open scoped Manifold Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {A : Type*} [TopologicalSpace A] [ChartedSpace H A]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {B : Type*} [TopologicalSpace B] [ChartedSpace H' B]

/-- Maps that agree near the base point of a tangent vector carry it to one vector. -/
theorem tangentMap_eq_of_eventuallyEq {f g : A → B} {v : TangentBundle I A}
    (h : f =ᶠ[𝓝 v.proj] g) : tangentMap I J f v = tangentMap I J g v := by
  refine Bundle.TotalSpace.ext h.self_of_nhds (heq_of_eq ?_)
  exact congrArg (fun L : E →L[ℝ] E' => L v.2) h.mfderiv_eq

end Canon

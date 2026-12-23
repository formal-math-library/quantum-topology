/-
The interior of a surface diffeomorphic to the complement of a set of points in another surface.
-/
import Canon.Lemmas.Surface.BoundaryCount
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The interior of a punctured surface

Let `K` be a surface with boundary and `P` a closed set of points of `K`, and let a surface `S`
be diffeomorphic to the open subset `K ∖ P` of `K`.  Then the interior of `S` is the interior of
`K` with the points of `P` removed.  The interior points of a surface are its planar points, so
that this is a statement on the topology of the surfaces alone.

## Main statements

* `Surface.isInteriorPoint_homeomorph_iff`: a homeomorphism of manifolds modelled on spaces of
  dimension two preserves interior points.
* `Surface.interiorHomeomorphOfOpens`: a homeomorphism of `S` onto an open subset `U` of `K`
  restricts to a homeomorphism of the interior of `S` onto the part of the interior of `K` that
  lies in `U`.
* `Surface.nonempty_homeomorph_interior_of_diffeomorph_opens`: the statement above.
-/

open scoped Manifold ContDiff
open Set

universe u v

namespace Surface

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (I' : ModelWithCorners ℝ E' H') {K : Type*} [TopologicalSpace K] [ChartedSpace H' K]

/-- A homeomorphism between manifolds with boundary modelled on spaces of dimension two
preserves and reflects interior points. -/
theorem isInteriorPoint_homeomorph_iff (hE : Module.finrank ℝ E = 2)
    (hE' : Module.finrank ℝ E' = 2) (e : S ≃ₜ K) {x : S} :
    I'.IsInteriorPoint (e x) ↔ I.IsInteriorPoint x := by
  rw [← isPlanarAt_iff_isInteriorPoint I hE, ← isPlanarAt_iff_isInteriorPoint I' hE',
    isPlanarAt_homeomorph_iff]

/-- Under a homeomorphism of a manifold `S` onto an open subset `U` of a manifold `K`, both
modelled on spaces of dimension two, a point of `S` is an interior point exactly when its
image is an interior point of `K`. -/
theorem isInteriorPoint_homeomorph_opens_iff (hE : Module.finrank ℝ E = 2)
    (hE' : Module.finrank ℝ E' = 2) {U : TopologicalSpace.Opens K} (e : S ≃ₜ U) {x : S} :
    I'.IsInteriorPoint (e x : K) ↔ I.IsInteriorPoint x := by
  rw [← I'.isInteriorPoint_iff_isInteriorPoint_val, isInteriorPoint_homeomorph_iff I I' hE hE']

/-- A homeomorphism of a manifold `S` onto an open subset `U` of a manifold `K`, both modelled
on spaces of dimension two, restricts to a homeomorphism of the interior of `S` onto the set of
interior points of `K` that lie in `U`. -/
def interiorHomeomorphOfOpens (hE : Module.finrank ℝ E = 2) (hE' : Module.finrank ℝ E' = 2)
    {U : TopologicalSpace.Opens K} (e : S ≃ₜ U) : I.interior S ≃ₜ ↥(I'.interior K ∩ U) where
  toFun x := ⟨(e x : K),
    ⟨(isInteriorPoint_homeomorph_opens_iff I I' hE hE' e).2 x.2, (e x).2⟩⟩
  invFun y := ⟨e.symm ⟨y, y.2.2⟩,
    (isInteriorPoint_homeomorph_opens_iff I I' hE hE' e).1 <| by
      rw [e.apply_symm_apply]
      exact y.2.1⟩
  left_inv x := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)
  continuous_toFun :=
    (continuous_subtype_val.comp (e.continuous.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _

end Model

/-- **The interior of a punctured surface.**  Let `K` be a surface with boundary, `P` a set of
points of `K` whose complement is an open subset `U`, and `S` a surface diffeomorphic to `U`.
Then the interior of `S` is homeomorphic to the interior of `K` with the points of `P`
removed. -/
theorem nonempty_homeomorph_interior_of_diffeomorph_opens
    {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    {K : Type v} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 2) K]
    {P : Set K} {U : TopologicalSpace.Opens K}
    (e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ U) (hU : (U : Set K) = Pᶜ) :
    Nonempty ((𝓡∂ 2).interior S ≃ₜ ↥((𝓡∂ 2).interior K \ P)) := by
  have h2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  refine ⟨(interiorHomeomorphOfOpens (𝓡∂ 2) (𝓡∂ 2) h2 h2 e.toHomeomorph).trans
    (Homeomorph.setCongr ?_)⟩
  rw [hU, sdiff_eq]

end Surface

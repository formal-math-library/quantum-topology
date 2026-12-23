/-
Orientability is not affected by a linear change of the model space.
-/
import Canon.Lemmas.Manifold.Orientation.Sign
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Orientability over a linearly changed model

Composing the model of a manifold with a linear equivalence conjugates every change of
coordinates of the tangent bundle, so it keeps the signs of their determinants.

## Main results

* `Manifold.det_tangentCoordChange_transContinuousLinearEquiv`: the determinants are the same.
* `Manifold.IsOrientableB.transContinuousLinearEquiv`: the manifold stays orientable.
-/

open Set Module
open scoped Manifold Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A linear change of the model space does not change the Jacobian determinants. -/
theorem det_tangentCoordChange_transContinuousLinearEquiv (L : E ≃L[ℝ] E') {x y z : M}
    (hx : z ∈ (extChartAt I x).source) (hy : z ∈ (extChartAt I y).source) :
    (tangentCoordChange (I.transContinuousLinearEquiv L) x y z).det =
      (tangentCoordChange I x y z).det := by
  have hI := hasFDerivWithinAt_tangentCoordChange (I := I) ⟨hx, hy⟩
  have hJ := hasFDerivWithinAt_tangentCoordChange (I := I.transContinuousLinearEquiv L) (x := x)
    (y := y) (z := z) ⟨by simpa using hx, by simpa using hy⟩
  rw [ModelWithCorners.coe_extChartAt_transContinuousLinearEquiv,
    ModelWithCorners.coe_extChartAt_transContinuousLinearEquiv,
    ModelWithCorners.coe_extChartAt_transContinuousLinearEquiv_symm,
    Function.comp_apply (f := L)] at hJ
  have hmap : MapsTo L.symm (range (I.transContinuousLinearEquiv L)) (range I) := by
    rintro _ ⟨h, rfl⟩
    exact ⟨h, by simp⟩
  have h1 := L.hasFDerivAt.comp_hasFDerivWithinAt (extChartAt I x z) hI
  have h2 : HasFDerivWithinAt
      ((L ∘ extChartAt I y) ∘ (extChartAt I x).symm ∘ L.symm)
      (((L : E →L[ℝ] E').comp (tangentCoordChange I x y z)).comp (L.symm : E' →L[ℝ] E))
      (range (I.transContinuousLinearEquiv L)) (L (extChartAt I x z)) :=
    HasFDerivWithinAt.comp (L (extChartAt I x z)) (by rwa [L.symm_apply_apply])
      L.symm.hasFDerivAt.hasFDerivWithinAt hmap
  have hu : UniqueDiffWithinAt ℝ (range (I.transContinuousLinearEquiv L))
      (L (extChartAt I x z)) :=
    (I.transContinuousLinearEquiv L).uniqueDiffOn _
      ⟨chartAt H x z, by simp⟩
  have h := hu.eq hJ h2
  show LinearMap.det _ = LinearMap.det _
  rw [h]
  exact LinearMap.det_conj _ L.toLinearEquiv

/-- An orientable manifold is orientable over a linearly changed model space. -/
theorem IsOrientableB.transContinuousLinearEquiv (h : IsOrientableB I M) (L : E ≃L[ℝ] E') :
    IsOrientableB (I.transContinuousLinearEquiv L) M := by
  obtain ⟨o⟩ := h
  let ω : _root_.Orientation ℝ E (Fin (finrank ℝ E)) := (finBasis ℝ E).orientation
  let ω' : _root_.Orientation ℝ E' (Fin (finrank ℝ E')) := (finBasis ℝ E').orientation
  obtain ⟨o', -⟩ := Orientation.exists_of_sign (I := I.transContinuousLinearEquiv L) ω' (o.sign ω)
    fun x₀ => by
      filter_upwards [o.eventually_sign_mul_det_pos ω x₀,
        (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)] with x hx hxs
      rwa [det_tangentCoordChange_transContinuousLinearEquiv L (mem_extChartAt_source x)
        (by rwa [extChartAt_source])]
  exact ⟨o'⟩

end Manifold

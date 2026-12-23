/-
Orientability read from a chartwise positive orientation.
-/
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Topology.ManifoldGraph.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Orientability from `ManifoldOrientation`

A `ManifoldOrientation` of a `C¹` manifold asks that the derivatives of the preferred charts be
positive near each point; `Manifold.Orientation` asks the same of the changes of coordinates
between preferred charts. These derivatives are equal, so a manifold with the first kind of
orientation is orientable.

## Main results

* `Manifold.isOrientableB_of_manifoldOrientation`: a `C¹` manifold with a `ManifoldOrientation`
  is orientable.
-/

open scoped Manifold Topology
open Module

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

omit [FiniteDimensional ℝ E] in
/-- The derivative at `x` of the preferred chart at `x₀` is the change of coordinates from the
preferred chart at `x` to that at `x₀`. -/
theorem mfderiv_extChartAt_apply_eq_tangentCoordChange {x x₀ : M}
    (hx : x ∈ (chartAt H x₀).source) (v : E) :
    mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x v = tangentCoordChange I x x₀ x v := by
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt hx,
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx]
  rfl

/-- A `C¹` manifold of positive dimension with a `ManifoldOrientation` is orientable. -/
theorem isOrientableB_of_manifoldOrientation [Nonempty (Fin (finrank ℝ E))]
    (o : ManifoldOrientation I M) : IsOrientableB I M := by
  refine ⟨⟨o.toFun, fun x₀ => ?_⟩⟩
  filter_upwards [o.eventually_det_pos x₀, chart_source_mem_nhds H x₀] with x hpos hx
  let A : E ≃ₗ[ℝ] E := tangentCoordChangeEquiv (I := I) hx
  refine ⟨A, fun v => rfl, ?_⟩
  let b := (finBasis ℝ E).adjustToOrientation (o.toFun x₀)
  let b' := (finBasis ℝ E).adjustToOrientation (o.toFun x)
  have hb : b.orientation = o.toFun x₀ := Basis.orientation_adjustToOrientation _ _
  have hb' : b'.orientation = o.toFun x := Basis.orientation_adjustToOrientation _ _
  have hdet := hpos b b' hb hb'
  have hfun : (fun i => mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x (b' i)) = fun i => A (b' i) :=
    funext fun i => mfderiv_extChartAt_apply_eq_tangentCoordChange hx (b' i)
  rw [hfun] at hdet
  have h := (Basis.orientation_eq_iff_det_pos b (b'.map A)).2 (by convert! hdet using 2)
  rw [hb, Basis.orientation_map, hb'] at h
  exact h.symm

end Manifold

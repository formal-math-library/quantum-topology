/-
A homeomorphism onto a manifold is a diffeomorphism for the pulled-back charts.
-/
import Canon.Lemmas.Manifold.HomeomorphPullback
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The diffeomorphism given by a homeomorphism and the pulled-back charts

Let `e : M' ≃ₜ M` be a homeomorphism onto a charted space and give `M'` the charts of `M` composed
with `e` (`Homeomorph.chartedSpacePullback`).  Read in these charts `e` is the identity, so `e`
and its inverse are of class `Cⁿ` for every `n`, and `e` is a diffeomorphism.

## Main definitions and results

* `Homeomorph.contMDiff_pullback`, `Homeomorph.contMDiff_pullback_symm`: `e` and its inverse are
  of class `Cⁿ`.
* `Homeomorph.diffeomorphPullback`: `e` as a diffeomorphism.
-/

open Set Topology
open scoped Manifold ContDiff

namespace Homeomorph

variable {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  {M' : Type*} [TopologicalSpace M']
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] (I : ModelWithCorners 𝕜 E H)

/-- For the charts pulled back along a homeomorphism `e`, the map `e` is of class `Cⁿ`: read in
the charts at `x` and at `e x` it is the identity. -/
theorem contMDiff_pullback (e : M' ≃ₜ M) [ChartedSpace H M] (n : WithTop ℕ∞) :
    letI := e.chartedSpacePullback (H := H)
    ContMDiff I I n e := by
  let _ := e.chartedSpacePullback (H := H)
  intro x
  rw [contMDiffAt_iff]
  refine ⟨e.continuous.continuousAt, ?_⟩
  have hpt : extChartAt I x x = extChartAt I (e x) (e x) := rfl
  have hfun : extChartAt I (e x) ∘ e ∘ (extChartAt I x).symm =
      extChartAt I (e x) ∘ (extChartAt I (e x)).symm := by
    funext z
    show extChartAt I (e x) (e ((e.toOpenPartialHomeomorph.trans (chartAt H (e x))).symm
      (I.symm z))) = _
    simp
  rw [hfun, hpt]
  refine contDiffWithinAt_id.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) (e x)] with z hz
    exact (extChartAt I (e x)).right_inv hz
  · exact (extChartAt I (e x)).right_inv (mem_extChartAt_target (e x))

/-- For the charts pulled back along a homeomorphism `e`, the inverse of `e` is of class `Cⁿ`. -/
theorem contMDiff_pullback_symm (e : M' ≃ₜ M) [ChartedSpace H M] (n : WithTop ℕ∞) :
    letI := e.chartedSpacePullback (H := H)
    ContMDiff I I n e.symm := by
  let _ := e.chartedSpacePullback (H := H)
  refine contMDiffOn_univ.1 (e.contMDiffOn_pullback I I ?_)
  have h : (e ∘ e.symm : M → M) = id := funext e.apply_symm_apply
  rw [h]
  exact contMDiffOn_id

/-- A homeomorphism `e : M' ≃ₜ M` onto a charted space, as a diffeomorphism from `M'` with the
charts pulled back along `e`. -/
def diffeomorphPullback (e : M' ≃ₜ M) [ChartedSpace H M] (n : WithTop ℕ∞) :
    letI := e.chartedSpacePullback (H := H)
    M' ≃ₘ^n⟮I, I⟯ M :=
  letI := e.chartedSpacePullback (H := H)
  { toEquiv := e.toEquiv
    contMDiff_toFun := e.contMDiff_pullback I n
    contMDiff_invFun := e.contMDiff_pullback_symm I n }

/-- The diffeomorphism `Homeomorph.diffeomorphPullback` is the homeomorphism itself. -/
theorem diffeomorphPullback_apply (e : M' ≃ₜ M) [ChartedSpace H M] (n : WithTop ℕ∞) (x : M') :
    letI := e.chartedSpacePullback (H := H)
    e.diffeomorphPullback I n x = e x :=
  rfl

end Homeomorph

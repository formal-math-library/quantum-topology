/-
Interior points of a manifold have Euclidean neighbourhoods; detection on compact sets of
interior points.
-/
import Canon.Lemmas.AlgebraicTopology.LocalDetectionCompact
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Euclidean neighbourhoods of interior points

An interior point of a manifold of dimension `n` has an open neighbourhood homeomorphic to
`ℝⁿ`.  Hence the homology of the manifold relative to the complement of a compact set of
interior points is detected at the points of the set (Hatcher, Lemma 3.27: part (b), and the
uniqueness in part (a)).
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology
open scoped Manifold Topology

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- An interior point of a manifold of dimension `n` has an open neighbourhood homeomorphic to
`ℝⁿ`. -/
theorem exists_homeomorph_euclideanSpace_of_isInteriorPoint [FiniteDimensional ℝ E] {n : ℕ}
    (hn : finrank ℝ E = n) {x : M} (hx : I.IsInteriorPoint x) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n)) := by
  -- a ball around the image of `x` inside the target of the extended chart
  have htgt : (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) :=
    mem_interior_iff_mem_nhds.1 (I.isInteriorPoint_iff.1 hx)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 htgt
  set B : Set E := Metric.ball (extChartAt I x x) r with hB
  refine ⟨(extChartAt I x).source ∩ extChartAt I x ⁻¹' B,
    (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
      Metric.isOpen_ball,
    ⟨mem_extChartAt_source x, Metric.mem_ball_self hr⟩, ⟨?_⟩⟩
  -- the chart restricts to a homeomorphism of the neighbourhood onto the ball
  have e₁ : ((extChartAt I x).source ∩ extChartAt I x ⁻¹' B : Set M) ≃ₜ B :=
    { toFun := fun u => ⟨extChartAt I x u, u.2.2⟩
      invFun := fun b => ⟨(extChartAt I x).symm b,
        (extChartAt I x).map_target (hball b.2), by
          rw [Set.mem_preimage, (extChartAt I x).right_inv (hball b.2)]
          exact b.2⟩
      left_inv := fun u => Subtype.ext ((extChartAt I x).left_inv u.2.1)
      right_inv := fun b => Subtype.ext ((extChartAt I x).right_inv (hball b.2))
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact ((continuousOn_extChartAt x).mono Set.inter_subset_left).domRestrict
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact ((continuousOn_extChartAt_symm x).mono hball).domRestrict }
  -- the ball is homeomorphic to the model vector space, which has dimension `n`
  have e₂ : E ≃ₜ B :=
    (Homeomorph.Set.univ E).symm.trans
      ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source (extChartAt I x x) r).symm).trans
        ((OpenPartialHomeomorph.univBall (extChartAt I x x) r).toHomeomorphSourceTarget.trans
          (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target (extChartAt I x x) hr))))
  have e₃ : E ≃ₜ EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearEquiv.ofFinrankEq (by rw [hn, finrank_euclideanSpace_fin])).toHomeomorph
  exact e₁.trans (e₂.symm.trans e₃)

/-- The homology of a manifold relative to the complement of a compact set of interior points
is detected at the points of the set. -/
theorem isLocallyDetected_of_isInteriorPoint [T2Space M] [FiniteDimensional ℝ E] {n : ℕ}
    (hn : finrank ℝ E = n) {A : Set M} (hA : IsCompact A)
    (hAi : ∀ x ∈ A, I.IsInteriorPoint x) :
    IsLocallyDetected n A :=
  isLocallyDetected_of_isCompact hA fun x hx =>
    exists_homeomorph_euclideanSpace_of_isInteriorPoint hn (hAi x hx)

end Manifold

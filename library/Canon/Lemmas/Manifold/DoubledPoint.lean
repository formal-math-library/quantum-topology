/-
A manifold with one point doubled.
-/
import Canon.Lemmas.Topology.DoubledPointChart
import Canon.Manifold.Orientation.Pullback
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Doubling a point of a manifold

A manifold `T` with the point `N` doubled has the atlas of the charts of `T` composed with the
two inverses of the copies of `T`.  It is a manifold in Mathlib's sense, which does not ask for
the Hausdorff condition, and the projection to `T` is the identity in charts; so it is orientable
when `T` is.

* `DoubledPoint.proj`: the projection to `T`.
* `DoubledPoint.chartedSpaceComp`, `DoubledPoint.isManifold`: the manifold structure.
* `DoubledPoint.hasMFDerivAt_proj`: the differential of the projection is the identity in the
  preferred charts.
* `DoubledPoint.nonempty_orientation`: orientations of `T` pull back.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace DoubledPoint

variable {T : Type*} [TopologicalSpace T] [T1Space T] {N : T}

/-- The projection of a space with a doubled point to the space. -/
def proj : DoubledPoint T N → T := Quotient.lift Prod.fst fun _ _ h => h.1

omit [T1Space T] in
/-- The projection is continuous. -/
theorem continuous_proj : Continuous (proj : DoubledPoint T N → T) :=
  continuous_quot_lift _ continuous_fst

/-- On its domain each chart is the projection. -/
theorem chart_eq_proj {k : Bool} {p : DoubledPoint T N} (hp : p ∈ (chart N k).source) :
    chart N k p = proj p := by
  rw [chart_source] at hp
  obtain ⟨x, rfl⟩ := hp
  exact chart_copy k x

/-- The inverse of each chart is a section of the projection. -/
theorem proj_chart_symm {k : Bool} {x : T} (hx : x ∈ (chart N k).target) :
    proj ((chart N k).symm x) = x := by
  rw [← chart_eq_proj ((chart N k).map_target hx), (chart N k).right_inv hx]

/-- The two copies are the charts of a space with a doubled point with values in the space. -/
instance chartedSpaceSelf : ChartedSpace T (DoubledPoint T N) where
  atlas := range (chart N)
  chartAt p := chart N (exists_mem_chart_source p).choose
  mem_chart_source p := (exists_mem_chart_source p).choose_spec
  chart_mem_atlas _ := mem_range_self _

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type u} [TopologicalSpace H]
  [ChartedSpace H T]

/-- The charts of `T`, read on either copy. -/
instance chartedSpaceComp : ChartedSpace H (DoubledPoint T N) :=
  ChartedSpace.comp H T (DoubledPoint T N)

variable (I : ModelWithCorners ℝ E H)

/-- A manifold with a doubled point is a manifold, short of the Hausdorff condition. -/
instance isManifold {n : ℕ∞ω} [IsManifold I n T] : IsManifold I n (DoubledPoint T N) := by
  refine isManifold_of_contDiffOn I n _ ?_
  rintro e e' ⟨_, ⟨k, rfl⟩, a, ha, rfl⟩ ⟨_, ⟨l, rfl⟩, b, hb, rfl⟩
  have hg : ContDiffOn ℝ n (I ∘ (a.symm ≫ₕ b) ∘ I.symm)
      (I.symm ⁻¹' (a.symm ≫ₕ b).source ∩ range I) :=
    ((mem_groupoid_of_pregroupoid).1 ((contDiffGroupoid n I).compatible ha hb)).1
  have key : ∀ h ∈ ((chart N k ≫ₕ a).symm ≫ₕ (chart N l ≫ₕ b)).source,
      h ∈ (a.symm ≫ₕ b).source ∧
        ((chart N k ≫ₕ a).symm ≫ₕ (chart N l ≫ₕ b)) h = (a.symm ≫ₕ b) h := by
    intro h hh
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage,
      OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply] at hh ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hh
    rw [chart_eq_proj h3, proj_chart_symm h2] at h4
    exact ⟨⟨h1, h4⟩, by simp [chart_eq_proj h3, proj_chart_symm h2]⟩
  refine (hg.mono fun y hy => ⟨(key _ hy.1).1, hy.2⟩).congr fun y hy => ?_
  exact congrArg I (key _ hy.1).2

/-- In the preferred charts the projection is the identity. -/
theorem writtenInExtChartAt_proj (p : DoubledPoint T N) {y : E}
    (hy : y ∈ (extChartAt I p).target) : writtenInExtChartAt I I p proj y = y := by
  have hc : chart N (exists_mem_chart_source p).choose p = proj p :=
    chart_eq_proj (exists_mem_chart_source p).choose_spec
  have hs := (extChartAt I p).map_target hy
  have h := (extChartAt I p).right_inv hy
  rw [extChartAt_source] at hs
  obtain ⟨hs1, -⟩ := (show _ ∈ ((chart N (exists_mem_chart_source p).choose).trans
    (chartAt H (chart N (exists_mem_chart_source p).choose p))).source from hs)
  simp only [writtenInExtChartAt, Function.comp_apply]
  rw [← chart_eq_proj hs1, ← hc]
  exact h

/-- The differential of the projection is the identity in the preferred charts. -/
theorem hasMFDerivAt_proj (p : DoubledPoint T N) :
    HasMFDerivAt I I (proj : DoubledPoint T N → T) p (ContinuousLinearMap.id ℝ E) := by
  refine ⟨continuous_proj.continuousAt, ?_⟩
  refine (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq ?_
    (writtenInExtChartAt_proj I p ((extChartAt I p).map_source (mem_extChartAt_source p)))
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) p] with y hy
  exact writtenInExtChartAt_proj I p hy

/-- The projection is `C^n`. -/
theorem contMDiff_proj {n : ℕ∞ω} : ContMDiff I I n (proj : DoubledPoint T N → T) := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨continuous_proj.continuousAt, ?_⟩
  refine contDiffWithinAt_id.congr_of_eventuallyEq ?_
    (writtenInExtChartAt_proj I p ((extChartAt I p).map_source (mem_extChartAt_source p)))
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) p] with y hy
  exact writtenInExtChartAt_proj I p hy

/-- An orientation of a manifold gives one of the manifold with a doubled point. -/
theorem nonempty_orientation [FiniteDimensional ℝ E] [IsManifold I 1 T]
    (o : Manifold.Orientation I T) : Nonempty (Manifold.Orientation I (DoubledPoint T N)) :=
  ⟨o.comap (I := I) (M := DoubledPoint T N) proj (contMDiff_proj I) fun p => by
    have h := (hasMFDerivAt_proj I p).mfderiv
    erw [h]
    exact Function.bijective_id⟩

end DoubledPoint

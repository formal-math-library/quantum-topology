import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Half-space charts on a manifold without boundary

A manifold over a boundaryless model of dimension three becomes a manifold with empty boundary
over the closed half-space when its charts are followed by `(x, y, z) ↦ (exp x, y, z)`. The
identity is a diffeomorphism between the two structures.

## Main results

* `halfSpaceChartedSpace`: the charts.
* `isManifold_halfSpaceChartedSpace`: they form a smooth atlas.
* `contMDiff_id_to_halfSpace`, `contMDiff_id_of_halfSpace`: the identity is smooth both ways.
* `boundary_halfSpaceChartedSpace`: the boundary is empty.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

/-- The map of space that replaces the first coordinate by its exponential. -/
def expFirst (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  v + (Real.exp (v 0) - v 0) • EuclideanSpace.single 0 1

/-- The inverse of `expFirst` on the open half-space. -/
def logFirst (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  v + (Real.log (v 0) - v 0) • EuclideanSpace.single 0 1

/-- The first coordinate after `expFirst` is positive. -/
theorem expFirst_zero_pos (v : EuclideanSpace ℝ (Fin 3)) : 0 < expFirst v 0 := by
  simp [expFirst, Real.exp_pos]

/-- `logFirst` inverts `expFirst`. -/
theorem logFirst_expFirst (v : EuclideanSpace ℝ (Fin 3)) : logFirst (expFirst v) = v := by
  ext i
  fin_cases i <;> simp [logFirst, expFirst]

/-- `expFirst` inverts `logFirst` on the open half-space. -/
theorem expFirst_logFirst {v : EuclideanSpace ℝ (Fin 3)} (h : 0 < v 0) :
    expFirst (logFirst v) = v := by
  ext i
  fin_cases i <;> simp [logFirst, expFirst, Real.exp_log h]

/-- `expFirst` is smooth. -/
theorem contDiff_expFirst : ContDiff ℝ ∞ expFirst :=
  contDiff_id.add ((((contDiff_piLp_apply 2).exp).sub (contDiff_piLp_apply 2)).smul contDiff_const)

/-- `logFirst` is smooth on the open half-space. -/
theorem contDiffAt_logFirst {v : EuclideanSpace ℝ (Fin 3)} (h : v 0 ≠ 0) :
    ContDiffAt ℝ ∞ logFirst v :=
  contDiffAt_id.add (((((contDiff_piLp_apply (i := (0 : Fin 3)) 2).contDiffAt (x := v)).log h).sub
    (contDiff_piLp_apply 2).contDiffAt).smul contDiffAt_const)

/-- The half-space model inverts its inclusion. -/
theorem halfSpace_symm_val {u : EuclideanSpace ℝ (Fin 3)} (h : u ∈ range (𝓡∂ 3)) :
    ((𝓡∂ 3).symm u).val = u :=
  (𝓡∂ 3).right_inv h

/-- Space as a chart of the open half-space. -/
def halfSpaceExpChart :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanHalfSpace 3) where
  toFun v := ⟨expFirst v, (expFirst_zero_pos v).le⟩
  invFun u := logFirst u.val
  source := univ
  target := {u | 0 < u.val 0}
  map_source' v _ := expFirst_zero_pos v
  map_target' _ _ := trivial
  left_inv' v _ := logFirst_expFirst v
  right_inv' _ hu := Subtype.ext (expFirst_logFirst hu)
  open_source := isOpen_univ
  open_target :=
    isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
  continuousOn_toFun := (contDiff_expFirst.continuous.subtype_mk _).continuousOn
  continuousOn_invFun _ hu :=
    ((contDiffAt_logFirst (ne_of_gt hu)).continuousAt.comp
      continuous_subtype_val.continuousAt).continuousWithinAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless] (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The model space as a chart of the open half-space, through linear coordinates. -/
def modelExpChart : OpenPartialHomeomorph H (EuclideanHalfSpace 3) :=
  (I.toHomeomorph.trans L.toHomeomorph).transOpenPartialHomeomorph halfSpaceExpChart

variable (M) in
/-- The charts of a boundaryless manifold, followed by a chart of the open half-space. -/
@[reducible]
def halfSpaceChartedSpace : ChartedSpace (EuclideanHalfSpace 3) M where
  atlas := (fun c => c.trans (modelExpChart I L)) '' atlas H M
  chartAt x := (chartAt H x).trans (modelExpChart I L)
  mem_chart_source x := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨mem_chart_source H x, trivial⟩
  chart_mem_atlas x := mem_image_of_mem _ (chart_mem_atlas H x)

omit [ChartedSpace H M] in
/-- The point of the model space with given new coordinates. -/
theorem modelExpChart_symm_apply {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ range (𝓡∂ 3)) :
    (modelExpChart I L).symm ((𝓡∂ 3).symm u) = I.symm (L.symm (logFirst u)) := by
  show I.symm (L.symm (logFirst ((𝓡∂ 3).symm u).val)) = _
  rw [halfSpace_symm_val hu]

/-- The new charts form a smooth atlas. -/
theorem isManifold_halfSpaceChartedSpace [IsManifold I ∞ M] :
    letI := halfSpaceChartedSpace I L M
    IsManifold (𝓡∂ 3) ∞ M := by
  let := halfSpaceChartedSpace I L M
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  obtain ⟨c, hc, rfl⟩ := he
  obtain ⟨c', hc', rfl⟩ := he'
  intro u hu
  have hu0 : 0 < u 0 := by
    have h : 0 < ((𝓡∂ 3).symm u).val 0 := hu.1.1.1
    rwa [halfSpace_symm_val hu.2] at h
  have hmem : L.symm (logFirst u) ∈ I.symm ⁻¹' (c.symm.trans c').source ∩ range I := by
    refine ⟨⟨?_, ?_⟩, I.range_eq_univ.symm ▸ mem_univ _⟩
    · exact modelExpChart_symm_apply I L hu.2 ▸ hu.1.1.2
    · exact modelExpChart_symm_apply I L hu.2 ▸ hu.1.2.1
  have hd : ContDiffOn ℝ ∞ (I ∘ (c.symm.trans c') ∘ I.symm)
      (I.symm ⁻¹' (c.symm.trans c').source ∩ range I) :=
    ((contDiffGroupoid ∞ I).compatible hc hc').1
  have hop : IsOpen (I.symm ⁻¹' (c.symm.trans c').source ∩ range I) := by
    rw [I.range_eq_univ, inter_univ]
    exact I.continuous_symm.isOpen_preimage _ (c.symm.trans c').open_source
  have hat := hd.contDiffAt (hop.mem_nhds hmem)
  refine (contDiff_expFirst.contDiffAt.comp u (L.contDiff.contDiffAt.comp u
    (hat.comp u (L.symm.contDiff.contDiffAt.comp u
      (contDiffAt_logFirst hu0.ne'))))).contDiffWithinAt.congr (fun w hw => ?_) ?_
  · show expFirst (L (I (c' (c.symm ((modelExpChart I L).symm ((𝓡∂ 3).symm w)))))) = _
    rw [modelExpChart_symm_apply I L hw.2]
    rfl
  · show expFirst (L (I (c' (c.symm ((modelExpChart I L).symm ((𝓡∂ 3).symm u)))))) = _
    rw [modelExpChart_symm_apply I L hu.2]
    rfl

/-- The identity is smooth from the new structure to the old one. -/
theorem contMDiff_id_of_halfSpace :
    letI := halfSpaceChartedSpace I L M
    ContMDiff (𝓡∂ 3) I ∞ (id : M → M) := by
  let := halfSpaceChartedSpace I L M
  intro x
  refine contMDiffAt_iff.2 ⟨continuous_id.continuousAt, ?_⟩
  have hx : extChartAt (𝓡∂ 3) x x = expFirst (L (I (chartAt H x x))) := rfl
  have hd : ContDiffAt ℝ ∞ (L.symm ∘ logFirst) (extChartAt (𝓡∂ 3) x x) :=
    L.symm.contDiff.contDiffAt.comp _
      (contDiffAt_logFirst (by rw [hx]; exact (expFirst_zero_pos _).ne'))
  refine hd.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_
    (extChartAt_target_subset_range x (mem_extChartAt_target x))
  filter_upwards [extChartAt_target_mem_nhdsWithin x, self_mem_nhdsWithin] with u hu hu0
  have hmem : I.symm (L.symm (logFirst u)) ∈ (chartAt H x).target :=
    modelExpChart_symm_apply I L hu0 ▸ hu.2.2
  show I (chartAt H x ((chartAt H x).symm ((modelExpChart I L).symm ((𝓡∂ 3).symm u)))) = _
  rw [modelExpChart_symm_apply I L hu0, OpenPartialHomeomorph.right_inv _ hmem]
  exact I.right_inv (I.range_eq_univ.symm ▸ mem_univ _)

/-- The identity is smooth from the old structure to the new one. -/
theorem contMDiff_id_to_halfSpace :
    letI := halfSpaceChartedSpace I L M
    ContMDiff I (𝓡∂ 3) ∞ (id : M → M) := by
  let := halfSpaceChartedSpace I L M
  intro x
  refine contMDiffAt_iff.2 ⟨continuous_id.continuousAt, ?_⟩
  refine (contDiff_expFirst.comp L.contDiff).contDiffAt.contDiffWithinAt
    |>.congr_of_eventuallyEq_of_mem ?_ (extChartAt_target_subset_range x (mem_extChartAt_target x))
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with u hu
  show expFirst (L (I (chartAt H x ((chartAt H x).symm (I.symm u))))) = _
  exact congrArg (fun z => expFirst (L (I z))) (OpenPartialHomeomorph.right_inv _ hu.2) |>.trans
    (congrArg (fun z => expFirst (L z)) (I.right_inv (I.range_eq_univ.symm ▸ mem_univ _)))

/-- The new structure has empty boundary. -/
theorem boundary_halfSpaceChartedSpace :
    letI := halfSpaceChartedSpace I L M
    (𝓡∂ 3).boundary M = ∅ := by
  let := halfSpaceChartedSpace I L M
  refine eq_empty_of_forall_notMem fun x hx => ?_
  rw [← ModelWithCorners.compl_interior] at hx
  refine hx ((𝓡∂ 3).isInteriorPoint_iff.2 ?_)
  show expFirst (L (I (chartAt H x x))) ∈ interior (extChartAt (𝓡∂ 3) x).target
  refine mem_interior.2 ⟨(extChartAt (𝓡∂ 3) x).target ∩ {u | 0 < u 0}, inter_subset_left, ?_,
    mem_extChartAt_target x, expFirst_zero_pos _⟩
  have ht : (extChartAt (𝓡∂ 3) x).target ∩ {u | 0 < u 0} =
      (𝓡∂ 3).symm ⁻¹' ((chartAt H x).trans (modelExpChart I L)).target ∩ {u | 0 < u 0} := by
    ext u
    rw [extChartAt_target]
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact le_of_lt (show 0 < u 0 from h.2)
  rw [ht]
  exact (((chartAt H x).trans (modelExpChart I L)).open_target.preimage
    (𝓡∂ 3).continuous_symm).inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0))

end Canon

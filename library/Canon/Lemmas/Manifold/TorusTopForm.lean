/-
A form of top degree on the torus charted over the half-plane with non-zero integral.
-/
import Canon.Lemmas.Manifold.Orientation.TorusOverHalfSpace
import Canon.Lemmas.Manifold.LocalCohomology.BumpForm
import Canon.Manifold.OrientedBoundary
import Canon.Manifold.Orientation.Sum

/-!
# The torus as a manifold with empty boundary

* `Manifold.isBoundary_torus_empty`: the empty curve is the oriented boundary of the torus.
* `Manifold.exists_integral_torus_ne_zero`: the torus has a smooth form of degree two with
  non-zero integral.
-/

open Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

attribute [local instance] TorusOverHalfSpace.isManifold TorusOverHalfSpace.compactSpace
  TorusOverHalfSpace.t2Space

/-- The empty curve. -/
@[instance_reducible]
def emptyCurveChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 1)) PEmpty.{1} :=
  ChartedSpace.empty _ _

attribute [local instance] emptyCurveChartedSpace

/-- The empty curve is smooth. -/
theorem isManifold_emptyCurve : IsManifold (𝓡 1) ∞ PEmpty.{1} :=
  isManifold_of_contDiffOn _ _ _ (fun e _ he _ => he.elim)

/-- The empty curve is the oriented boundary of the torus. -/
theorem isBoundary_torus_empty :
    letI := isManifold_emptyCurve
    (Orientation.ofIsEmpty : Orientation (𝓡 1) PEmpty.{1}).IsBoundary
      (PEmpty.elim : PEmpty.{1} → TorusOverHalfSpace) TorusOverHalfSpace.orientation := by
  let _ := isManifold_emptyCurve
  refine ⟨fun x => x.elim, ?_, ?_, fun x => x.elim, by simp, fun x => x.elim⟩
  · exact Topology.IsEmbedding.of_subsingleton _
  · rw [range_eq_empty, TorusOverHalfSpace.boundary_eq_empty]

/-- The torus has a smooth form of degree two with non-zero integral. -/
theorem exists_integral_torus_ne_zero :
    ∃ θ : (x : TorusOverHalfSpace) → TangentSpace (𝓡∂ 2) x [⋀^Fin 2]→L[ℝ] ℝ,
      IsSmoothForm (𝓡∂ 2) θ ∧ integral (𝓡∂ 2) TorusOverHalfSpace.orientation θ ≠ 0 := by
  let c : TorusOverHalfSpace := TorusOverHalfSpace.mk 1 1
  have hint : (𝓡∂ 2).IsInteriorPoint c :=
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h =>
      (Set.eq_empty_iff_forall_notMem.1 TorusOverHalfSpace.boundary_eq_empty c) h
  have hci : extChartAt (𝓡∂ 2) c c ∈ interior (extChartAt (𝓡∂ 2) c).target := by
    refine mem_interior_iff_mem_nhds.2 ?_
    rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hint)]
    exact extChartAt_target_mem_nhdsWithin c
  obtain ⟨θ, -, hθ, -, -, -, -, hne⟩ := LocalCohomology.exists_integral_ne_zero
    TorusOverHalfSpace.orientation (k := 2) (by simp) isOpen_univ (mem_univ c) hci
  exact ⟨θ, hθ, hne⟩

end Manifold

end

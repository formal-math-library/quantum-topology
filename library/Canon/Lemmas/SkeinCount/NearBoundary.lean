import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Confinement.SurfaceForms
import Canon.Lemmas.StatementNotions.CurveArea.AreaClass

/-!
# Curves that are symplectic near their boundary

A smooth map of a surface is symplectic at a point if the form pulled back to the surface is
positive there. The points where it is so are an open set. So a map is symplectic at all boundary
points exactly when it is symplectic in a neighbourhood of the boundary.

## Main results

* `SkeinsOnBranes.NodalMap.isTransverse_iff`: transversality to a brane, for maps that are
  symplectic near the boundary.
-/

open Filter Manifold Module Set SkeinCount Topology
open FurtherProofs.OoguriVafa (density formDensity_planeBasis)
open scoped ContDiff

noncomputable section

namespace SkeinsOnBranes

/-- The points of a surface where a continuous two-form is positive are an open set. -/
theorem isOpen_setOf_density_pos {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S]
    {α : (p : S) → TangentSpace (𝓡∂ 2) p [⋀^Fin 2]→L[ℝ] ℝ} (hα : ContinuousInCharts (𝓡∂ 2) α) :
    IsOpen {p | 0 < density α p} := by
  have hk : 2 = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := finrank_euclideanSpace_fin.symm
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  have hj : ∀ y ∈ (extChartAt (𝓡∂ 2) x).source, 0 < chartJac (𝓡∂ 2) x y := fun y hy =>
    abs_pos.2 (det_tangentCoordChange_ne_zero (𝓡∂ 2) hy)
  have h := (isContinuousDensity_formDensity (𝓡∂ 2) (BorderedRiemannSurface.orientation S) hα hk
    planeBasis x).continuousAt (extChartAt_source_mem_nhds x)
  simp only [formDensity_planeBasis] at h
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡∂ 2) x, h.eventually (lt_mem_nhds
    (smul_pos (hj x (mem_extChartAt_source x)) hx))] with y hy hy'
  exact pos_of_mul_pos_right hy' (hj y hy).le

namespace NodalMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {σ : P → SymplecticForm 𝓘(ℝ, E) X}

omit [FiniteDimensional ℝ E] in
/-- The points where a map is symplectic are an open set. -/
theorem isOpen_setOf_pos (u : NodalMap E X) (τ : SymplecticForm 𝓘(ℝ, E) X) :
    IsOpen {p | 0 < τ.toFun (u.toFun p) ![u.partialDeriv p 1, u.partialDeriv p 0]} := by
  have h := isOpen_setOf_density_pos (S := u.carrier)
    (α := pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u.toFun τ.toFun) fun c v =>
      ((StatementNotions.CurveArea.isSmoothForm_and_extDeriv_eq_zero τ).1.pullback
        u.contMDiff_toFun).continuousInCharts _ c v
  have e (p : u.carrier) : τ.toFun (u.toFun p) ![u.partialDeriv p 1, u.partialDeriv p 0] =
      density (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u.toFun τ.toFun) p :=
    congrArg (τ.toFun (u.toFun p)) (funext fun i => by fin_cases i <;> rfl)
  simpa only [e] using h

/-- **Transversality to a brane**, as in the source: a curve with boundary on `L_s` is transverse to
the brane exactly when it is symplectic in a neighbourhood of its boundary, the tangent of the
boundary is everywhere linearly independent of `ξ_s`, and the interior misses `L_s` and is
transverse to the chain. -/
theorem isTransverse_iff (u : NodalMap E X) (B : RadialBraneFamily σ IM M) (s : P) :
    u.IsTransverse B.toBraneFamily s ↔
      MapsTo u.toFun ((𝓡∂ 2).boundary u.carrier) (range (B.map s)) ∧
      (∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary u.carrier),
        0 < (σ s).toFun (u.toFun p) ![u.partialDeriv p 1, u.partialDeriv p 0]) ∧
      (∀ p ∈ (𝓡∂ 2).boundary u.carrier, ∀ m, B.map s m = u.toFun p → LinearIndependent ℝ
        ![u.partialDeriv p 1, (show E from mfderiv IM 𝓘(ℝ, E) (B.map s) m (B.vectorField s m))]) ∧
      ∀ p ∈ (𝓡∂ 2).interior u.carrier, u.toFun p ∉ range (B.map s) ∧
        ∀ w, u.toFun p = B.chainMap s w → Function.Surjective
          (Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, E) u.toFun (B.chainMap s) p w) := by
  have key := IsOpen.mem_nhdsSet (t := (𝓡∂ 2).boundary u.carrier) (u.isOpen_setOf_pos (σ s))
  rw [IsTransverse, IsTransverseOff, sdiff_empty, sdiff_empty]
  exact ⟨fun h => ⟨h.1, key.2 fun p hp => (h.2.1 p hp).1.1, fun p hp => (h.2.1 p hp).2, h.2.2⟩,
    fun h => ⟨h.1, fun p hp => ⟨⟨key.1 h.2.1 hp, B.mem_offReturnAt (h.1 hp)⟩, h.2.2.1 p hp⟩,
      h.2.2.2⟩⟩

end NodalMap

end SkeinsOnBranes

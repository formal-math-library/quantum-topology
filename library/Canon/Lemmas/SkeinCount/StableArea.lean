/-
Curves with positive area are stable.
-/
import Canon.Lemmas.StatementNotions.CurveArea.ImageArea
import Canon.Lemmas.StatementNotions.CurveArea.PositiveIntegral

/-!
# Areas of components

## Main results

* `SkeinsOnBranes.NodalMap.integral_pos`: a two-form on the domain of a curve that is nowhere
  negative and somewhere positive has a positive integral.
* `SkeinsOnBranes.NodalMap.componentArea_pos`: a component on which the area density is nowhere
  negative and somewhere positive has positive area.
-/

open Set Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinsOnBranes.NodalMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X]

/-- **A two-form that is nowhere negative and somewhere positive has a positive integral.** -/
theorem integral_pos (u : NodalMap E X)
    {α : (q : u.carrier) → TangentSpace (𝓡∂ 2) q [⋀^Fin 2]→L[ℝ] ℝ}
    (hc : Manifold.ContinuousInCharts (𝓡∂ 2) α)
    (h0 : ∀ q, 0 ≤ α q ![EuclideanSpace.single 1 (1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)])
    (hpos : ∃ q, 0 < α q ![EuclideanSpace.single 1 (1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)]) :
    0 < Manifold.integral (𝓡∂ 2) u.orientation α := by
  have hk : 2 = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := finrank_euclideanSpace_fin.symm
  let e : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := halfPlaneFrame.reindex (finCongr hk.symm)
  have he : ⇑e = ![EuclideanSpace.single 1 (1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)] := by
    funext i
    fin_cases i <;> simp [e, halfPlaneFrame]
  have hα : ∀ q (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (TangentSpace (𝓡∂ 2) q)), b.orientation = u.orientation.toFun q →
        0 ≤ α q fun i => b (Fin.cast hk i) := fun q b hb => by
    let b' : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := Basis.reindex b (finCongr hk.symm)
    have ho : e.orientation = b'.orientation := by
      rw [Basis.orientation_reindex, ← u.orientation_eq q, ← hb]
      exact (Basis.orientation_reindex b _).symm
    let β : (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 2]→ₗ[ℝ] ℝ := (α q).toAlternatingMap
    have h1 : β b' = β e * e.det b' := DFunLike.congr_fun (β.eq_smul_basis_det e) (⇑b')
    exact (mul_nonneg ((h0 q).trans_eq (congrArg (α q) he.symm))
      ((e.orientation_eq_iff_det_pos b').1 ho).le).trans_eq (h1.symm.trans
        (congrArg β (funext fun i => Basis.reindex_apply b _ i)))
  have hd := Manifold.formDensity_eq_abs u.orientation (by simp) hk hα
    (finBasis ℝ (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨q, hpos⟩ := hpos
  refine StatementNotions.CurveArea.integral_pos u.orientation hk hc
    (fun q => (hd q).symm ▸ abs_nonneg _) (p := q) fun h => hpos.ne' ?_
  have h1 : α q ((finBasis ℝ (EuclideanSpace ℝ (Fin 2))).reindex (finCongr hk.symm)) = 0 :=
    (congrArg _ (funext fun i => Basis.reindex_apply _ _ i)).trans
      (abs_eq_zero.1 ((hd q).symm.trans h))
  exact (DFunLike.congr_fun ((α q).toAlternatingMap.eq_smul_basis_det
    ((finBasis ℝ (EuclideanSpace ℝ (Fin 2))).reindex (finCongr hk.symm))) _).trans
      ((congrArg (· * _) h1).trans (zero_mul _))

variable [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X} {u : NodalMap E X}

open Classical in
/-- **A component with non-negative area density, positive somewhere, has positive area.** -/
theorem componentArea_pos {p : u.carrier}
    (h0 : ∀ q ∈ connectedComponent p,
      0 ≤ σ.toFun (u.toFun q) ![u.partialDeriv q 1, u.partialDeriv q 0])
    (hpos : ∃ q ∈ connectedComponent p,
      0 < σ.toFun (u.toFun q) ![u.partialDeriv q 1, u.partialDeriv q 0]) :
    0 < u.componentArea σ p := by
  have : LocallyConnectedSpace u.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) _
  have hC : IsClopen (connectedComponent p) :=
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  let α : (q : u.carrier) → TangentSpace (𝓡∂ 2) q [⋀^Fin 2]→L[ℝ] ℝ := fun q =>
    if q ∈ connectedComponent p then
      Manifold.pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun q
    else 0
  have he : ∀ q ∈ connectedComponent p,
      α q ![EuclideanSpace.single 1 (1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)] =
        σ.toFun (u.toFun q) ![u.partialDeriv q 1, u.partialDeriv q 0] := fun q hq => by
    simp only [α, if_pos hq]
    exact congrArg (σ.toFun (u.toFun q)) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  have hc : Manifold.ContinuousInCharts (𝓡∂ 2) α := fun c v x hx => by
    have h := ((StatementNotions.CurveArea.isSmoothForm_symplecticForm σ).pullback
      u.contMDiff_toFun).continuousInCharts _ c v x hx
    by_cases hq : x ∈ connectedComponent p
    · refine h.congr_of_eventuallyEq (mem_nhdsWithin_of_mem_nhds ?_) ?_
      · filter_upwards [hC.isOpen.mem_nhds hq] with y hy
        simp only [α, if_pos hy]
        rfl
      · simp only [α, if_pos hq]
        rfl
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq
        (mem_nhdsWithin_of_mem_nhds ?_) ?_
      · filter_upwards [hC.compl.isOpen.mem_nhds hq] with y hy
        simp only [α, if_neg hy]
        rfl
      · simp only [α, if_neg hq]
        rfl
  refine u.integral_pos hc (fun q => ?_) ?_
  · by_cases hq : q ∈ connectedComponent p
    · exact (h0 q hq).trans_eq (he q hq).symm
    · simp only [if_neg hq]
      rfl
  · obtain ⟨q, hq, hpos⟩ := hpos
    exact ⟨q, hpos.trans_eq (he q hq).symm⟩

end SkeinsOnBranes.NodalMap

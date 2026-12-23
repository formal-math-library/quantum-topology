/-
Lemmas only: the boundary loops of a compact bordered Riemann surface.
-/
import Canon.Geometry.SkeinCount.Curve
import Canon.Lemmas.Manifold.OneManifold.Oriented
import Canon.Lemmas.Manifold.Orientation.BoundaryCurve
import Canon.Lemmas.Manifold.SurfaceCollar
import Canon.Lemmas.SkeinCount.BoundaryTurn

/-!
# Boundary loops

* `SkeinsOnBranes.mfderiv_boundary_curve`: the velocity of a curve along the boundary is its
  boundary speed.
* `SkeinsOnBranes.exists_isBoundaryLoops`: a compact bordered Riemann surface, with its complex
  orientation, has boundary loops.
-/

open Set Filter Topology Module Function
open scoped Manifold ContDiff Real

noncomputable section

namespace SkeinsOnBranes

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

section Velocity

variable {γ : ℝ → S}

/-- A smooth curve read in the chart at one of its points. -/
theorem hasFDerivAt_chart_curve (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ) (t : ℝ) :
    HasFDerivAt (fun u => (chartAt (EuclideanHalfSpace 2) (γ t) (γ u)).val)
      (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t) t := by
  have h := (hγ.mdifferentiableAt (by simp) (x := t)).hasMFDerivAt.2
  simp [writtenInExtChartAt, comp_def, chartAt_self_eq] at h
  exact h.hasFDerivAt univ_mem

theorem contDiffAt_chart_curve (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ) (t : ℝ) (k : Fin 2) :
    ContDiffAt ℝ ∞ (fun u => (chartAt (EuclideanHalfSpace 2) (γ t) (γ u)).val k) t := by
  have h := (contMDiffAt_iff.1 (hγ t)).2
  have h' : ContDiffAt ℝ ∞ (fun u => (chartAt (EuclideanHalfSpace 2) (γ t) (γ u)).val) t := by
    simpa [comp_def, ModelWithCorners.range_eq_univ, contDiffWithinAt_univ, chartAt_self_eq] using h
  exact (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contDiffAt.comp t h'

variable [BorderedRiemannSurface S]

omit [BorderedRiemannSurface S] in
theorem hasDerivAt_boundarySpeed (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ) (t : ℝ) :
    HasDerivAt (fun u => (chartAt (EuclideanHalfSpace 2) (γ t) (γ u)).val 1)
      (BorderedRiemannSurface.boundarySpeed γ univ t) t := by
  rw [BorderedRiemannSurface.boundarySpeed, derivWithin_univ]
  exact ((contDiffAt_chart_curve hγ t 1).differentiableAt (by simp)).hasDerivAt

omit [BorderedRiemannSurface S] in
/-- An increasing change of the parameter keeps the direction along the boundary. -/
theorem boundarySpeed_comp_reparam_pos {φ : ℝ → ℝ} {x : ℝ} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ)
    (hφ : 0 < deriv φ x) (hpos : 0 < BorderedRiemannSurface.boundarySpeed γ univ (φ x)) :
    0 < BorderedRiemannSurface.boundarySpeed (γ ∘ φ) univ x := by
  rw [BorderedRiemannSurface.boundarySpeed, derivWithin_univ]
  have h := (hasDerivAt_boundarySpeed hγ (φ x)).comp x
    (differentiableAt_of_deriv_ne_zero hφ.ne').hasDerivAt
  exact h.deriv.symm ▸ mul_pos hpos hφ

/-- The velocity of a curve in the boundary is its boundary speed along the edge. -/
theorem mfderiv_boundary_curve (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ)
    (hb : ∀ u, γ u ∈ (𝓡∂ 2).boundary S) (t : ℝ) :
    (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t (1 : ℝ)) =
      BorderedRiemannSurface.boundarySpeed γ univ t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  have h := hasFDerivAt_chart_curve hγ t
  set D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t
  have hk : ∀ k : Fin 2,
      HasDerivAt (fun u => (chartAt (EuclideanHalfSpace 2) (γ t) (γ u)).val k) (D 1 k) t :=
    fun k => ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp t
      h).hasDerivAt
  have h0 : D 1 0 = 0 := by
    refine (hk 0).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds
      ((chartAt (EuclideanHalfSpace 2) (γ t)).open_source.mem_nhds
        (mem_chart_source _ _))] with u hu
    exact (mem_boundary_iff_chart (chart_mem_atlas _ _) hu).1 (hb u)
  have h1 : D 1 1 = BorderedRiemannSurface.boundarySpeed γ univ t :=
    (hk 1).unique (hasDerivAt_boundarySpeed hγ t)
  show D 1 = _
  refine PiLp.ext fun k => ?_
  fin_cases k <;> simp [h0, h1]

end Velocity

variable [BorderedRiemannSurface S] [CompactSpace S]

/-- A compact bordered Riemann surface with its complex orientation has boundary loops. -/
theorem exists_isBoundaryLoops (o : Manifold.Orientation (𝓡∂ 2) S)
    (ho : ∀ p, o.toFun p = halfPlaneFrame.orientation) :
    ∃ (n : ℕ) (γ : Fin n → ℝ → S), IsBoundaryLoops γ := by
  classical
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 S
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary S) := Manifold.BoundaryChart.isManifold_boundary 2 S
  have : CompactSpace ((𝓡∂ 2).boundary S) := Manifold.compactSpace_boundary
  have : LocallyConnectedSpace ((𝓡∂ 2).boundary S) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  have hcs := Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 2 S
  set w' := ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)).orientation with hw'
  obtain ⟨oM, hoM⟩ := Manifold.exists_orientation_boundary_of_sign hcs o
    halfPlaneFrame.orientation (-w')
  have hpos : ∀ b, oM.toFun b = w' := fun b => ((hoM b).1 (ho b.1)).trans (neg_neg w')
  -- the components
  obtain ⟨n, ⟨q⟩⟩ := Finite.exists_equiv_fin (ConnectedComponents ((𝓡∂ 2).boundary S))
  choose p hp using fun i : Fin n => ConnectedComponents.surjective_coe (q.symm i)
  let U : Fin n → TopologicalSpace.Opens ((𝓡∂ 2).boundary S) := fun i =>
    ⟨connectedComponent (p i), isOpen_connectedComponent⟩
  have : ∀ i, CompactSpace (U i) := fun i =>
    isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ∀ i, ConnectedSpace (U i) := fun i =>
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  choose φ hφ using fun i => Manifold.exists_diffeomorph_circle_preserves
    (M := U i) finrank_euclideanSpace_fin (oM.restrictOpens (U i))
  have hcomp : ∀ (x : (𝓡∂ 2).boundary S) (i : Fin n), x ∈ U i ↔ q (x : ConnectedComponents _) = i :=
    fun x i => by
      show x ∈ connectedComponent (p i) ↔ _
      rw [← ConnectedComponents.coe_eq_coe', hp, ← Equiv.eq_symm_apply]
  let f : Fin n → ℝ → (𝓡∂ 2).boundary S := fun i t => (φ i (Circle.exp (2 * π * t))).1
  have hexp : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ fun t : ℝ => Circle.exp (2 * π * t) :=
    contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
  have hfs : ∀ i, ContMDiff 𝓘(ℝ) (𝓡 1) ∞ (f i) := fun i =>
    contMDiff_subtype_val.comp ((φ i).contMDiff.comp hexp)
  have hval : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (Subtype.val : (𝓡∂ 2).boundary S → S) :=
    Manifold.BoundaryChart.contMDiff_subtypeVal (n := 2) cs hcs
  refine ⟨n, fun i t => (f i t : S), fun i => ⟨hval.comp (hfs i), fun t => ⟨?_, (f i t).2, ?_⟩⟩,
    fun x hx => ?_⟩
  · show ((φ i (Circle.exp (2 * π * (t + 1)))).1 : S) = _
    rw [mul_add, mul_one, Circle.exp_add_two_pi]
  · -- the velocity along the boundary
    set z := Circle.exp (2 * π * t) with hz
    set v : EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ) (𝓡 1) (f i) t (1 : ℝ) with hv
    have hvel : (show EuclideanSpace ℝ (Fin 2) from
        mfderiv 𝓘(ℝ) (𝓡∂ 2) (Subtype.val ∘ f i) t (1 : ℝ)) 1 =
        v 0 := by
      rw [mfderiv_comp t (hval.mdifferentiableAt (by simp))
          ((hfs i).mdifferentiableAt (by simp))]
      refine (congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 1)
        (Manifold.BoundaryChart.mfderiv_subtypeVal cs hcs (f i t) v)).trans ?_
      simp [Manifold.BoundaryStatement.insertZero]
    obtain ⟨A, hA, hAo⟩ := hφ i z
    set A' : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) := A with hA'
    have hvA : v = (2 * π) • A' (Surface.circleTangent z) := by
      have h1 := mfderiv_comp t ((φ i).contMDiff.mdifferentiableAt (x := z) (by simp))
        (hexp.mdifferentiableAt (by simp) : MDifferentiableAt 𝓘(ℝ) (𝓡 1)
          (fun t : ℝ => Circle.exp (2 * π * t)) t)
      have h2 := mfderiv_comp t
        ((contMDiff_subtype_val (n := ∞) (U := U i)).mdifferentiableAt (by simp))
        (((φ i).contMDiff.comp hexp).mdifferentiableAt (by simp) : MDifferentiableAt 𝓘(ℝ) (𝓡 1)
          (φ i ∘ fun t : ℝ => Circle.exp (2 * π * t)) t)
      have h3 : (mfderiv 𝓘(ℝ) (𝓡 1) (fun t : ℝ => Circle.exp (2 * π * t)) t (1 : ℝ) :
          EuclideanSpace ℝ (Fin 1)) = (2 * π) • Manifold.circleExpVelocity (2 * π * t) := by
        have hlin' : HasFDerivAt (fun s : ℝ => 2 * π * s)
            (ContinuousLinearMap.toSpanSingleton ℝ (2 * π)) t := by
          refine HasDerivAt.hasFDerivAt ?_
          simpa using (hasDerivAt_id t).const_mul (2 * π)
        rw [show (fun t : ℝ => Circle.exp (2 * π * t)) =
            Circle.exp ∘ fun s : ℝ => 2 * π * s from rfl,
          ((Manifold.mdifferentiableAt_circleExp _).hasMFDerivAt.comp t
            hlin'.hasMFDerivAt).mfderiv]
        refine Eq.trans ?_ (Manifold.mfderiv_circleExp_apply _ (2 * π))
        show mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp _
          (ContinuousLinearMap.toSpanSingleton ℝ (2 * π) (1 : ℝ)) = _
        rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
      have h4 : (Surface.circleTangent z : EuclideanSpace ℝ (Fin 1)) =
          Manifold.circleExpVelocity (2 * π * t) :=
        (Surface.circleTangent_exp _).trans (one_smul _ _)
      rw [hv, show f i = Subtype.val ∘ (φ i ∘ fun t : ℝ => Circle.exp (2 * π * t)) from rfl,
        h2, h1, Manifold.mfderiv_opens_subtype_val]
      refine Eq.trans ?_ (map_smul A' (2 * π) _)
      rw [h4, ← h3]
      exact (hA _).symm
    have hb : @Eq (_root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))))) (oM.toFun (f i t))
        (((Surface.circleFrame z).map A').reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)).orientation := by
      refine hAo.symm.trans ?_
      simp [Surface.circleOrientation, hA']
      rfl
    have hA0 : 0 < (A' (Surface.circleTangent z)) 0 := by
      have h := hb.symm.trans (hpos (f i t))
      rw [hw', eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_reindex, Basis.coe_reindex,
        Function.comp_assoc] at h
      simp [Basis.det_apply, Basis.toMatrix_apply] at h
      rwa [show ((Surface.circleFrame z).map A') 0 = A' (Surface.circleTangent z) from
        congrArg A' (Surface.circleFrame_apply z 0)] at h
    have := mfderiv_boundary_curve (hval.comp (hfs i)) (fun u => (f i u).2) t
    have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 1) this
    simp only [PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul, mul_one] at h1
    show 0 < BorderedRiemannSurface.boundarySpeed (Subtype.val ∘ f i) univ t
    rw [← h1]
    refine lt_of_lt_of_eq ?_ hvel.symm
    rw [hvA]
    simpa using mul_pos (by positivity : (0 : ℝ) < 2 * π) hA0
  · -- each point once
    set x' : (𝓡∂ 2).boundary S := ⟨x, hx⟩
    have hi : x' ∈ U (q x') := (hcomp _ _).2 rfl
    obtain ⟨s, hs⟩ := Circle.exp_surjective ((φ (q x')).symm ⟨x', hi⟩)
    have hpi : (0 : ℝ) < 2 * π := by positivity
    refine ⟨(q x', Int.fract (s / (2 * π))), ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩,
      fun ⟨j, τ⟩ ⟨hτ, hjτ⟩ => ?_⟩
    · have e : Circle.exp (2 * π * Int.fract (s / (2 * π))) = Circle.exp s :=
        Circle.exp_eq_exp.2 ⟨-⌊s / (2 * π)⌋, by
          rw [Int.fract]; push_cast; field_simp; ring⟩
      show ((φ (q x') _).1 : S) = x
      rw [e, hs, (φ (q x')).apply_symm_apply]
    · have hjx : (φ j (Circle.exp (2 * π * τ))).1 = x' := Subtype.ext hjτ
      have hj : q x' = j := (hcomp _ _).1 (hjx ▸ (φ j (Circle.exp (2 * π * τ))).2)
      subst hj
      have e : Circle.exp (2 * π * τ) = Circle.exp s := by
        rw [hs, ← (φ (q x')).symm_apply_apply (Circle.exp (2 * π * τ))]
        exact congrArg _ (Subtype.ext hjx)
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e
      have hτ' : τ = s / (2 * π) + m := by field_simp; linarith
      refine Prod.ext rfl ?_
      show τ = Int.fract (s / (2 * π))
      rw [← Int.fract_add_intCast (s / (2 * π)) m, ← hτ', Int.fract_eq_self.2 hτ]

end SkeinsOnBranes

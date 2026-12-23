/-
A connection made flat in given coframes.
-/
import Canon.Lemmas.Manifold.CornerNumber.Agreement
import Canon.Lemmas.Manifold.CornerNumber.CoframeFamily

/-!
# A connection made flat in given coframes

A connection is flat in a coframe at a point if the vector fields with constant components in the
coframe have covariant derivative zero there.

Let two coframes be given on open subsets of a compact four-manifold, agreeing where both are
defined.  Near a closed subset of the union there is a connection that is flat in them.  If a
connection is flat in them on an open region, then it can be changed off the region so that it is
flat there too, and the Pontryagin form of the new connection is that of the old one on the region,
and zero off it.

## Main definitions

* `Manifold.IsFlatAt cov Φ x`.

## Main results

* `Manifold.exists_tangentData_flat`, `Manifold.exists_connection_flat`.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- The values of a smooth frame on a constant vector form a smooth vector field. -/
theorem IsSmoothFrameAt.mdifferentiableAt_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {Ψ : M → P →L[ℝ] E} {x : M}
    (h : IsSmoothFrameAt I Ψ x) (c : P) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => Bundle.TotalSpace.mk' E y (show TangentSpace I y from Ψ y c)) x := by
  refine ContMDiffAt.mdifferentiableAt (n := ∞) ?_ (by simp)
  rw [Bundle.contMDiffAt_section]
  exact (ContinuousLinearMap.apply ℝ E c).contMDiff.contMDiffAt.comp x h

variable {W : Type} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 3))) W]
  [IsManifold boundingCorners ∞ W]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {cov cov' : CovariantDerivative boundingCorners BoundingModel
    (fun x : W => TangentSpace boundingCorners x)}
  {U V : Set W} {Φ Ψ : W → BoundingModel →L[ℝ] P} {x : W}

/-- The connection is flat at `x` in the coframe `Φ`: the fields with constant components in it have
covariant derivative zero there. -/
def IsFlatAt (cov : CovariantDerivative boundingCorners BoundingModel
      (fun x : W => TangentSpace boundingCorners x)) (Φ : W → BoundingModel →L[ℝ] P) (x : W) :
    Prop :=
  ∀ (c : P) (s : (y : W) → TangentSpace boundingCorners y),
    (∀ᶠ y in 𝓝 x, Φ y (s y) = c) → cov s x = 0

/-- Two connections that are flat in a coframe agree. -/
theorem IsFlatAt.agree (hU : IsOpen U) (hΦ : IsCoframeOn boundingCorners Φ U) (hx : x ∈ U)
    (h : IsFlatAt cov Φ x) (h' : IsFlatAt cov' Φ x) : ConnectionsAgreeAt cov cov' x := by
  have hc (c : P) : ∀ᶠ y in 𝓝 x, Φ y ((Φ y).inverse c) = c := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hΦ y hy).2.2.self_apply_inverse c
  refine ConnectionsAgreeAt.of_frame (ι := P)
    (fun c => (hΦ x hx).2.1.mdifferentiableAt_apply c) ?_ fun c => ?_
  · exact Submodule.eq_top_iff'.2 fun v =>
      Submodule.subset_span ⟨Φ x v, (hΦ x hx).2.2.inverse_apply_self v⟩
  · exact (h c _ (hc c)).trans (h' c _ (hc c)).symm

/-- A connection that agrees with one that is flat in a coframe is flat in it. -/
theorem IsFlatAt.of_agree (hU : IsOpen U) (hΦ : IsCoframeOn boundingCorners Φ U) (hx : x ∈ U)
    (h : IsFlatAt cov Φ x) (h' : ConnectionsAgreeAt cov' cov x) : IsFlatAt cov' Φ x := by
  intro c s hs
  refine (h' s (((hΦ x hx).2.1.mdifferentiableAt_apply c).congr_of_eventuallyEq ?_)).trans
    (h c s hs)
  filter_upwards [hs, hU.mem_nhds hx] with y hy hyU
  refine congrArg (Bundle.TotalSpace.mk' BoundingModel y) ?_
  rw [← hy]
  exact ((hΦ y hyU).2.2.inverse_apply_self _).symm

/-- Data split by a coframe near a point are flat there. -/
theorem TangentData.isFlatAt_of_split {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : TangentData boundingCorners W (P × F)}
    (hD : ∀ᶠ y in 𝓝 x, D.incl y = (ContinuousLinearMap.inl ℝ P F).comp (Φ y)) :
    IsFlatAt D.connection Φ x := by
  intro c s hs
  have h {y : W} (h1 : D.incl y = (ContinuousLinearMap.inl ℝ P F).comp (Φ y))
      (h2 : Φ y (s y) = c) : D.image s y = (c, 0) := by
    show D.incl y (show BoundingModel from s y) = (c, 0)
    rw [h1]
    exact congrArg (ContinuousLinearMap.inl ℝ P F) h2
  refine D.connection_eq_zero ?_
  filter_upwards [hD, hs] with y h1 h2
  rw [h h1 h2, h hD.self_of_nhds hs.self_of_nhds]

variable [T2Space W] [CompactSpace W] [FiniteDimensional ℝ P]

/-- **Data flat in two coframes** near a closed subset of the union of their domains. -/
theorem exists_tangentData_flat (hU : IsOpen U) (hV : IsOpen V)
    (hΦ : IsCoframeOn boundingCorners Φ U) (hΨ : IsCoframeOn boundingCorners Ψ V)
    (hag : ∀ x ∈ U, x ∈ V → Φ x = Ψ x) {C : Set W} (hC : IsClosed C) (hCU : C ⊆ U ∪ V) :
    ∃ (n : ℕ) (D : TangentData boundingCorners W (P × (Fin n → BoundingModel))) (O : Set W),
      IsOpen O ∧ C ⊆ O ∧ O ⊆ U ∪ V ∧ (∀ x ∈ O, D.form x = 0) ∧
      (∀ x ∈ O, x ∈ U → IsFlatAt D.connection Φ x) ∧
      ∀ x ∈ O, x ∈ V → IsFlatAt D.connection Ψ x := by
  obtain ⟨n, D, hD⟩ := exists_tangentData_of_coframes (ι := Bool) (U := fun i => cond i U V)
    (Φ := fun i => cond i Φ Ψ) (Bool.forall_bool.2 ⟨hV, hU⟩) (Bool.forall_bool.2 ⟨hΨ, hΦ⟩)
    (Bool.forall_bool.2 ⟨Bool.forall_bool.2 ⟨fun _ _ _ => rfl, fun x hx hx' => (hag x hx' hx).symm⟩,
      Bool.forall_bool.2 ⟨fun x hx hx' => hag x hx hx', fun _ _ _ => rfl⟩⟩) hC
    (fun x hx => mem_iUnion.2 ((hCU hx).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩))
  obtain ⟨O, hO, hCO, hgood⟩ := eventually_nhdsSet_iff_exists.1 hD
  have hform (i : Bool) (hi : IsOpen (cond i U V)) {x : W} (hx : x ∈ O) (hxi : x ∈ cond i U V)
      (hinv : ∀ y ∈ cond i U V, (cond i Φ Ψ y).IsInvertible) : D.form x = 0 := by
    have h (y : W) (hy : y ∈ O ∧ y ∈ cond i U V) : D.projector y =
        (ContinuousLinearMap.inl ℝ P (Fin n → BoundingModel)).comp
          (ContinuousLinearMap.fst ℝ P (Fin n → BoundingModel)) := by
      show (D.incl y).comp (D.proj y) = _
      rw [(hgood y hy.1 i hy.2).1, (hgood y hy.1 i hy.2).2]
      exact ContinuousLinearMap.ext fun v =>
        congrArg (ContinuousLinearMap.inl ℝ P (Fin n → BoundingModel))
          ((hinv y hy.2).self_apply_inverse v.1)
    refine D.form_eq_zero_of_eventually_eq ?_
    filter_upwards [hO.mem_nhds hx, hi.mem_nhds hxi] with y hy hyi
    rw [h y ⟨hy, hyi⟩, h x ⟨hx, hxi⟩]
  refine ⟨n, D, O ∩ (U ∪ V), hO.inter (hU.union hV), subset_inter hCO hCU, inter_subset_right,
    ?_, fun x hx hxU => ?_, fun x hx hxV => ?_⟩
  · rintro x ⟨hx, hxU | hxV⟩
    · exact hform true hU hx hxU fun y hy => (hΦ y hy).2.2
    · exact hform false hV hx hxV fun y hy => (hΨ y hy).2.2
  · refine TangentData.isFlatAt_of_split ?_
    filter_upwards [hO.mem_nhds hx.1, hU.mem_nhds hxU] with y hy hyU
    exact (hgood y hy true hyU).1
  · refine TangentData.isFlatAt_of_split ?_
    filter_upwards [hO.mem_nhds hx.1, hV.mem_nhds hxV] with y hy hyV
    exact (hgood y hy false hyV).1

open scoped Classical in
/-- **A connection made flat in two coframes** off an open region. -/
theorem exists_connection_flat (hU : IsOpen U) (hV : IsOpen V)
    (hΦ : IsCoframeOn boundingCorners Φ U) (hΨ : IsCoframeOn boundingCorners Ψ V)
    (hag : ∀ x ∈ U, x ∈ V → Φ x = Ψ x) {R C : Set W} (hR : IsOpen R) (hC : IsClosed C)
    (hRC : Rᶜ ⊆ C) (hCU : C ⊆ U ∪ V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hcovU : ∀ x ∈ U, x ∈ R → IsFlatAt cov Φ x) (hcovV : ∀ x ∈ V, x ∈ R → IsFlatAt cov Ψ x) :
    ∃ cov' : CovariantDerivative boundingCorners BoundingModel
        (fun x : W => TangentSpace boundingCorners x),
      CovariantDerivative.ContMDiffCovariantDerivative cov' ∞ ∧
      pontryaginForm cov' = R.piecewise (pontryaginForm cov) 0 ∧
      ∀ x ∈ U, x ∈ C → IsFlatAt cov' Φ x := by
  obtain ⟨n, D, O, hO, hCO, hOU, h0, hDΦ, hDΨ⟩ := exists_tangentData_flat hU hV hΦ hΨ hag hC hCU
  obtain ⟨cov', hcov', -, hon, hform, hform0⟩ := exists_connection_flattened hcov D
    hR.isClosed_compl hO (hRC.trans hCO) h0 fun x hx => by
      rcases hOU hx.1 with hxU | hxV
      · exact (hcovU x hxU (not_not.1 hx.2)).agree hU hΦ hxU (hDΦ x hx.1 hxU)
      · exact (hcovV x hxV (not_not.1 hx.2)).agree hV hΨ hxV (hDΨ x hx.1 hxV)
  refine ⟨cov', hcov', funext fun x => ?_, fun x hxU hxC =>
    (hDΦ x (hCO hxC) hxU).of_agree hU hΦ hxU (hon x (hCO hxC))⟩
  by_cases hx : x ∈ R
  · exact (hform x (not_not_intro hx)).trans (piecewise_eq_of_mem _ _ _ hx).symm
  · exact (hform0 x hx).trans (piecewise_eq_of_notMem R (pontryaginForm cov) 0 hx).symm

end Manifold

end

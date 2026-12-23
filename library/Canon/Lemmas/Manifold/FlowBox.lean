/-
Flow boxes of smooth vector fields.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.SmoothFlow
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Flow boxes

Near a point at which it is not zero, a smooth vector field is the derivative along the last
coordinate, in suitable coordinates.

## Main results

* `Manifold.exists_flowBox_of_equiv`: coordinates with a given differential at the point.
* `Manifold.exists_flowBox`: coordinates on a ball.
-/

open Filter Function Metric Module Set Topology
open scoped ContDiff Manifold

namespace Manifold

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {x : M}

/-- Near a point at which its field is not zero a flow is straight in coordinates, whose
differential at the point may be prescribed. -/
theorem exists_flowBox_of_equiv {Θ : ℝ → M → M}
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (h0 : ∀ x, Θ 0 x = x) (hX : ∀ x, IsMIntegralCurve (fun t => Θ t x) X) {A : (F × ℝ) ≃L[ℝ] E}
    (hA : A (0, 1) = X x) :
    ∃ (e : PartialDiffeomorph 𝓘(ℝ, F × ℝ) 𝓘(ℝ, E) (F × ℝ) M ∞) (σ : F → M), 0 ∈ e.source ∧
      e 0 = x ∧ (∀ p ∈ e.source, e p = Θ p.2 (σ p.1)) ∧
      mfderiv 𝓘(ℝ, F × ℝ) 𝓘(ℝ, E) e 0 = (A : F × ℝ →L[ℝ] E) := by
  let φ := extChartAt 𝓘(ℝ, E) x
  obtain ⟨B, hB⟩ : ∃ B : E ≃L[ℝ] E, (B : E →L[ℝ] E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ x) := by
    have h1 := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, E)) (mem_extChartAt_target x)
    rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h1
    exact h1
  -- the slice
  let L : F →L[ℝ] E := (A.trans B.symm : (F × ℝ) →L[ℝ] E).comp (.inl ℝ F ℝ)
  let σ (w : F) : M := φ.symm (φ x + L w)
  let f (p : F × ℝ) : M := Θ p.2 (σ p.1)
  have hL0 : φ x + L 0 = φ x := by rw [map_zero, add_zero]
  have hσ : ∀ᶠ w in 𝓝 (0 : F), ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ σ w := by
    have h1 : φ.target ∈ 𝓝 (φ x + L 0) := by
      rw [hL0]
      exact extChartAt_target_mem_nhds x
    filter_upwards [(continuous_const.add L.continuous).continuousAt.eventually
      (eventually_mem_nhds_iff.2 h1)] with w hw
    exact ((contMDiffOn_extChartAt_symm x).contMDiffAt hw).comp w
      (contDiff_const.add L.contDiff).contMDiff.contMDiffAt
  have hσ0 : σ 0 = x := (congrArg φ.symm hL0).trans (extChartAt_to_inv x)
  have hσd : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, E) σ 0 ((B : E →L[ℝ] E).comp L) := by
    have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ x + L 0) (B : E →L[ℝ] E) := by
      rw [hL0, hB]
      exact (((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
        (extChartAt_target_mem_nhds x)).mdifferentiableAt (by simp)).hasMFDerivAt
    exact h1.comp 0 (L.hasFDerivAt.const_add (φ x)).hasMFDerivAt
  have hf : ∀ᶠ p in 𝓝 (0 : F × ℝ), ContMDiffAt 𝓘(ℝ, F × ℝ) 𝓘(ℝ, E) ∞ f p := by
    filter_upwards [continuous_fst.tendsto' (0 : F × ℝ) 0 rfl |>.eventually hσ] with p hp
    exact hΘ.contMDiffAt.comp p (contDiff_snd.contMDiff.contMDiffAt.prodMk
      (hp.comp p contDiff_fst.contMDiff.contMDiffAt))
  have hf0 : f 0 = x := (h0 _).trans hσ0
  have hfd : mfderiv 𝓘(ℝ, F × ℝ) 𝓘(ℝ, E) f 0 = (A : F × ℝ →L[ℝ] E) := by
    have h1 := (hf.self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : f ∘ (fun w : F => (w, (0 : ℝ))) = σ := funext fun w => h0 _
    have h3 := hasMFDerivAt_unique (h2 ▸ HasMFDerivAt.comp (g := f) (0 : F) h1
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : F) (0 : ℝ)).hasMFDerivAt) hσd
    have h4 := hasMFDerivAt_unique (HasMFDerivAt.comp (g := f) (0 : ℝ) h1
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : F) (0 : ℝ)).hasMFDerivAt) (hX (σ 0) 0)
    let Y (y : M) : E := X y
    have h5 : Y (Θ 0 (σ 0)) = A (0, 1) := (congrArg Y hf0).trans hA.symm
    refine ContinuousLinearMap.prod_ext (h3.trans ?_) (ContinuousLinearMap.ext_ring ?_)
    · exact ContinuousLinearMap.ext fun w => B.apply_symm_apply (A (w, 0))
    · exact (DFunLike.congr_fun h4 (1 : ℝ)).trans ((one_smul ℝ (Y (Θ 0 (σ 0)))).trans h5)
  obtain ⟨e, he, heq⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint hf (by rw [hfd]; exact A.bijective)
  have heq' : e =ᶠ[𝓝 0] f := eventually_of_mem (e.open_source.mem_nhds he) fun p hp => (heq hp).symm
  exact ⟨e, σ, he, (heq he).symm.trans hf0, fun p hp => (heq hp).symm, heq'.mfderiv_eq.trans hfd⟩

/-- **Flow boxes**: near a point at which it is not zero, a smooth vector field on a closed manifold
is the derivative along the last coordinate, in coordinates on a ball. -/
theorem exists_flowBox [CompactSpace M] [T2Space M]
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M))
    (hx : X x ≠ 0) (hF : finrank ℝ F + 1 = finrank ℝ E) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ f : OpenPartialHomeomorph (F × ℝ) M, ContMDiffOn 𝓘(ℝ, F × ℝ) 𝓘(ℝ, E) ∞ f f.source ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F × ℝ) ∞ f.symm f.target ∧ (∃ r > 0, f.source = ball 0 r) ∧
      f 0 = x ∧ f.target ⊆ U ∧ ∀ p ∈ f.source,
        mfderiv 𝓘(ℝ, F × ℝ) 𝓘(ℝ, E) f p (0, 1) = X (f p) := by
  obtain ⟨Θ, hΘs, hΘ0, hΘ, -⟩ := exists_contMDiff_flow hX isCompact_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) fun x hx => (hx (mem_univ x)).elim
  let e₀ : (F × ℝ) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by simp [hF])
  obtain ⟨A, hA⟩ : ∃ A : E ≃L[ℝ] E, A (e₀ (0, 1)) = X x :=
    SeparatingDual.exists_continuousLinearEquiv_apply_eq (by simp) hx
  obtain ⟨e, σ, he, he0, heΘ, -⟩ := exists_flowBox_of_equiv hΘs hΘ0 hΘ (A := e₀.trans A) hA
  obtain ⟨r, hr, hre⟩ := Metric.mem_nhds_iff.1 (inter_mem (e.open_source.mem_nhds he)
    (((e.contMDiffOn_toFun.continuousOn).continuousAt (e.open_source.mem_nhds he)) (he0.symm ▸ hU)))
  let f := e.toOpenPartialHomeomorph.restrOpen (ball 0 r) isOpen_ball
  refine ⟨f, e.contMDiffOn_toFun.mono inter_subset_left,
    e.contMDiffOn_invFun.mono inter_subset_left, ⟨r, hr, inter_eq_right.2 fun p hp => (hre hp).1⟩,
    he0, fun y hy => ?_, fun p hp => ?_⟩
  · exact f.right_inv hy ▸ (hre (f.map_target hy).2).2
  · have h1 := (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hp.1)).mdifferentiableAt
      (by simp)
    have h2 : e ∘ (fun t : ℝ => (p.1, t)) =ᶠ[𝓝 p.2] fun t => Θ t (σ p.1) := by
      filter_upwards [(Continuous.prodMk_right p.1).tendsto p.2
        |>.eventually (e.open_source.mem_nhds hp.1)] with t ht using heΘ _ ht
    have h3 := hasMFDerivAt_unique (HasMFDerivAt.comp (g := e) p.2 h1.hasMFDerivAt
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2).hasMFDerivAt)
        ((hΘ (σ p.1) p.2).congr_of_eventuallyEq h2)
    let Y (y : M) : E := X y
    exact (DFunLike.congr_fun h3 (1 : ℝ)).trans ((one_smul ℝ (Y (Θ p.2 (σ p.1)))).trans
      (congrArg Y (heΘ p hp.1).symm))

end Manifold

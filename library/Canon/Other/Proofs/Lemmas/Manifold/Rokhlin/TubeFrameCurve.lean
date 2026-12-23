import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Blend
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Defs
import Canon.Other.Proofs.Lemmas.Manifold.SpinBall.TurnParity
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Lemmas.Manifold.SplitEquivOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgerySublink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnionPresentation
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Orientation

/-!
# The frames along the core of a tube

An oriented tube in a three-manifold carries the velocity of its core, the velocity across towards
the longitude and the remaining one to a closed curve of positive frames. For tubes that come from
space through a gluing it is a curve of frames of the core framed along the tube.

## Main results

* `Canon.IsOrientedTube.exists_coreFrames`
* `Canon.SpatialFramedLink.isFrameCurve_of_coreFrames`
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace Canon

open Link (tubeCover)

private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {K : Set M} {P : Circle × ℂ → M}

/-- An oriented tube gives a closed curve of positive frames along its core. -/
theorem IsOrientedTube.exists_coreFrames (hP : IsOrientedTube o K P) :
    ∃ γ : C(Circle, PositiveFrames o 3), ∀ t : ℝ,
      (γ (Circle.exp (2 * Real.pi * t))).1 0 =
          tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (P ∘ tubeCover) ⟨(t, 0), ((1 : ℝ), (0 : ℂ))⟩ ∧
        (γ (Circle.exp (2 * Real.pi * t))).1 1 =
          tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (P ∘ tubeCover) ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩ := by
  let R : V →L[ℝ] V :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi
        ![(2 * Real.pi) • EuclideanSpace.proj 0, EuclideanSpace.proj 1, EuclideanSpace.proj 2])
  set S : V →L[ℝ] ℝ × ℂ := ↑(UnknotTube.splitEquiv : V ≃L[ℝ] ℝ × ℂ)
  set f : V → M := (P ∘ solidTorusCoord) ∘ R with hf
  have hfS : f = (P ∘ tubeCover) ∘ S := funext fun v => by
    simp [hf, S, R, solidTorusCoord, tubeCover, UnknotTube.splitEquiv]
  have hl : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (P ∘ tubeCover) := fun p =>
    (CircleSurgery.isLocalDiffeomorph_tubeCover p).comp _ _ (hP.isLocalDiffeomorph _)
  have hfc : ContMDiff (𝓡 3) (𝓡 3) ∞ f := by
    rw [hfS]
    exact hl.contMDiff.comp S.contDiff.contMDiff
  have hR : 0 < LinearMap.det R.toLinearMap := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, R, Real.pi_pos]
  have hpos : ∀ v, PreservesOrientationAt (standardOrientation 3) o f v := fun v => by
    refine (hP.preservesOrientationAt_coord (R v)).comp ?_ (hP.mdifferentiableAt_coord _)
      R.differentiableAt.mdifferentiableAt
    rw [GraphSplitting.preservesOrientationAt_iff_det_pos, R.fderiv]
    exact hR
  set T : V → V := fun v => v + EuclideanSpace.single 0 1
  have hT : f ∘ T = f := funext fun v => by
    simp only [hfS, comp_apply, T, map_add]
    refine congrArg P (Prod.ext ?_ (by simp [S, UnknotTube.splitEquiv, tubeCover, Complex.ext_iff]))
    simp [S, UnknotTube.splitEquiv, tubeCover, mul_add, Circle.exp_add]
  -- the frames
  have hfr : ∀ v, IsPositiveTangentFrame o fun i : Fin 3 =>
      tangentMap (𝓡 3) (𝓡 3) f ⟨v, EuclideanSpace.single i (1 : ℝ)⟩ := fun v =>
    ⟨f v, finrank_euclideanSpace_fin, fun i => rfl, isPositiveFrame_differential_single (hpos v)⟩
  let φ : ℝ → PositiveFrames o 3 := fun t =>
    ⟨_, hfr (t • EuclideanSpace.single 0 1)⟩
  have hφc : Continuous φ := by
    refine (continuous_pi fun i => (hfc.continuous_tangentMap (by simp)).comp ?_).subtype_mk _
    exact (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp
      ((continuous_id.smul continuous_const).prodMk continuous_const)
  have hper : Periodic φ 1 := fun t => by
    refine Subtype.ext (funext fun i => ?_)
    set v : V := t • EuclideanSpace.single 0 1
    have hd : MDifferentiableAt (𝓡 3) (𝓡 3) T v :=
      (differentiableAt_id.add_const _).mdifferentiableAt
    have h1 : tangentMap (𝓡 3) (𝓡 3) T ⟨v, EuclideanSpace.single i (1 : ℝ)⟩ =
        ⟨(t + 1) • EuclideanSpace.single 0 1, EuclideanSpace.single i (1 : ℝ)⟩ := by
      refine Bundle.TotalSpace.ext (by simp [tangentMap, T, v, add_smul]) (heq_of_eq ?_)
      show mfderiv (𝓡 3) (𝓡 3) T v _ = _
      rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
      rfl
    show tangentMap (𝓡 3) (𝓡 3) f ⟨(t + 1) • EuclideanSpace.single 0 1, _⟩ = _
    rw [← h1, ← tangentMap_comp_at _ ((hfc _).mdifferentiableAt (by simp)) hd, hT]
  obtain ⟨γ, hγ⟩ := SpinBall.exists_continuousMap_circle (S := Unit)
    ⟨fun p => φ p.2, hφc.comp continuous_snd⟩ fun _ => hper
  refine ⟨γ.comp ⟨fun z => ((), z), by fun_prop⟩, fun t => ?_⟩
  have hS : ∀ w, tangentMap (𝓡 3) (𝓡 3) f ⟨t • EuclideanSpace.single 0 1, w⟩ =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (P ∘ tubeCover) ⟨(t, 0), S w⟩ := fun w => by
    rw [hfS, tangentMap_comp_at _ ((hl.contMDiff _).mdifferentiableAt (by simp))
      S.differentiableAt.mdifferentiableAt]
    refine congrArg (tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (P ∘ tubeCover)) (Bundle.TotalSpace.ext
      (by simp [tangentMap, S, UnknotTube.splitEquiv, Complex.ext_iff]) (heq_of_eq ?_))
    show mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) S _ w = S w
    rw [mfderiv_eq_fderiv, S.fderiv]
    rfl
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hγ, φ]
  exact ⟨(hS _).trans (congrArg (fun w => tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (P ∘ tubeCover) ⟨(t, 0), w⟩)
      (Prod.ext (by simp [S, UnknotTube.splitEquiv])
        (Complex.ext (by simp [S, UnknotTube.splitEquiv])
        (by simp [S, UnknotTube.splitEquiv])))),
    (hS _).trans (congrArg (fun w => tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (P ∘ tubeCover) ⟨(t, 0), w⟩)
      (Prod.ext (by simp [S, UnknotTube.splitEquiv])
        (Complex.ext (by simp [S, UnknotTube.splitEquiv])
        (by simp [S, UnknotTube.splitEquiv]))))⟩

/-- The frames along the core of a tube from space are those of the core, framed along the
tube. -/
theorem SpatialFramedLink.isFrameCurve_of_coreFrames {F : SpatialFramedLink}
    {i : Fin F.numComponents} {h : V → M} {τ : Circle × ℂ → V}
    (hτ : ContDiff ℝ ∞ (τ ∘ tubeCover))
    (hh : ∀ t : ℝ, MDifferentiableAt (𝓡 3) (𝓡 3) h (τ (tubeCover (t, 0))))
    (hP : ∀ p, P p = h (τ p)) (hc : F.curve i = fun t => τ (tubeCover (t, 0)))
    (hv : F.framing i = fun t => fderiv ℝ (τ ∘ tubeCover) (t, 0) (0, 1))
    {γ : C(Circle, PositiveFrames o 3)}
    (hγ : ∀ t : ℝ, (γ (Circle.exp (2 * Real.pi * t))).1 0 =
          tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (P ∘ tubeCover) ⟨(t, 0), ((1 : ℝ), (0 : ℂ))⟩ ∧
        (γ (Circle.exp (2 * Real.pi * t))).1 1 =
          tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (P ∘ tubeCover) ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩) :
    F.IsFrameCurve h i γ := by
  intro t
  have hd : DifferentiableAt ℝ (τ ∘ tubeCover) ((t, 0) : ℝ × ℂ) :=
    hτ.differentiable (by simp) _
  have hvel : deriv (F.curve i) t = fderiv ℝ (τ ∘ tubeCover) (t, 0) ((1 : ℝ), (0 : ℂ)) := by
    rw [hc]
    exact (hd.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))).deriv
  have key : ∀ w, tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (P ∘ tubeCover) ⟨(t, 0), w⟩ =
      tangentMap 𝓘(ℝ, V) (𝓡 3) h ⟨F.curve i t, fderiv ℝ (τ ∘ tubeCover) (t, 0) w⟩ := fun w => by
    rw [show P ∘ tubeCover = h ∘ (τ ∘ tubeCover) from funext fun p => hP _,
      tangentMap_comp_at (g := h) (f := τ ∘ tubeCover) _ (hh t) hd.mdifferentiableAt]
    refine congrArg (tangentMap 𝓘(ℝ, V) (𝓡 3) h)
      (Bundle.TotalSpace.ext (congrFun hc t).symm (heq_of_eq ?_))
    show mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, V) (τ ∘ tubeCover) _ w = _
    rw [mfderiv_eq_fderiv]
    rfl
  obtain ⟨h₀, h₁⟩ := hγ t
  rw [h₀, h₁]
  refine ⟨(key _).trans ?_, (key _).trans ?_⟩
  · exact congrArg (fun w => tangentMap 𝓘(ℝ, V) (𝓡 3) h ⟨F.curve i t, w⟩) hvel.symm
  · exact congrArg (fun w => tangentMap 𝓘(ℝ, V) (𝓡 3) h ⟨F.curve i t, w⟩) (congrFun hv t).symm

end Canon

end

/-
Test fields as sections of the bundles of the linearised Seiberg-Witten equations.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombVelocity
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.LineCokernel
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Affine
import Canon.Lemmas.SeibergWitten.VortexSurface.Adjoint
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnVariation

/-!
# Test fields as sections on the cylinder

The pairs on the cylinder over a closed framed three-manifold are paths of triples on the slices.
Test fields correspond to smooth pairs with compact support, and the linearised Seiberg-Witten
equations of a path in temporal gauge are those of the test field.

## Main results

* `SeibergWitten.VortexSurface.isSmooth_section`, `SeibergWitten.VortexSurface.exists_isTestField`:
  test fields as pairs.
* `SeibergWitten.VortexSurface.pathHessian_one_eq`,
  `SeibergWitten.VortexSurface.pathEquiv_linearised`: the linearised equations.
* `SeibergWitten.VortexSurface.pathHessian_temporal`: test fields in temporal gauge.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs FurtherProofs.MonopoleKnot Set
open FarTopology.InstantonClosed (FrameFields systemApply)
open FurtherProofs.InstantonKnot (MetricFrame)
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- **The linearised equations in temporal gauge**, for a constant perturbation. -/
theorem pathHessian_one_eq {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hq : IsSmoothMap q)
    {a : MonopoleFloer.Field Y} (ha : q = fun _ => a) {z : ℝ → MonopoleFloer.Field Y} {t : ℝ}
    (hz : IsSmoothField (z t)) {V : ℝ → Y → SpinorPair}
    (hV : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ (V t)) (y : Y) :
    pathHessian he u 1 (fun t y => imQ ((z t).1 y)) (fun t => (z t).2) V t y =
      deriv (fun s => V s y) t +
        extendedSection (pairHessian he u q (z t) (extendedSection.symm (V t))) y := by
  have h1 := congrFun (coe_sliceOperator_of_eq_const (he := he) (u := u) ha hn hq hz
    (.mk he (V t) hV)) y
  rw [pathHessian_eq, one_smul, add_assoc]
  refine congrArg (_ + ·) (Eq.trans ?_ h1.symm)
  have h2 : (imQ ((z t).1 y)).im - ((1 * (imQ ((z t).1 y)).re : ℝ) : ℍ[ℝ]) = imQ ((z t).1 y) := by
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  rw [systemApply, systemApply, VortexLine.sliceTerm_eq_add (x := z t), fieldTerm, h2,
    FrameFields.coe_mk, add_assoc]

/-- The values of pairs on the cylinder and of sections on the slices. -/
theorem exists_forall_isometry (D : SliceDatum) : ∃ U : ℝ × D.Slice → SpinorPair ≃ₗᵢ[ℝ] PairSpace,
    ∀ c κ q, D.pathEquiv (c, κ) q = U q (extendedSection (c q.1, κ q.1) q.2) := by
  choose A hA using D.exists_isometry
  exact ⟨fun q => A q.2, fun c κ q => hA q.2 q.1 c κ⟩

variable {D : SliceDatum} {U : ℝ × D.Slice → SpinorPair ≃ₗᵢ[ℝ] PairSpace}

/-- The norm of sections on the cylinder. -/
theorem norm_eq_pathMean {f : Lp PairSpace 2 D.metric.cylinder.volume}
    {V : ℝ → D.Slice → SpinorPair} (hf : f =ᵐ[D.metric.cylinder.volume] fun q => U q (V q.1 q.2)) :
    ‖f‖ = pathMean D.frame V := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) D.Slice
  have h : D.metric.cylinder.volume = (volume : Measure ℝ).prod (frameVolume D.frame) :=
    MetricFrame.volume_cylinder D.metric
  rw [← Real.sqrt_sq (norm_nonneg f), PropertyP.norm_sq_eq_integral hf, pathMean, h]
  simp only [LinearIsometryEquiv.norm_map]

variable (hU : ∀ c κ q, D.pathEquiv (c, κ) q = U q (extendedSection (c q.1, κ q.1) q.2))
include hU

/-- A path of sections as a pair on the cylinder. -/
theorem pathEquiv_symm (V : ℝ → D.Slice → SpinorPair) :
    D.pathEquiv (fun t => (extendedSection.symm (V t)).1, fun t => (extendedSection.symm (V t)).2) =
      fun q => U q (V q.1 q.2) := by
  funext q
  rw [hU, Prod.mk.eta, LinearEquiv.apply_symm_apply]

/-- **Test fields** are smooth pairs with compact support. -/
theorem isSmooth_section {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) :
    D.spinc.pairs.IsSmooth (fun q => U q (V q.1 q.2)) ∧
      HasCompactSupport fun q : ℝ × D.Slice => U q (V q.1 q.2) := by
  rw [← pathEquiv_symm hU]
  refine ⟨SliceDatum.isSmooth_path.2 (isSmoothFamily_triple hV.1), hV.2.1.mono fun q hq h0 => hq ?_⟩
  rw [pathEquiv_symm hU]
  exact (congrArg (U q) h0).trans (map_zero _)

/-- **Smooth pairs with compact support** are test fields. -/
theorem exists_isTestField {w : ℝ × D.Slice → PairSpace} (hw : D.spinc.pairs.IsSmooth w)
    (hc : HasCompactSupport w) : ∃ V, IsTestField univ V ∧ w = fun q => U q (V q.1 q.2) := by
  obtain ⟨⟨c, κ⟩, rfl⟩ := D.pathEquiv.surjective w
  have h1 := funext (hU c κ)
  refine ⟨fun t => extendedSection (c t, κ t), ⟨(isSmoothFamily_extendedSection_iff
    (w := fun t => (c t, κ t))).2 (SliceDatum.isSmooth_path.1 hw), hc.mono fun q hq h0 => hq ?_,
      subset_univ _⟩, h1⟩
  exact (map_eq_zero_iff _ (U q).injective).1 ((hU c κ q).symm.trans h0)

/-- **The linearised equations of a path in temporal gauge**, for a constant perturbation, on smooth
sections. -/
theorem pathEquiv_linearised {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hq : IsSmoothMap q) {a : MonopoleFloer.Field D.Slice} (ha : q = fun _ => a)
    {z : ℝ → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z) {V : ℝ → D.Slice → SpinorPair}
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × D.Slice => V p.1 p.2)
    (p : ℝ × D.Slice) :
    let c (t : ℝ) := (extendedSection.symm (V t)).1
    let κ (t : ℝ) := (extendedSection.symm (V t)).2
    let r (t : ℝ) : Extended D.Slice := pairHessian D.isLocalFrameOn D.field q (z t) (c t, κ t)
    D.pathEquiv (fun t y => deriv (fun s => c s y) t + (r t).1 y,
      fun t => timeDeriv 1 κ t + (r t).2) p = U p (pathHessian D.isLocalFrameOn D.field 1
        (fun t y => imQ ((z t).1 y)) (fun t => (z t).2) V p.1 p.2) := by
  intro c κ r
  refine (hU _ _ p).trans (congrArg (U p) ?_)
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  have h2 (y : D.Slice) := hasDerivAt_components (v := V) (w := fun y => deriv (fun s => V s y) p.1)
    (IsSmoothFunctionFamily.differentiableAt hV y p.1).hasDerivAt
  have h3 (y : D.Slice) := hasDerivAt_timeDeriv (isSmoothFamily_triple hV).2 p.1 y
  rw [pathHessian_one_eq hn hq ha (isSmoothField_slice hz p.1)
    (IsSmoothFunctionFamily.contMDiff hV p.1)]
  have h4 : ((fun y => deriv (fun s => c s y) p.1, timeDeriv 1 κ p.1) : Extended D.Slice) =
      extendedSection.symm fun y => deriv (fun s => V s y) p.1 :=
    Prod.ext (funext fun y => (h2 y).1.deriv) (Prod.ext
      (funext fun y => (h3 y).1.unique (h2 y).2.1) (funext fun y => (h3 y).2.unique (h2 y).2.2))
  exact congrFun ((map_add extendedSection (_, _) _).trans (congrArg (· + _)
    ((congrArg extendedSection h4).trans (extendedSection.apply_symm_apply _)))) p.2

omit hU

/-- **The linearised equations in temporal gauge** on test fields. -/
theorem pathHessian_temporal {A φ : ℝ → D.Slice → ℍ[ℝ]} {γ : ℝ → D.Slice → ℝ}
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × D.Slice => γ p.1 p.2)
    (hγA : ∀ t p, deriv (fun s => γ s p) t = (A t p).re / 2) {V : ℝ → D.Slice → SpinorPair}
    (hV : IsTestField univ V) (s t : ℝ) (p : D.Slice) :
    let z (t : ℝ) : MonopoleFloer.Field D.Slice := gaugeField D.isLocalFrameOn D.field
      (fun p => Complex.exp (γ t p * Complex.I)) (fun p => imPart (A t p), φ t)
    pathHessian D.isLocalFrameOn D.field s (fun t p => imQ ((z t).1 p)) (fun t => (z t).2)
      (turnVariation D.isLocalFrameOn D.field γ V) t p = turnVariation D.isLocalFrameOn D.field γ
        (pathHessian D.isLocalFrameOn D.field s A φ V) t p := by
  intro z
  have h3 : (fun t p => imQ ((z t).1 p)) = fun t p => A t p - 2 * pathGradient D.frame γ t p := by
    funext t p
    have h4 : (A t p).re = 2 * deriv (fun s => γ s p) t := by
      rw [hγA, mul_div_cancel₀ _ two_ne_zero]
    simp only [z]
    rw [gaugeField_exp_fst (IsSmoothFunctionFamily.contMDiff hγ t), two_mul, ← two_smul ℝ,
      pathGradient_eq]
    generalize deriv (fun s => γ s p) t = s at *
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, imPart, h4]
  rw [h3]
  exact pathHessian_turnVariation D.field_ne_zero D.contMDiff_field hγ hV

end SeibergWitten.VortexSurface

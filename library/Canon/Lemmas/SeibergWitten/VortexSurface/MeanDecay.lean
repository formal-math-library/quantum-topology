/-
Solutions of the Seiberg-Witten equations on the product decay in mean square.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.ForcedDecay
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Affine
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Families
import Canon.Lemmas.SeibergWitten.VortexLine.ParityHessian
import Canon.Lemmas.SeibergWitten.VortexSurface.Adjoint
import Canon.Lemmas.SeibergWitten.VortexSurface.HessianRules
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowBounds

/-!
# Decay in mean square

Let a connection and a spinor on the product of the line with a closed three-manifold converge to a
monopole that is not degenerate. A square integrable variation that solves the Seiberg-Witten
equations up to a term that decays exponentially decays exponentially in mean square, since the
extended Hessian of the monopole is symmetric and bounded below.

## Main definition

* `SeibergWitten.VortexSurface.pathFields`: a path of sections in mean square.

## Main results

* `SeibergWitten.VortexSurface.hasDerivAt_pathFields`: its velocity.
* `SeibergWitten.VortexSurface.exists_integral_pathFields_le`: the decay.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs FurtherProofs.MonopoleKnot Set
open SeibergWitten.VortexLine SeibergWitten.LargeField
open FarTopology.InstantonClosed (FrameFields meanNorm systemApply)
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

section Paths

variable {P : Type} [NormedAddCommGroup P] [InnerProductSpace ℝ P] {V : ℝ → Y → P}
  (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, P) ∞ fun p : ℝ × Y => V p.1 p.2)

variable (he) in
/-- A smooth path of sections in the space with the norm in mean square. -/
def pathFields (t : ℝ) : FrameFields he P := .mk he (V t) (IsSmoothFunctionFamily.contMDiff hV t)

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Smooth paths are continuous in mean square. -/
theorem continuous_pathFields : Continuous (pathFields he hV) := by
  have := isLocallyFiniteMeasure_frameVolume he
  refine continuous_iff_continuousAt.2 fun t => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h1 : Continuous fun s => ∫ y, ‖V s y - V t y‖ ^ 2 ∂frameVolume e := by
    simpa using continuous_parametric_integral_of_continuous (μ := frameVolume e)
      (f := fun s y => ‖V s y - V t y‖ ^ 2) ((hV.continuous.sub
        ((IsSmoothFunctionFamily.contMDiff hV t).continuous.comp continuous_snd)).norm.fun_pow 2)
          isCompact_univ
  have h2 (s : ℝ) : ‖pathFields he hV s - pathFields he hV t‖ =
      √(∫ y, ‖V s y - V t y‖ ^ 2 ∂frameVolume e) := by
    rw [← Real.sqrt_sq (norm_nonneg (pathFields he hV s - _)), ← real_inner_self_eq_norm_sq,
      FrameFields.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    rfl
  simp only [h2]
  exact (Real.continuous_sqrt.comp h1).tendsto' t 0 (by simp)

/-- **The velocity of a smooth path** in mean square. -/
theorem hasDerivAt_pathFields [CompleteSpace P] (t : ℝ) : HasDerivAt (pathFields he hV)
    (pathFields he (V := fun t y => deriv (fun s => V s y) t) (IsSmoothFunctionFamily.deriv hV) t)
      t := by
  obtain ⟨g, hg, h⟩ := exists_quotient (f := fun p : ℝ × Y => V (t + p.1) p.2)
    (hV.comp ((contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd))
  have h0 (s : ℝ) (y : Y) : V (t + s) y = V t y + s • g (s, y) := by simpa using h s y
  refine (hasDerivAt_of_forall_eq_add_smul (f := pathFields he hV) (t := t)
    (continuous_pathFields (he := he) (V := fun s y => g (s, y)) hg) fun s =>
      FrameFields.ext' (funext fun y => h0 s y)).congr_deriv (FrameFields.ext' (funext fun y => ?_))
  exact (hasDerivAt_of_forall_eq_add_smul (f := fun s => V s y) (k := fun s => g (s, y))
    (hg.continuous.comp (.prodMk_left y)) fun s => h0 s y).deriv.symm

end Paths

variable {u : (y : Y) → TangentSpace (𝓡 3) y} {r : ℝ} {v b : Y → Fin 3 → ℝ}
  {x : MonopoleFloer.Field Y} {V : ℝ → Y → SpinorPair}
  (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)

/-- The linearised equations at a constant path. -/
theorem pathHessian_eq_sliceOperator
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hq : IsSmoothMap (perturbation v b r)) (hx : IsSmoothField x) (t : ℝ) (y : Y) :
    pathHessian he u 1 (fun _ y => imQ (x.1 y)) (fun _ => x.2) V t y =
      deriv (fun s => V s y) t + sliceOperator hn hq hx (pathFields he hV t) y := by
  have h1 := congrFun (coe_sliceOperator_of_eq_const (he := he) (u := u) rfl hn hq hx
    (pathFields he hV t)) y
  have h2 : (imQ (x.1 y)).im - ((1 * (imQ (x.1 y)).re : ℝ) : ℍ[ℝ]) = imQ (x.1 y) := by
    ext <;> simp [imQ_re]
  rw [pathHessian_eq, one_smul, add_assoc]
  refine congrArg (_ + ·) (Eq.trans ?_ h1.symm)
  rw [systemApply, systemApply, VortexLine.sliceTerm_eq_add (x := x), fieldTerm, h2, add_assoc]
  rfl

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [PreconnectedSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **Solutions decay in mean square** at an end where the connection and the spinor converge to a
monopole that is not degenerate. For `σ = -1` this is the lower end. -/
theorem exists_integral_pathFields_le (ht : IsTame he u (perturbation v b r))
    (hx : FurtherProofs.MonopoleKnot.IsMonopole he u (perturbation v b r) x)
    (hN : MonopoleFloer.IsNondegenerate he u (perturbation v b r) (blowUp e x))
    {A φ : ℝ → Y → ℍ[ℝ]} (hi : Integrable fun t => ‖pathFields he hV t‖ ^ 2) {δ C σ : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hσ : |σ| = 1)
    (hE : ∀ᶠ t in atTop, ∀ y, ‖pathHessian he u 1 A φ V (σ * t) y +
      pathQuadratic (direction he u y) (V (σ * t) y) (V (σ * t) y)‖ ≤ C * Real.exp (-(δ * t)))
    (h0 : ∀ η > 0, ∀ᶠ t in atTop, ∀ y, ‖A (σ * t) y - imQ (x.1 y)‖ ≤ η ∧
      ‖φ (σ * t) y - x.2 y‖ ≤ η ∧ ‖V (σ * t) y‖ ≤ η) :
    ∃ δ' > 0, ∀ L, ∃ C' R' : ℝ, ∀ t ≥ R', ∫ s in Icc (σ * t - L) (σ * t + L),
      ‖pathFields he hV s‖ ^ 2 ≤ C' * Real.exp (-(δ' * t)) := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨L, hL⟩ := exists_isGradientOf_gradient hu hu0 ht
  obtain ⟨B, hB⟩ := hx.exists_norm_le_sliceOperator hu hu0 ht hN
  set D := sliceOperator hn ht.smooth hx.smooth
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    simp at hσ2
  have hmp : MeasurePreserving (fun s : ℝ => σ * s) volume volume :=
    ⟨measurable_const_mul σ, by
      rw [Real.map_volume_mul_left hσ0, abs_inv, hσ, inv_one, ENNReal.ofReal_one, one_smul]⟩
  have hme : MeasurableEmbedding fun s : ℝ => σ * s := measurableEmbedding_mulLeft₀ hσ0
  have hi' := (hmp.integrable_comp_emb hme).2 hi
  have hH := contMDiff_pathHessian (he := he) (u := u) (A := fun _ y => imQ (x.1 y))
    (φ := fun _ => x.2) hu hu0 ((imQCLM.contMDiff.comp hx.smooth.1).comp contMDiff_snd)
      (hx.smooth.2.comp contMDiff_snd) hV 1
  have hD (t : ℝ) : pathFields he hH t = pathFields he (V := fun t y => deriv (fun s => V s y) t)
      (IsSmoothFunctionFamily.deriv hV) t + D (pathFields he hV t) :=
    FrameFields.ext' (funext fun y => pathHessian_eq_sliceOperator hV hn ht.smooth hx.smooth t y)
  have hDc : Continuous fun t => D (pathFields he hV t) := by
    have h1 (t : ℝ) := eq_sub_of_add_eq' (hD t).symm
    simp only [h1]
    exact (continuous_pathFields hH).sub (continuous_pathFields _)
  suffices h : ∃ δ' > 0, ∃ C' R' : ℝ, ∀ t ≥ R',
      ∫ s in Ioi t, ‖pathFields he hV (σ * s)‖ ^ 2 ≤ C' * Real.exp (-δ' * t) by
    obtain ⟨δ', hδ', C', R', h⟩ := h
    refine ⟨δ', hδ', fun L => ⟨C' * Real.exp (δ' * (L + 1)), R' + L + 1, fun t ht => ?_⟩⟩
    rw [← hmp.setIntegral_preimage_emb hme]
    refine (setIntegral_mono_set hi'.integrableOn (.of_forall fun s => sq_nonneg _)
      (LE.le.eventuallyLE fun s hs => ?_)).trans ((h (t - (L + 1)) (by linarith)).trans_eq ?_)
    · have h1 : |σ * (s - t)| ≤ L := by
        rw [mul_sub]
        exact abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [abs_mul, hσ, one_mul] at h1
      exact show t - (L + 1) < s by linarith [(abs_le.1 h1).1]
    · rw [mul_assoc, ← Real.exp_add]
      ring_nf
  refine InstantonKnot.exists_integral_le_exp_of_add (D := σ • D) (c := (|B| + 1)⁻¹) (δ := δ)
    (K := meanNorm e (fun _ => (1 : ℝ)) * C) (fun v w => ?_) (by positivity) (fun v => ?_)
    (u := fun s => pathFields he hV (σ * s))
    (fun s => ((hasDerivAt_pathFields hV (σ * s)).scomp s
      (by simpa using (hasDerivAt_id s).const_mul σ)))
    (((continuous_pathFields _).comp (continuous_const_mul σ)).const_smul σ)
    ((hDc.comp (continuous_const_mul σ)).const_smul σ) hi' hδ fun η hη => ?_
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right,
      isSymmetric_sliceOperator hn ht.smooth hx.smooth hL]
  · rw [LinearMap.smul_apply, norm_smul, Real.norm_eq_abs, hσ, one_mul,
      inv_mul_le_iff₀ (by positivity)]
    exact (hB v).trans (mul_le_mul_of_nonneg_right ((le_abs_self B).trans (by linarith))
      (norm_nonneg _))
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hE.and (h0 (η / 4) (by positivity)))
  refine ⟨R, fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hR t ht.le
  rw [LinearMap.smul_apply, ← smul_add, ← hD, norm_smul, Real.norm_eq_abs, hσ, one_mul,
    FrameFields.norm_eq, FrameFields.norm_eq]
  refine (meanNorm_le_add he (f := ⇑(pathFields he hH (σ * t))) (g := V (σ * t))
    (h := fun _ : Y => (1 : ℝ)) (IsSmoothFunctionFamily.contMDiff hV (σ * t)).continuous
    continuous_const hη.le (mul_nonneg hC (Real.exp_pos (-(δ * t))).le) fun y => ?_).trans_eq ?_
  · obtain ⟨h3, h4, h5⟩ := h2 y
    have hny := dotProduct_direction_self he u (hu0 y)
    have h6 : pathFields he hH (σ * t) y = (pathHessian he u 1 A φ V (σ * t) y +
        pathQuadratic (direction he u y) (V (σ * t) y) (V (σ * t) y)) -
        pathQuadratic (direction he u y) (V (σ * t) y) (V (σ * t) y) +
        fieldTerm 1 (direction he u y) (imQ (x.1 y) - A (σ * t) y) (x.2 y - φ (σ * t) y)
          (V (σ * t) y) := by
      rw [add_sub_cancel_right]
      exact pathHessian_eq_add A φ (fun _ y => imQ (x.1 y)) fun _ => x.2
    have h7 := norm_fieldTerm_le (.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) hny
      (imQ (x.1 y) - A (σ * t) y) (x.2 y - φ (σ * t) y) (V (σ * t) y)
    rw [norm_sub_rev, norm_sub_rev (imQ _)] at h7
    rw [h6, norm_one, mul_one]
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) h7).trans ?_)
    nlinarith [norm_nonneg (V (σ * t) y), h1 y,
      norm_pathQuadratic_le_mul hny (V (σ * t) y) (V (σ * t) y)]
  · rw [neg_mul]
    change _ = _ * meanNorm e (V (σ * t)) + _
    ring

end SeibergWitten.VortexSurface

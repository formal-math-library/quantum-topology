/-
Derivatives of paths of functions on a framed three-manifold along quaternions.
-/
import Canon.Lemmas.Manifold.FrameStokes
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.LocalAverage
import Canon.Lemmas.SeibergWitten.Compactness.FrameFamily
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebFrame

/-!
# Derivatives along quaternions

The derivatives `pathDeriv` on the product of the line with a framed three-manifold are the
differential on the tangent vectors `tangentVector`. At a zero of a section the derivative is in the
line bundle, and that of its multiple by a continuous function is the multiple.

## Main results

* `SeibergWitten.VortexSurface.pathDeriv_eq_mfderiv`: these derivatives as a differential.
* `SeibergWitten.VortexSurface.leftMul_tangentVector`: the almost complex structure.
* `SeibergWitten.VortexSurface.continuousAt_pathDeriv`: the derivatives are continuous.
* `SeibergWitten.VortexSurface.pathDeriv_eq_spinorSMul`: multiples of sections.
-/

open Asymptotics Complex Filter Manifold Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

section General

variable {E W W' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']

/-- The product rule at a zero: the other factor need only be continuous. -/
theorem hasFDerivWithinAt_clm_apply_of_eq_zero {f : E → W} {f' : E →L[ℝ] W} {L : E → W →L[ℝ] W'}
    {s : Set E} {x : E} (hf : HasFDerivWithinAt f f' s x) (h0 : f x = 0)
    (hL : ContinuousWithinAt L s x) :
    HasFDerivWithinAt (fun y => L y (f y)) ((L x).comp f') s x := by
  have h2 : (fun y => L y - L x) =o[𝓝[s] x] fun _ => (1 : ℝ) :=
    (isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hL)
  have h3 : f =O[𝓝[s] x] fun y => y - x := by simpa [h0] using hf.isBigO_sub
  have h1 : (fun y => (L y - L x) (f y)) =o[𝓝[s] x] fun y => y - x :=
    (IsBigO.of_bound 1 (.of_forall fun y => by simpa using (L y - L x).le_opNorm (f y))
      ).trans_isLittleO ((h2.norm_left.mul_isBigO h3.norm_norm).trans_isBigO
        (IsBigO.of_bound 1 (.of_forall fun y => by simp)))
  refine .of_isLittleO ((h1.add (((L x).isBigO_comp _ _).trans_isLittleO
    hf.isLittleO)).congr_left fun y => ?_)
  simp [h0]

variable {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M]

/-- The product rule at a zero of a function on a manifold. -/
theorem hasMFDerivAt_clm_apply_of_eq_zero {f : M → W} {x : M} {f' : TangentSpace I x →L[ℝ] W}
    (hf : HasMFDerivAt I 𝓘(ℝ, W) f x f') (h0 : f x = 0) {L : M → W →L[ℝ] W'}
    (hL : ContinuousAt L x) :
    HasMFDerivAt I 𝓘(ℝ, W') (fun y => L y (f y)) x ((L x).comp f') := by
  have h1 : (extChartAt I x).symm (extChartAt I x x) = x := extChartAt_to_inv x
  have h2 : ContinuousAt (fun y => L ((extChartAt I x).symm y)) (extChartAt I x x) :=
    ContinuousAt.comp (by rwa [h1]) (continuousAt_extChartAt_symm x)
  have h3 := hasFDerivWithinAt_clm_apply_of_eq_zero (f := f ∘ (extChartAt I x).symm) hf.2
    (by simpa only [Function.comp_apply, h1]) h2.continuousWithinAt
  rw [h1] at h3
  exact ⟨hL.clm_apply hf.1, h3⟩

end General

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {p : ℝ × Y}

/-- These derivatives as a differential. -/
theorem pathDeriv_eq_mfderiv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ → Y → W} {L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] W}
    (hf : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) (fun q : ℝ × Y => f q.1 q.2) p L)
    (h : ℍ[ℝ]) : pathDeriv e f p.1 p.2 h = L (tangentVector e p h) := by
  have h1 := mfderiv_prod_eq_add_apply hf.mdifferentiableAt (v := tangentVector e p h)
  rw [hf.mfderiv] at h1
  refine Eq.trans ?_ h1.symm
  set N : EuclideanSpace ℝ (Fin 3) →L[ℝ] W := mfderiv (𝓡 3) 𝓘(ℝ, W) (f p.1) p.2 with hN
  have h2 : N (h.imI • e 0 p.2 + h.imJ • e 1 p.2 + h.imK • e 2 p.2) =
      h.imI • N (e 0 p.2) + h.imJ • N (e 1 p.2) + h.imK • N (e 2 p.2) :=
    (map_add N _ _).trans (congrArg₂ _ ((map_add N _ _).trans (congrArg₂ _ (map_smul N _ _)
      (map_smul N _ _))) (map_smul N _ _))
  rw [pathDeriv, mfderiv_eq_fderiv, add_assoc, add_assoc]
  refine congrArg₂ (· + ·) ?_ (.trans ?_ h2.symm)
  · exact ((fderiv ℝ (fun s => f s p.2) p.1).map_smul h.re 1).symm.trans (congrArg _ (mul_one _))
  · rw [← add_assoc]
    rfl

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {σ τ : ℝ → Y → ℍ[ℝ]}

/-- Left multiplication by `v` on tangent vectors. -/
theorem leftMul_tangentVector (h : ℍ[ℝ]) :
    leftMul he v p.2 (tangentVector e p h) = tangentVector e p (imQ (v p.2) * h) := by
  have h1 : ((he.toBasisAt (mem_univ p.2)).repr (tangentVector e p h).2 : Fin 3 → ℝ) =
      ![h.imI, h.imJ, h.imK] := by
    have h2 : (tangentVector e p h).2 =
        (he.toBasisAt (mem_univ p.2)).equivFun.symm ![h.imI, h.imJ, h.imK] := by
      rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_three]
      simp only [he.toBasisAt_coe]
      rfl
    rw [h2]
    exact (he.toBasisAt (mem_univ p.2)).equivFun.apply_symm_apply _
  refine (leftMul_apply he v p.2 _).trans ?_
  simp only [h1]
  refine Prod.ext ?_ ?_
  · simp [tangentVector, imQ_re, imQ_imI, imQ_imJ, imQ_imK, dotProduct, Fin.sum_univ_three]
    ring
  · rw [Fin.sum_univ_three]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (· • e 0 p.2) ?_)
      (congrArg (· • e 1 p.2) ?_)) (congrArg (· • e 2 p.2) ?_) <;>
    · simp [tangentVector, imQ_re, imQ_imI, imQ_imJ, imQ_imK, cross_apply]
      ring

include he in
/-- The tangent vectors of the product. -/
theorem surjective_tangentVector : Function.Surjective (tangentVector e p) := by
  rintro ⟨a, b⟩
  set c := (he.toBasisAt (mem_univ p.2)).equivFun b
  refine ⟨⟨a, c 0, c 1, c 2⟩, Prod.ext rfl ?_⟩
  have h := (he.toBasisAt (mem_univ p.2)).sum_equivFun b
  rw [Fin.sum_univ_three] at h
  simp only [he.toBasisAt_coe] at h
  exact h

include he in
/-- The derivatives of a function that is smooth near a point are continuous there. -/
theorem continuousAt_pathDeriv [T2Space Y] [CompactSpace Y] {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f : ℝ → Y → W} (hf : ∀ᶠ q in 𝓝 p,
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ (fun q : ℝ × Y => f q.1 q.2) q) (h : ℍ[ℝ]) :
    ContinuousAt (fun q : ℝ × Y => pathDeriv e f q.1 q.2 h) p := by
  obtain ⟨F, hF, hFf⟩ := exists_contMDiff_eventuallyEq hf
  have h1 : Continuous fun q : ℝ × Y => pathDeriv e (fun t y => F (t, y)) q.1 q.2 h := by
    have h2 (k : Fin 3) :=
      (contMDiff_frameDeriv_family he k (F := fun t y => F (t, y)) hF).continuous
    have h3 : Continuous fun q : ℝ × Y => deriv (fun s => F (s, q.2)) q.1 :=
      (FurtherProofs.MonopoleKnot.IsSmoothFunctionFamily.deriv (u := fun t y => F (t, y))
        hF).continuous
    exact (((h3.const_smul _).add ((h2 0).const_smul _)).add ((h2 1).const_smul _)).add
      ((h2 2).const_smul _)
  refine h1.continuousAt.congr ?_
  filter_upwards [eventually_eventually_nhds.2 hFf, hf] with q h2 h3
  have h4 := (h3.mdifferentiableAt (by simp)).hasMFDerivAt
  rw [pathDeriv_eq_mfderiv (e := e) h4]
  exact pathDeriv_eq_mfderiv (e := e) (f := fun t y => F (t, y)) (h4.congr_of_eventuallyEq h2) h

/-- Complex multiplication is smooth. -/
theorem contDiff_spinorSMul :
    ContDiff ℝ ∞ fun p : (Fin 3 → ℝ) × ℂ × ℍ[ℝ] => spinorSMul p.1 p.2.1 p.2.2 := by
  have h1 : ContDiff ℝ ∞ fun p : (Fin 3 → ℝ) × ℂ × ℍ[ℝ] => p.2.1 := contDiff_snd.fst
  have h2 : ContDiff ℝ ∞ fun p : (Fin 3 → ℝ) × ℂ × ℍ[ℝ] => imQ p.1 :=
    imQCLM.contDiff.comp contDiff_fst
  have h3 : ContDiff ℝ ∞ fun p : (Fin 3 → ℝ) × ℂ × ℍ[ℝ] => (p.2.1.re : ℍ[ℝ]) :=
    (LinearMap.toContinuousLinearMap (Algebra.linearMap ℝ ℍ[ℝ])).contDiff.comp
      (reCLM.contDiff.comp h1)
  exact contDiff_snd.snd.mul (h3.sub ((imCLM.contDiff.comp h1).smul h2))

/-- Multiples of spinors are in the line bundle. -/
theorem imQ_mul_spinorSMul {w n : Fin 3 → ℝ} {a : ℍ[ℝ]} (h : imQ w * a = a * imQ n) (z : ℂ) :
    imQ w * spinorSMul n z a = spinorSMul n z a * imQ n := by
  rw [spinorSMul, ← mul_assoc, h, mul_assoc, mul_assoc]
  congr 1
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, Quaternion.coe_mul_eq_smul,
    Quaternion.mul_coe_eq_smul]

/-- At its zeros the derivative of a section is in the line bundle. -/
theorem imQ_mul_pathDeriv {v : ℝ → Y → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun q : ℝ × Y => v q.1 q.2)
    (hσ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun q : ℝ × Y => σ q.1 q.2) p)
    (hσv : ∀ᶠ q in 𝓝 p, imQ (v q.1 q.2) * σ q.1 q.2 = σ q.1 q.2 * imQ (direction he u q.2))
    (h0 : σ p.1 p.2 = 0) (h : ℍ[ℝ]) : imQ (v p.1 p.2) * pathDeriv e σ p.1 p.2 h =
      pathDeriv e σ p.1 p.2 h * imQ (direction he u p.2) := by
  set Λ : ℝ × Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun q => ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ (v q.1 q.2)) -
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (imQ (direction he u q.2))
  have hΛ : Continuous Λ :=
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).continuous.comp (imQCLM.continuous.comp hv.continuous)).sub
      ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.continuous.comp (imQCLM.continuous.comp
        (hn.continuous.comp continuous_snd)))
  have h1 := hasMFDerivAt_clm_apply_of_eq_zero hσ.hasMFDerivAt h0 hΛ.continuousAt
  have h2 : (fun q : ℝ × Y => Λ q (σ q.1 q.2)) =ᶠ[𝓝 p] fun _ => 0 :=
    hσv.mono fun q hq => sub_eq_zero.2 hq
  have h3 := hasMFDerivAt_unique h1 ((hasMFDerivAt_const (0 : ℍ[ℝ]) p).congr_of_eventuallyEq h2)
  have h4 := congrArg
    (fun L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ] => L (tangentVector e p h)) h3
  rw [pathDeriv_eq_mfderiv hσ.hasMFDerivAt]
  exact sub_eq_zero.1 h4

/-- The derivative of a section at a zero and that of its multiples. -/
theorem pathDeriv_eq_spinorSMul (hn : Continuous (direction he u)) {g : ℝ × Y → ℂ}
    (hτ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun q : ℝ × Y => τ q.1 q.2) p)
    (h0 : τ p.1 p.2 = 0) (hg : ContinuousAt g p)
    (h : ∀ᶠ q in 𝓝 p, σ q.1 q.2 = spinorSMul (direction he u q.2) (g q) (τ q.1 q.2)) (a : ℍ[ℝ]) :
    pathDeriv e σ p.1 p.2 a =
      spinorSMul (direction he u p.2) (g p) (pathDeriv e τ p.1 p.2 a) := by
  set Λ : ℝ × Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun q => (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip
    ((g q).re - (g q).im • imQ (direction he u q.2))
  have hΛ : ContinuousAt Λ p := by
    refine (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.continuous.continuousAt.comp ?_
    exact (Quaternion.continuous_coe.continuousAt.comp (continuous_re.continuousAt.comp hg)).sub
      ((continuous_im.continuousAt.comp hg).smul
        (imQCLM.continuous.comp (hn.comp continuous_snd)).continuousAt)
  have h1 := (hasMFDerivAt_clm_apply_of_eq_zero hτ.hasMFDerivAt h0 hΛ).congr_of_eventuallyEq
    (f₁ := fun q : ℝ × Y => σ q.1 q.2) h
  rw [pathDeriv_eq_mfderiv (e := e) h1, pathDeriv_eq_mfderiv (e := e) hτ.hasMFDerivAt]
  rfl

end SeibergWitten.VortexSurface

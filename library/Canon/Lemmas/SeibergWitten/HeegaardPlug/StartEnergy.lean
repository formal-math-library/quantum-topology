/-
The curvature of monopoles near approximate ones.
-/
import Canon.Lemmas.Manifold.FrameHodge.Primitive
import Canon.Lemmas.SeibergWitten.Cylinder.EndGeneric.ExactPerturbations
import Canon.Lemmas.SeibergWitten.LargeField.ZerosCurvature
import Canon.Lemmas.SeibergWitten.VortexSurface.ConstantPath
import Canon.Lemmas.SeibergWitten.VortexSurface.ErrorContinuity

/-!
# The curvature near an approximate monopole

A variation of an approximate solution of the Seiberg-Witten equations changes the integral of the
curvature against a one-form only by the mean of the variation, as the derivatives go to the
one-form. So for a monopole near an approximate one this integral is bounded by the error of the
latter and by the mass of its spinor where the one-form lives.

## Main result

* `SeibergWitten.VortexSurface.exists_abs_integral_starCurvature_le_of_support`
-/

open Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- The curvature of a connection near an approximate solution. -/
theorem starCurvature_eq_pathError {w a : Y → Fin 3 → ℝ} {A φ : Y → ℍ[ℝ]} {V : Y → SpinorPair}
    (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A) (hV : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V)
    (ha : ∀ y, A y - 2 * star (V y).fst = imQ (a y)) (t : ℝ) (y : Y) (k : Fin 3) :
    starCurvature he u a y k =
      2 * imPart (pathError he u (fun _ => w) (fun _ => A) (fun _ => φ) t y).fst k +
        (spinorVector (direction he u y) (φ y) - w y) k +
        2 * frameDeriv e k (fun y => (V y).fst.re) y +
          2 * frameCurl he (fun i y => imPart (V y).fst i) k y := by
  simp only [two_mul] at ha
  have hA1 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y => imPart (A y) := imVecCLM.contMDiff.comp hA
  have hV1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => (V y).fst :=
    (WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hV
  have hV2 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y => imPart (V y).fst :=
    imVecCLM.contMDiff.comp hV1
  have h2 : a = (fun y => imPart (A y)) + (2 : ℝ) • fun y => imPart (V y).fst := by
    funext y k
    have h3 := congrArg (fun q => imPart q k) (ha y)
    fin_cases k <;> simp [imPart, imQ_imI, imQ_imJ, imQ_imK] at h3 ⊢ <;> linarith
  have h3 : (fun y => (A y).re) = fun y => 2 * (V y).fst.re := by
    funext y
    have h3 := congrArg (fun q => q.re) (ha y)
    simp [imQ_re] at h3
    linarith
  have h4 : frameDeriv e k (fun y => (A y).re) y =
      2 * frameDeriv e k (fun y => (V y).fst.re) y := by
    have h4 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (V y).fst.re := by
      simpa [Function.comp_def, Quaternion.inner_def] using
        (innerSL ℝ (1 : ℍ[ℝ])).contMDiff.comp hV1
    rw [h3]
    exact congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] ℝ => L (e k y))
      ((h4.mdifferentiableAt (x := y) (by simp)).hasMFDerivAt.const_smul (2 : ℝ)).mfderiv
  have h5 (b : ℝ) (x : Fin 3 → ℝ) (q : ℍ[ℝ]) : imPart (b • (imQ x - q + imQ (w y))) k =
      b * (x k - imPart q k + w y k) := by
    fin_cases k <;> simp [imPart, imQ_imI, imQ_imJ, imQ_imK] <;> ring
  rw [h2]
  rw [starCurvature_eq_frameCurl_sub]
  refine (congrArg (· - _) (Cylinder.frameCurl_add_smul hA1 hV2 2 k y)).trans ?_
  have h6 : (pathError he u (fun _ => w) (fun _ => A) (fun _ => φ) t y).fst =
      (1 / 2 : ℝ) • (pathCurvature he u (fun _ => A) t y -
        φ y * imQ (direction he u y) * star (φ y) + imQ (w y)) := rfl
  have h7 (x : Fin 3 → ℝ) : imPart (imQ x) k = x k := by
    fin_cases k <;> simp [imPart, imQ_imI, imQ_imJ, imQ_imK]
  rw [h6, pathCurvature, ← imQ_spinorVector, h5, h7, deriv_const, h4,
    starCurvature_eq_frameCurl_sub, Pi.sub_apply]
  ring

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The mean of the length of a field is bounded by its mean square. -/
private theorem integral_norm_le {W : Type*} [NormedAddCommGroup W]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {F : Y → W}
    (hF : Continuous F) :
    ∫ y, ‖F y‖ ∂frameVolume e ≤ (frameVolume e).real univ + windowMean e (fun _ => F) 0 ^ 2 := by
  have := isFiniteMeasure_frameVolume he
  have hi {f : Y → ℝ} (hf : Continuous f) : Integrable f (frameVolume e) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [windowMean_const he hF, FarTopology.InstantonClosed.meanNorm_sq he hF]
  have h1 : ∫ y, (1 + ‖F y‖ ^ 2) ∂frameVolume e =
      (frameVolume e).real univ + ∫ y, ‖F y‖ ^ 2 ∂frameVolume e := by
    refine (integral_add (integrable_const _) (hi (hF.norm.pow 2))).trans ?_
    simp
  rw [← h1]
  exact integral_mono (hi hF.norm) (hi (continuous_const.add (hF.norm.pow 2))) fun y => by
    change ‖F y‖ ≤ 1 + ‖F y‖ ^ 2
    nlinarith [sq_nonneg (‖F y‖ - 1), norm_nonneg (F y)]

/-- Integrals against the length of a field. -/
private theorem abs_integral_le {W : Type*} [NormedAddCommGroup W]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {F : Y → W} (hF : Continuous F)
    {f : Y → ℝ} {C : ℝ} (h : ∀ y, |f y| ≤ C * ‖F y‖) :
    |∫ y, f y ∂frameVolume e| ≤ C * ∫ y, ‖F y‖ ∂frameVolume e := by
  have := isFiniteMeasure_frameVolume he
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (f := f) ((hF.norm.const_mul C).integrable_of_hasCompactSupport
    (.of_compactSpace _)) (.of_forall h)

variable [T2Space Y]

/-- The integral of the curvature near an approximate solution. -/
private theorem integral_starCurvature_eq
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {η : Y → Fin 3 → ℝ}
    (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η) {w a : Y → Fin 3 → ℝ} {A φ : Y → ℍ[ℝ]}
    {V : Y → SpinorPair} (hw : Continuous w) (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A)
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (hV : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V)
    (ha : ∀ y, A y - 2 * star (V y).fst = imQ (a y)) {E : Y → SpinorPair} (hE : Continuous E)
    (hEe : ∀ y, pathError he u (fun _ => w) (fun _ => A) (fun _ => φ) 0 y = E y) :
    ∫ y, η y ⬝ᵥ starCurvature he u a y ∂frameVolume e =
      ∫ y, η y ⬝ᵥ ((2 : ℝ) • imPart (E y).fst) ∂frameVolume e +
        ∫ y, η y ⬝ᵥ (spinorVector (direction he u y) (φ y) - w y) ∂frameVolume e -
          2 * ∫ y, (V y).fst.re * ∑ i, (frameDeriv e i (fun y => η y i) y +
            frameDivergence he i y * η y i) ∂frameVolume e +
            2 * ∫ y, ∑ k, imPart (V y).fst k * frameCurl he (fun i y => η y i) k y
              ∂frameVolume e := by
  have := isFiniteMeasure_frameVolume he
  have hs : Continuous fun y => spinorVector (direction he u y) (φ y) := continuous_pi fun k =>
    ((isSmoothFunctionFamily_spinorVector hdir
      (LargeField.isSmoothFunctionFamily_const hφ) k).contMDiff 0).continuous
  have hV1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => (V y).fst :=
    (WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hV
  have hV2 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y => imPart (V y).fst :=
    imVecCLM.contMDiff.comp hV1
  have hV3 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (V y).fst.re := by
    simpa [Function.comp_def, Quaternion.inner_def] using (innerSL ℝ (1 : ℍ[ℝ])).contMDiff.comp hV1
  have hi {f : Y → ℝ} (hf : Continuous f) : Integrable f (frameVolume e) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hE0 : Continuous fun y => imPart (E y).fst :=
    imVecCLM.continuous.comp ((WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).continuous.comp hE)
  obtain ⟨h2, h3⟩ := integral_sum_frameDeriv_mul_eq_neg he (c := η)
    (fun i => (contMDiff_pi_space.1 hη i).of_le (by simp)) hV3 (.of_compactSpace _)
  have h4 := FrameHodge.integral_sum_mul_frameCurl_comm he hη hV2
  have h5 : Continuous fun y => ∑ k, η y k * frameCurl he (fun i y => imPart (V y).fst i) k y :=
    hη.continuous.dotProduct (FrameHodge.contMDiff_frameCurl_pi he hV2).continuous
  have h6 : (fun y => η y ⬝ᵥ starCurvature he u a y) = fun y =>
      η y ⬝ᵥ ((2 : ℝ) • imPart (E y).fst) + η y ⬝ᵥ (spinorVector (direction he u y) (φ y) - w y) +
        2 * ∑ i, frameDeriv e i (fun y => (V y).fst.re) y * η y i +
          2 * ∑ k, η y k * frameCurl he (fun i y => imPart (V y).fst i) k y := by
    funext y
    simp only [dotProduct, starCurvature_eq_pathError hA hV ha 0 y (w := w) (φ := φ), hEe,
      Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
    ring
  have i1 : Integrable (fun y => η y ⬝ᵥ ((2 : ℝ) • imPart (E y).fst)) (frameVolume e) :=
    hi (hη.continuous.dotProduct (hE0.const_smul (2 : ℝ)))
  have i2 : Integrable (fun y => η y ⬝ᵥ (spinorVector (direction he u y) (φ y) - w y))
    (frameVolume e) := hi (hη.continuous.dotProduct (hs.sub hw))
  have h7 {f g h k : Y → ℝ} (hf : Integrable f (frameVolume e)) (hg : Integrable g (frameVolume e))
      (hh : Integrable h (frameVolume e)) (hk : Integrable k (frameVolume e)) :
      ∫ y, (f y + g y + 2 * h y + 2 * k y) ∂frameVolume e = ∫ y, f y ∂frameVolume e +
        ∫ y, g y ∂frameVolume e + 2 * ∫ y, h y ∂frameVolume e + 2 * ∫ y, k y ∂frameVolume e := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact (integral_add ((hf.add hg).add (hh.const_mul 2)) (hk.const_mul 2)).trans
      (congrArg (· + _) ((integral_add (hf.add hg) (hh.const_mul 2)).trans
        (congrArg (· + _) (integral_add hf hg))))
  rw [h6, h7 i1 i2 h2 (hi h5), h3, h4]
  ring

/-- **The curvature near an approximate solution** in the mean, against a one-form. -/
theorem exists_abs_integral_starCurvature_le_of_support
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {η : Y → Fin 3 → ℝ}
    (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η) {S : Set Y} (hηS : ∀ y ∉ S, η y = 0) :
    ∃ K, 0 ≤ K ∧ ∀ (w a : Y → Fin 3 → ℝ) (A φ : Y → ℍ[ℝ]) (V : Y → SpinorPair),
      Continuous w → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ → ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V →
      (∀ y, A y - 2 * star (V y).fst = imQ (a y)) →
        |∫ y, η y ⬝ᵥ starCurvature he u a y ∂frameVolume e| ≤
          K * (1 + ∫ y in S, ‖spinorVector (direction he u y) (φ y) - w y‖ ∂frameVolume e +
            windowMean e (pathError he u (fun _ => w) (fun _ => A) fun _ => φ) 0 ^ 2 +
              windowMean e (fun _ => V) 0 ^ 2) := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨d, hd'⟩ : ∃ d : Y → ℝ, ∀ y, ∑ i, (frameDeriv e i (fun y => η y i) y +
    frameDivergence he i y * η y i) = d y := ⟨_, fun _ => rfl⟩
  obtain ⟨c, hc'⟩ : ∃ c : Y → Fin 3 → ℝ, ∀ y k, frameCurl he (fun i y => η y i) k y = c y k :=
    ⟨fun y k => _, fun _ _ => rfl⟩
  have hd : Continuous d := by
    rw [← funext hd']
    exact continuous_finsetSum _ fun i _ =>
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i)
        (contMDiff_pi_space.1 hη i)).continuous.add
          ((continuous_frameDivergence he i).mul (contMDiff_pi_space.1 hη i).continuous)
  have hc : Continuous c := by
    rw [← funext fun y => funext (hc' y)]
    exact (FrameHodge.contMDiff_frameCurl_pi he hη).continuous
  obtain ⟨K, hK0, hK⟩ : ∃ K, 0 ≤ K ∧ ∀ y, ‖η y‖ ≤ K ∧ ‖d y‖ ≤ K ∧ ‖c y‖ ≤ K := by
    obtain ⟨K, hK0, hK⟩ := exists_norm_le_of_continuous (ι := Unit) fun _ =>
      (hη.continuous.prodMk (hd.prodMk hc))
    exact ⟨K, hK0, fun y => ⟨(norm_fst_le _).trans (hK () y), ((norm_fst_le _).trans
      (norm_snd_le _)).trans (hK () y), ((norm_snd_le _).trans (norm_snd_le _)).trans (hK () y)⟩⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (frameVolume e).real univ := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := hm ▸ measureReal_nonneg
  refine ⟨14 * K * (1 + m), by positivity, fun w a A φ V hw hA hφ hV ha => ?_⟩
  obtain ⟨E, hEe⟩ : ∃ E : Y → SpinorPair, ∀ t y,
      pathError he u (fun _ => w) (fun _ => A) (fun _ => φ) t y = E y :=
    ⟨pathError he u (fun _ => w) (fun _ => A) (fun _ => φ) 0, fun t y => by
      simp [pathError, pathCurvature, pathDirac]⟩
  have hE : Continuous E := by
    have h1 := continuous_pathError (he := he) (u := u) (w := fun _ => w) (A := fun _ => A)
      (φ := fun _ => φ) hdir (hw.comp continuous_snd) (hA.comp contMDiff_snd)
        (hφ.comp contMDiff_snd)
    simp only [hEe] at h1
    exact h1.comp (Continuous.prodMk_right (0 : ℝ))
  rw [integral_starCurvature_eq hdir hη hw hA hφ hV ha hE (hEe 0),
    show pathError he u (fun _ => w) (fun _ => A) (fun _ => φ) = fun _ => E from
      funext fun t => funext (hEe t)]
  simp only [hd', hc']
  have hs : Continuous fun y => spinorVector (direction he u y) (φ y) := continuous_pi fun k =>
    ((isSmoothFunctionFamily_spinorVector hdir
      (LargeField.isSmoothFunctionFamily_const hφ) k).contMDiff 0).continuous
  have hq (q : ℍ[ℝ]) : |q.re| ≤ ‖q‖ ∧ ‖imPart q‖ ≤ ‖q‖ := by
    have h1 : ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    refine ⟨abs_le_of_sq_le_sq (by nlinarith) (norm_nonneg q),
      (pi_norm_le_iff_of_nonneg (norm_nonneg q)).2 fun k => ?_⟩
    fin_cases k <;> exact abs_le_of_sq_le_sq (by simp [imPart]; nlinarith) (norm_nonneg q)
  have hfst (x : SpinorPair) : ‖x.fst‖ ≤ ‖x‖ := WithLp.norm_fst_le _ _
  have h1 : |∫ y, η y ⬝ᵥ ((2 : ℝ) • imPart (E y).fst) ∂frameVolume e| ≤
      6 * K * ∫ y, ‖E y‖ ∂frameVolume e := abs_integral_le he hE fun y => by
    refine (abs_dotProduct_le _ _).trans ?_
    rw [norm_smul, Real.norm_two]
    have h2 := mul_le_mul (hK y).1 ((hq (E y).fst).2.trans (hfst _)) (norm_nonneg _) hK0
    linarith
  have h2 : |∫ y, η y ⬝ᵥ (spinorVector (direction he u y) (φ y) - w y) ∂frameVolume e| ≤
      3 * K * ∫ y in S, ‖spinorVector (direction he u y) (φ y) - w y‖ ∂frameVolume e := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) fun y hy => by simp [hηS y hy],
      ← integral_const_mul]
    have hi : Continuous fun y => 3 * K * ‖spinorVector (direction he u y) (φ y) - w y‖ :=
      continuous_const.mul (hs.sub hw).norm
    refine norm_integral_le_of_norm_le
      (f := fun y => η y ⬝ᵥ (spinorVector (direction he u y) (φ y) - w y))
      (hi.integrable_of_hasCompactSupport (.of_compactSpace _)).integrableOn
      (ae_of_all _ fun y => (abs_dotProduct_le _ _).trans ?_)
    rw [mul_assoc]
    gcongr
    exact (hK y).1
  have h3 : |∫ y, (V y).fst.re * d y ∂frameVolume e| ≤ K * ∫ y, ‖V y‖ ∂frameVolume e :=
    abs_integral_le he hV.continuous fun y => by
      rw [abs_mul, mul_comm]
      exact mul_le_mul (hK y).2.1 ((hq _).1.trans (hfst _)) (abs_nonneg _) hK0
  have h4 : |∫ y, ∑ k, imPart (V y).fst k * c y k ∂frameVolume e| ≤
      3 * K * ∫ y, ‖V y‖ ∂frameVolume e := abs_integral_le he hV.continuous fun y => by
    refine (abs_dotProduct_le (imPart (V y).fst) (c y)).trans ?_
    have h2 := mul_le_mul ((hq (V y).fst).2.trans (hfst _)) (hK y).2.2 (norm_nonneg _)
      (norm_nonneg _)
    linarith
  have h5 := integral_norm_le he hE
  have h6 := integral_norm_le he hV.continuous
  rw [← hm] at h5 h6
  have h7 : 0 ≤ ∫ y in S, ‖spinorVector (direction he u y) (φ y) - w y‖ ∂frameVolume e :=
    integral_nonneg fun y => norm_nonneg _
  generalize ∫ y in S, ‖spinorVector (direction he u y) (φ y) - w y‖ ∂frameVolume e = s at *
  generalize ∫ y, ‖E y‖ ∂frameVolume e = e₁ at *
  generalize ∫ y, ‖V y‖ ∂frameVolume e = e₂ at *
  generalize windowMean e (fun _ => E) 0 = a₁ at *
  generalize windowMean e (fun _ => V) 0 = a₂ at *
  have h8 := mul_le_mul_of_nonneg_left h5 hK0
  have h9 := mul_le_mul_of_nonneg_left h6 hK0
  have h10 := mul_nonneg hK0 h7
  have h11 := mul_nonneg hK0 (sq_nonneg a₁)
  have h12 := mul_nonneg hK0 (sq_nonneg a₂)
  have h13 : 14 * K * (1 + m) * (1 + s + a₁ ^ 2 + a₂ ^ 2) = 14 * (K + K * m + K * s + K * a₁ ^ 2 +
      K * a₂ ^ 2 + m * (K * s) + m * (K * a₁ ^ 2) + m * (K * a₂ ^ 2)) := by ring
  rw [h13, abs_le]
  have := mul_nonneg hm0 h10
  have := mul_nonneg hm0 h11
  have := mul_nonneg hm0 h12
  have := mul_nonneg hK0 hm0
  rw [abs_le] at h1 h2 h3 h4
  constructor <;> linarith

end SeibergWitten.VortexSurface

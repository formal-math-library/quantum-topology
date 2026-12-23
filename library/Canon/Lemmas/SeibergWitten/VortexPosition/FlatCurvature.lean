/-
The curvature of a solution in flat coordinates near an elliptic orbit.
-/
import Canon.Lemmas.SeibergWitten.LargeField.LineCurvature
import Canon.Lemmas.SeibergWitten.VortexPosition.FlatTube
import Canon.Lemmas.SeibergWitten.VortexPosition.TubeLaplacian
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitSpinor

/-!
# The curvature in flat tubes

In the flat coordinates of a linear tube that turns with a constant speed, the frame is constant up
to a rotation of the discs and the line bundle of the first part of a spinor has a constant section.

## Main results

* `SeibergWitten.VortexLine.LinearTube.boxQuaternion_flatBox`: the frame.
* `SeibergWitten.VortexLine.LinearTube.connectionCurvature_flatBox`: the curvature of the line
  bundle.
-/

open Complex EmbeddedContact Manifold FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexSurface (orbitSpinor norm_orbitSpinor imQ_mul_orbitSpinor)
open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexLine.LinearTube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e} {ν : ℝ}
  {p : ℂ × ℂ}

theorem norm_exp_mul_snd (ν : ℝ) (p : ℂ × ℂ) : ‖exp (ν * p.1.im * I) * p.2‖ = ‖p.2‖ := by
  rw [norm_mul, ← ofReal_mul, norm_exp_ofReal_mul_I, one_mul]

/-- The flat coordinates and those of the tube. -/
theorem hasFDerivAt_tubePoint (ν : ℝ) (p : ℂ × ℂ) : HasFDerivAt
    (fun c : ℂ × ℂ => (c.1.im, exp (ν * c.1.im * I) * c.2))
    ((imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
      (exp (ν * p.1.im * I) • (ContinuousLinearMap.snd ℝ ℂ ℂ +
        (imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).smulRight (I * ν * p.2)))) p := by
  have h1 : HasFDerivAt (fun c : ℂ × ℂ => c.1.im) (imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) p :=
    (imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
  have h2 := ((((ofRealCLM.hasFDerivAt.comp p h1).const_mul (ν : ℂ)).mul_const I).cexp).mul
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  refine h1.prodMk (h2.congr_fderiv (ContinuousLinearMap.ext fun x => ?_))
  simp
  ring

/-- The flat coordinates are smooth. -/
theorem contMDiffOn_flatBox (T : LinearTube e) (ν : ℝ) :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (T.flatBox ν) {c | ‖c.2‖ < T.radius} := by
  have h1 : ContDiff ℝ ∞ fun c : ℂ × ℂ => c.1.im := imCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun c : ℂ × ℂ => (c.1.im, exp (ν * c.1.im * I) * c.2) :=
    h1.prodMk (((contDiff_const.mul (ofRealCLM.contDiff.comp h1)).mul contDiff_const).cexp.mul
      contDiff_snd)
  exact (reCLM.contDiff.comp contDiff_fst).contMDiff.contMDiffOn.prodMk
    (T.contMDiffOn.comp h2.contMDiff.contMDiffOn fun c hc => (norm_exp_mul_snd ν c).trans_lt hc)

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) (hp : ‖p.2‖ < T.radius)

include hν hp in
/-- **The frame in flat coordinates** is constant up to a rotation. -/
theorem boxQuaternion_flatBox (x : ℂ × ℂ) : (boxQuaternion he (T.flatBox ν) p x).re = x.1.re ∧
    (boxQuaternion he (T.flatBox ν) p x).imI = x.1.im ∧
    (boxQuaternion he (T.flatBox ν) p x).imJ = (exp (ν * p.1.im * I) * x.2).re ∧
    (boxQuaternion he (T.flatBox ν) p x).imK = (exp (ν * p.1.im * I) * x.2).im := by
  set E := exp (ν * p.1.im * I)
  have hp' : ‖E * p.2‖ < T.radius := (norm_exp_mul_snd ν p).trans_lt hp
  have h1 := mfderiv_comp p ((contMDiffAt hp').mdifferentiableAt (by simp))
    (hasFDerivAt_tubePoint ν p).differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, (hasFDerivAt_tubePoint ν p).fderiv] at h1
  have h2 (k : Fin 3) : boxComponent he (T.flatBox ν) p (some k) x =
      ![x.1.im, (E * x.2).re, (E * x.2).im] k := by
    rw [boxComponent_some]
    set L : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T (p.1.im, E * p.2)
    set C : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := he.coeff k (T (p.1.im, E * p.2))
    have h3 : C (L (T.field 0 (p.1.im, E * p.2))) = if 0 = k then 1 else 0 :=
      (congrArg C (mfderiv_field hp' 0)).trans (he.coeff_self (Set.mem_univ _) k 0)
    have h4 : C (L (0, E * x.2)) = ![0, (E * x.2).re, (E * x.2).im] k := coeff_mfderiv hp' _ k
    have h5 : (x.1.im, E * (x.2 + x.1.im * (I * ν * p.2))) =
        x.1.im • T.field 0 (p.1.im, E * p.2) + (0, E * x.2) := by
      refine Prod.ext (by simp [field]) ?_
      simp [field, hν, flow]
      ring
    refine (congrArg (fun L : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => C (L x)) h1).trans ?_
    change C (L (x.1.im, E * (x.2 + x.1.im * (I * ν * p.2)))) = _
    rw [h5, map_add, map_add, map_smul, map_smul, h3, h4]
    fin_cases k <;> simp
  have h3 : boxComponent he (T.flatBox ν) p none x = x.1.re :=
    congrArg (fun L : ℂ × ℂ →L[ℝ] ℝ => L x) (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).fderiv
  simp [boxQuaternion, Fintype.sum_option, pathUnit, Fin.sum_univ_three, imQ_re, imQ_imI,
    imQ_imJ, imQ_imK, h2, h3]

include hν hp in
theorem boxQuaternion_flatBox_I_smul (x : ℂ × ℂ) : boxQuaternion he (T.flatBox ν) p (I • x) =
    imQ ![1, 0, 0] * boxQuaternion he (T.flatBox ν) p x := by
  obtain ⟨a1, a2, a3, a4⟩ := boxQuaternion_flatBox (he := he) hν hp x
  obtain ⟨b1, b2, b3, b4⟩ := boxQuaternion_flatBox (he := he) hν hp (I • x)
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, a1, a2, a3, a4, b1, b2, b3, b4] <;> ring

include hν hp in
/-- The flat coordinates preserve the length. -/
theorem norm_sq_boxQuaternion_flatBox (x : ℂ × ℂ) :
    ‖boxQuaternion he (T.flatBox ν) p x‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
  obtain ⟨a1, a2, a3, a4⟩ := boxQuaternion_flatBox (he := he) hν hp x
  rw [sq ‖boxQuaternion he (T.flatBox ν) p x‖, ← Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_def', a1, a2, a3, a4, ← norm_exp_mul_snd ν (p.1, x.2), Complex.sq_norm,
    Complex.sq_norm, normSq_apply, normSq_apply]
  ring

include hν hp in
theorem norm_boxQuaternion_flatBox_le (x : ℂ × ℂ) :
    ‖boxQuaternion he (T.flatBox ν) p x‖ ≤ 2 * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le x) 2
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le x) 2
  rw [norm_sq_boxQuaternion_flatBox hν hp]
  linarith [sq_nonneg ‖x‖]

section Connection

variable {q : ℝ × ℂ} (hq : ‖q.2‖ < T.radius)
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} (hT : T.IsAdapted he u v b)
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))

include hT hdir hq in
theorem rightForm_zero_apply (k : Fin 3) : rightForm he u 0 (some k) (T q) = 0 := by
  have h1 := frameDeriv_eq_zero (f := fun y => imQ (direction he u y))
    ((imQCLM.contMDiff.comp hdir).mdifferentiableAt (by simp))
    (fun p hp => congrArg imQ (hT.direction_eq p hp)) hq
  simp [rightForm, baseConnection, h1]

include hT hdir hq in
theorem pathCurvature_zero_apply (i j : Option (Fin 3)) (t : ℝ) :
    pathCurvature he u 0 i j t (T q) = 0 := by
  have h1 := frameDeriv_eq_zero (hdir.mdifferentiableAt (by simp)) hT.direction_eq hq
  have h2 (i : Fin 3) (y : Y) : frameDeriv e i (fun _ => (0 : ℝ)) y = 0 :=
    frameDeriv_fun_const e i 0 y
  rcases i with _ | i <;> rcases j with _ | j <;>
    simp [pathCurvature, SeibergWitten.curvature, h1, h2]

include hν hT hdir hp in
/-- The connection of the trivial field is constant. -/
theorem lineConnection_zero_apply :
    lineConnection he u 0 (T.flatBox ν) (fun _ => orbitSpinor 1) p =
      (ν / 2) • imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ) := by
  have hq : ‖exp (ν * p.1.im * I) * p.2‖ < T.radius := (norm_exp_mul_snd ν p).trans_lt hp
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 : boxComponent he (T.flatBox ν) p (some 0) x = x.1.im := by
    have h1 := (boxQuaternion_flatBox (he := he) hν hp x).2.1
    rw [← h1, ← inner_boxQuaternion]
    simp [pathUnit, Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have h2 (k : Fin 3) : spinCoeff he k (T.flatBox ν p).2 = _ :=
    VortexPosition.spinCoeff_tube hν hq k
  have h3 (k : Fin 3) : rightForm he u 0 (some k) (T.flatBox ν p).2 = _ :=
    rightForm_zero_apply hq hT hdir k
  have h4 : direction he u (T.flatBox ν p).2 = _ := hT.direction_eq _ hq
  have h5 := imQ_mul_orbitSpinor 1
  have h6 : ‖orbitSpinor 1 * imQ ![-1, 0, 0]‖ = 1 := by
    rw [norm_mul, norm_orbitSpinor, norm_imQ (by simp)]
    simp
  have h7 : boxCovariant he u 0 (T.flatBox ν) (fun _ => orbitSpinor 1) p x =
      -(x.1.im * (ν / 2)) • (orbitSpinor 1 * imQ ![-1, 0, 0]) := by
    have h8 : imQ ![-ν, 0, 0] = (-ν) • imQ ![1, 0, 0] := by
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    rw [← h5]
    simp [boxCovariant, Fin.sum_univ_three, leftForm, h1, h2, h3, h8, smul_smul]
    module
  rw [lineConnection_eq_inner, h4, h7, real_inner_smul_right, real_inner_self_eq_norm_sq, h6]
  simp
  ring

include hν hT hdir hp in
/-- **The curvature in flat coordinates** in terms of the self-dual and the anti-self-dual part. -/
theorem connectionCurvature_flatBox [CompactSpace Y] [T2Space Y]
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {a : ℝ → Y → Fin 3 → ℝ}
    (ha : IsSmoothFunctionFamily a) (x y : ℂ × ℂ) :
    connectionCurvature (lineConnection he u a (T.flatBox ν) fun _ => orbitSpinor 1) p x y =
      (⟪imQ fun k => deriv (fun s => a s (T.flatBox ν p).2 k) (T.flatBox ν p).1 +
            MonopoleFloer.starCurvature he u (a (T.flatBox ν p).1) (T.flatBox ν p).2 k,
          boxQuaternion he (T.flatBox ν) p y * star (boxQuaternion he (T.flatBox ν) p x)⟫ +
        ⟪imQ (antiSelfDual he u a (T.flatBox ν p).1 (T.flatBox ν p).2),
          star (boxQuaternion he (T.flatBox ν) p x) * boxQuaternion he (T.flatBox ν) p y⟫) / 4 := by
  have hq : ‖exp (ν * p.1.im * I) * p.2‖ < T.radius := (norm_exp_mul_snd ν p).trans_lt hp
  have hV : IsOpen {c : ℂ × ℂ | ‖c.2‖ < T.radius} := isOpen_lt continuous_snd.norm continuous_const
  have h1 := connectionCurvature_lineConnection hdir hn ha hV (T.contMDiffOn_flatBox ν)
    (q := fun _ => orbitSpinor 1) contDiffOn_const
    (fun _ _ => by rw [norm_orbitSpinor, norm_one]) hp x y
  have h2 := sum_mul_pathCurvature (he := he) (u := u) (a := a) (T.flatBox ν p).1 (T.flatBox ν p).2
    (boxQuaternion he (T.flatBox ν) p x) (boxQuaternion he (T.flatBox ν) p y)
  have h3 (i j : Option (Fin 3)) :
      pathCurvature he u 0 i j (T.flatBox ν p).1 (T.flatBox ν p).2 = 0 :=
    pathCurvature_zero_apply hq hT hdir i j _
  have h4 : lineConnection he u 0 (T.flatBox ν) (fun _ => orbitSpinor 1) =ᶠ[𝓝 p]
      fun _ => (ν / 2) • imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ) := by
    filter_upwards [hV.mem_nhds hp] with c hc using lineConnection_zero_apply hν hc hT hdir
  have h5 : connectionCurvature (lineConnection he u 0 (T.flatBox ν) fun _ => orbitSpinor 1) p x y =
      0 := by
    simp [connectionCurvature, h4.fderiv_eq]
  simp only [inner_boxQuaternion] at h2
  simp only [h3, sub_zero, h5, h2] at h1
  rw [h1]
  ring

end Connection

end SeibergWitten.VortexLine.LinearTube

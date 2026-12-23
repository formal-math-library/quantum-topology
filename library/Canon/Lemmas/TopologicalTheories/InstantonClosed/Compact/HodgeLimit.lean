/-
From bounded gauges to almost gauge equivalences: the Hodge splitting along a subsequence.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.GlobalGauge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.JetNorm
import Canon.Lemmas.TopologicalTheories.InstantonClosed.KernelGap
import Canon.Lemmas.InstantonFloer.Closed.GaugeCalculus
import Canon.Lemmas.Manifold.FrameHodge.Harmonic
import Canon.Lemmas.Manifold.MFDerivZero

/-!
# Almost gauge equivalences from a bound on the curvature

A one-form is an exact one plus a coclosed one, and the two are bounded in order one by the square
means of the form and of its curl.  For bounded forms with bounded curl a subsequence therefore
converges in square mean up to differentials of functions that converge in square mean.  Together
with the bounded gauges this turns a sequence of connections with bounded curvature, along a
subsequence, into one whose terms are almost gauge equivalent in square mean.

* `FarTopology.InstantonClosed.exists_hodgeSplit_le`: the splitting.
* `FarTopology.InstantonClosed.exists_subseq_almostExact`: its limit along a subsequence.
* `FarTopology.InstantonClosed.exists_subseq_almostGauge`: almost gauge equivalence.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter MeasureTheory InstantonFloer.Closed
open Manifold.FrameHodge (signature signatureLp smoothJet reCoord imCoord imCoords mk)
open SeibergWitten (imQCLM)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- A function whose derivatives along the frame vanish is constant. -/
theorem eq_of_frameDeriv_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ f)
    (h : ∀ k x, Manifold.frameDeriv e.toFun k f x = 0) (x y : M) : f x = f y := by
  have hz : ∀ z, mfderiv (𝓡 3) 𝓘(ℝ, F) f z = 0 := fun z => by
    refine ContinuousLinearMap.coe_injective ((e.isFrame.toBasisAt (mem_univ z)).ext fun k => ?_)
    rw [e.isFrame.toBasisAt_coe]
    exact h k z
  exact ((IsLocallyConstant.iff_eventually_eq f).2 fun z => Manifold.eventually_eq_of_mfderiv_eq_zero
    isOpen_univ (fun w _ => (hf w).mdifferentiableAt (by simp)) (fun w _ => hz w)
      (mem_univ z)).apply_eq_of_preconnectedSpace x y

/-- **The inequality of Poincaré.**  A function of mean zero is bounded in square mean by its
differential. -/
theorem exists_meanNorm_le_signature :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ η →
      ∫ x, η x ∂Manifold.frameVolume e.toFun = 0 →
      meanNorm e.toFun (fun x => mk (η x) 0) ≤
        C * meanNorm e.toFun (signature e.isFrame fun x => mk (η x) 0) := by
  set he := e.isFrame
  set ν := Manifold.frameVolume e.toFun
  have hcs := Manifold.completeSpace_frameSobolevJets (V := ℍ[ℝ]) he
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_orthogonal_ker
    (Manifold.FrameHodge.compactResolvent_signatureLp he)
  refine ⟨C, hC0, fun η hη hmean => ?_⟩
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => mk (η x) 0 :=
    Manifold.FrameHodge.contMDiff_mk_zero hη
  have h := hC (smoothJet he hq) fun v hv => by
    obtain ⟨p, hp, hvp, hSp⟩ := Manifold.FrameHodge.exists_contMDiff_ae_eq_of_weak he
      (h := fun x => (v.1 x).1) (k := fun _ => (0 : ℍ[ℝ]))
      ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℍ[ℝ])).comp_memLp' (Lp.memLp v.1))
      contMDiff_const fun φ hφ => by
        rw [← Manifold.FrameHodge.integral_inner_signatureAt he v hφ]
        refine integral_congr_ae ?_
        filter_upwards [Manifold.FrameHodge.coeFn_signatureLp he v,
          Lp.coeFn_zero ℍ[ℝ] 2 ν] with x h1 h2
        rw [← h1, hv, h2, Pi.zero_apply]
    have hd := (Manifold.FrameHodge.frameDeriv_reCoord_eq_zero_of_signature_eq_zero he hp hSp).1
    have z : M := Classical.choice inferInstance
    have hconst : ∀ x, reCoord (p x) = reCoord (p z) := fun x =>
      eq_of_frameDeriv_eq_zero e (reCoord.contMDiff.comp hp) hd x z
    rw [L2.inner_def]
    refine (integral_congr_ae (g := fun x => reCoord (p z) * η x) ?_).trans
      (by rw [integral_const_mul, hmean, mul_zero])
    filter_upwards [hvp, SeibergWitten.coeFn_jetValue he v,
      SeibergWitten.coeFn_jetValue he (smoothJet he hq),
      Manifold.FrameHodge.coeFn_smoothJet he hq] with x h1 h2 h3 h4
    rw [h2, h3, h4, h1, Manifold.FrameHodge.inner_eq_coord, ← hconst x]
    simp
  rw [Lp.norm_def, Lp.norm_def] at h
  refine le_of_eq_of_le ?_ (h.trans_eq ?_)
  · refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
    filter_upwards [SeibergWitten.coeFn_jetValue he (smoothJet he hq),
      Manifold.FrameHodge.coeFn_smoothJet he hq] with x h1 h2
    rw [h1, h2]
  · exact congrArg (C * ·) (congrArg ENNReal.toReal
      (eLpNorm_congr_ae (Manifold.FrameHodge.signatureLp_smoothJet he hq)))

/-- **The Hodge splitting.**  A one-form minus an exact one is coclosed, and both parts are bounded
in order one by the form and its curl in square mean. -/
theorem exists_hodgeSplit_le :
    ∃ C : ℝ, ∀ b : M → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b →
      ∃ η : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ η ∧
        jetNorm e.toFun 1 (fun x => mk (η x) fun k => b x k - Manifold.frameDeriv e.toFun k η x) ≤
          C * (meanNorm e.toFun (fun x => imQCLM (b x)) + meanNorm e.toFun (fun x =>
            imQCLM fun k => Manifold.frameCurl e.isFrame (fun i y => b y i) k x)) := by
  set he := e.isFrame
  set ν := Manifold.frameVolume e.toFun
  have := Manifold.isLocallyFiniteMeasure_frameVolume he
  have := SeibergWitten.isFiniteMeasure_frameVolume (e := e.toFun) he
  have := Manifold.isOpenPosMeasure_frameVolume he
  obtain ⟨P, hP0, hP⟩ := exists_meanNorm_le_signature e
  obtain ⟨G, hG0, hG⟩ := jetNorm_succ_le_of_diracType he
    (σ := Manifold.FrameHodge.unitMul) Manifold.FrameHodge.inner_unitMul
    Manifold.FrameHodge.unitMul_comp (Manifold.FrameHodge.contMDiff_zeroOrder he).1 0
  refine ⟨G * (P + 2), fun b hb => ?_⟩
  set y : M → ℍ[ℝ] := fun x => imQCLM (b x)
  obtain ⟨p, r, hp, hr, hSr, hpr⟩ := Manifold.FrameHodge.exists_signature_decomposition_smooth he
    (y := y) (Manifold.FrameHodge.contMDiff_imQCLM hb)
  obtain ⟨-, hh⟩ := Manifold.FrameHodge.frameDeriv_reCoord_eq_zero_of_signature_eq_zero he hr hSr
  obtain ⟨hhs, hhcl, hhco⟩ := (Manifold.FrameHodge.mem_harmonicForms he).1 hh
  set g := fun x => reCoord (p x)
  set t := fun x => imCoords (p x)
  set h := fun x => imCoords (r x)
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g := reCoord.contMDiff.comp hp
  have ht : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ t := imCoords.contMDiff.comp hp
  set m := (∫ x, g x ∂ν) / ν.real univ
  set η : M → ℝ := fun x => g x - m
  have hη : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ η := hg.sub contMDiff_const
  have hmean : ∫ x, η x ∂ν = 0 := by
    have hpos : ν.real univ ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top ν _)).2
      (isOpen_univ.measure_pos ν univ_nonempty).ne'
    rw [integral_sub (integrable_of_continuous he hg.continuous) (integrable_const m),
      integral_const, smul_eq_mul, mul_div_cancel₀ _ hpos, sub_self]
  have hdη : ∀ x k, Manifold.frameDeriv e.toFun k η x = Manifold.frameDeriv e.toFun k g x :=
    fun x k => by
      have := Manifold.frameDeriv_fun_add e.toFun k (g := fun _ : M => -m)
        ((hg x).mdifferentiableAt (by simp)) mdifferentiableAt_const
      rw [Manifold.frameDeriv_fun_const, add_zero] at this
      simpa [η, sub_eq_add_neg] using this
  -- the coclosed part
  set z : M → Fin 3 → ℝ := fun x k => Manifold.frameCurl he (fun i y => t y i) k x
  have hzs : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ z :=
    Manifold.FrameHodge.contMDiff_frameCurl_pi he ht
  set c : M → Fin 3 → ℝ := fun x k => b x k - Manifold.frameDeriv e.toFun k η x
  set d : M → Fin 3 → ℝ := fun x k => Manifold.frameDeriv e.toFun k η x
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d := Manifold.FrameHodge.contMDiff_frameDeriv_pi he hη
  have hc : c = z + h := funext fun x => funext fun k => by
    have h1 := congrArg (imCoord k) (hpr x)
    rw [map_add, Manifold.FrameHodge.imCoord_signature he (hp.mdifferentiableAt (by simp))] at h1
    simp only [y, Manifold.FrameHodge.imCoord_imQCLM] at h1
    simp only [c, hdη, ← h1, Pi.add_apply, z, h, g, t, Manifold.FrameHodge.imCoords_apply]
    ring
  have hcs : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c := hc ▸ hzs.add hhs
  have hqd := Manifold.FrameHodge.contMDiff_imQCLM hd
  have hqc := Manifold.FrameHodge.contMDiff_imQCLM hcs
  have hqz := Manifold.FrameHodge.contMDiff_imQCLM hzs
  have hqh := Manifold.FrameHodge.contMDiff_imQCLM hhs
  have hq0 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => mk (η x) 0 :=
    Manifold.FrameHodge.contMDiff_mk_zero hη
  have hS0 : ∀ x, signature he (fun y => mk (η y) 0) x = imQCLM (d x) := fun x => by
    rw [Manifold.FrameHodge.signature_mk_zero he ((hη x).mdifferentiableAt (by simp)),
      Manifold.FrameHodge.imQCLM_eq_mk]
  have hre : ∀ x, reCoord (signature he (fun y => imQCLM (c y)) x) = 0 := fun x => by
    rw [show (fun y => imQCLM (c y)) = (fun y => imQCLM (z y)) + fun y => imQCLM (h y) from
      funext fun y => by simp [hc],
      Manifold.FrameHodge.signature_add he ((hqz x).mdifferentiableAt (by simp))
      ((hqh x).mdifferentiableAt (by simp)),
      Manifold.FrameHodge.signature_imQCLM he ((hzs x).mdifferentiableAt (by simp)),
      Manifold.FrameHodge.signature_imQCLM he ((hhs x).mdifferentiableAt (by simp)), map_add,
      Manifold.FrameHodge.reCoord_mk, Manifold.FrameHodge.reCoord_mk, hhco x, add_zero]
    exact Manifold.FrameHodge.codifferential_frameCurl he ht x
  have hSc : ∀ x, signature he (fun y => imQCLM (c y)) x =
      imQCLM fun k => Manifold.frameCurl he (fun i y => b y i) k x := fun x => by
    rw [← Manifold.FrameHodge.mk_coord (signature he (fun y => imQCLM (c y)) x), hre x,
      Manifold.FrameHodge.imQCLM_eq_mk]
    congr 1
    funext k
    have h1 : y = (fun z => imQCLM (c z)) + fun z => imQCLM (d z) := funext fun z => by
      simp only [y, Pi.add_apply, ← map_add]
      exact congrArg imQCLM (funext fun k => by simp [c, d])
    have h2 := congrArg (imCoord k) (congrArg (fun f => signature he f x) h1)
    simp only [Manifold.FrameHodge.signature_add he ((hqc x).mdifferentiableAt (by simp))
      ((hqd x).mdifferentiableAt (by simp)), y] at h2
    rw [Manifold.FrameHodge.signature_imQCLM he ((hb x).mdifferentiableAt (by simp)), map_add,
      Manifold.FrameHodge.signature_imQCLM he ((hd x).mdifferentiableAt (by simp)),
      Manifold.FrameHodge.imCoord_mk, Manifold.FrameHodge.imCoord_mk,
      Manifold.frameCurl_frameDeriv he hη, add_zero] at h2
    exact h2.symm
  -- the two parts are orthogonal
  have horth : ∫ x, ⟪imQCLM (d x), imQCLM (c x)⟫ ∂ν = 0 := by
    have h1 := Manifold.FrameHodge.integral_inner_signature he hq0 hqc
    simp only [hS0] at h1
    rw [← h1]
    simp [Manifold.FrameHodge.inner_eq_coord, hre]
  have hsq : meanNorm e.toFun (fun x => imQCLM (d x)) ^ 2 +
      meanNorm e.toFun (fun x => imQCLM (c x)) ^ 2 = meanNorm e.toFun y ^ 2 := by
    rw [meanNorm_sq he hqd.continuous, meanNorm_sq he hqc.continuous,
      meanNorm_sq he (Manifold.FrameHodge.contMDiff_imQCLM hb).continuous,
      show (fun x => ‖imQCLM (b x)‖ ^ 2) = fun x => (‖imQCLM (d x)‖ ^ 2 +
        2 * ⟪imQCLM (d x), imQCLM (c x)⟫) + ‖imQCLM (c x)‖ ^ 2 from funext fun x => by
          rw [← norm_add_sq_real, ← map_add]
          exact congrArg (fun v => ‖imQCLM v‖ ^ 2) (funext fun k => by simp [c, d]),
      integral_add, integral_add, integral_const_mul, horth, mul_zero, add_zero]
    all_goals first
      | exact integrable_of_continuous he (hqd.continuous.norm.pow 2)
      | exact integrable_of_continuous he (hqc.continuous.norm.pow 2)
      | exact integrable_of_continuous he (continuous_const.mul (hqd.continuous.inner hqc.continuous))
      | exact integrable_of_continuous he ((hqd.continuous.norm.pow 2).add
          (continuous_const.mul (hqd.continuous.inner hqc.continuous)))
  have hn : ∀ v : M → ℍ[ℝ], 0 ≤ meanNorm e.toFun v := fun _ => ENNReal.toReal_nonneg
  have hdle : meanNorm e.toFun (fun x => imQCLM (d x)) ≤ meanNorm e.toFun y :=
    le_of_pow_le_pow_left₀ two_ne_zero (hn y) (by nlinarith [hn (fun x => imQCLM (c x))])
  have hcle : meanNorm e.toFun (fun x => imQCLM (c x)) ≤ meanNorm e.toFun y :=
    le_of_pow_le_pow_left₀ two_ne_zero (hn y) (by nlinarith [hn (fun x => imQCLM (d x))])
  have h0le : meanNorm e.toFun (fun x => mk (η x) 0) ≤ P * meanNorm e.toFun y := by
    refine (hP η hη hmean).trans (mul_le_mul_of_nonneg_left ?_ hP0)
    rwa [show signature he (fun x => mk (η x) 0) = fun x => imQCLM (d x) from funext hS0]
  have hqe : (fun x => mk (η x) (c x)) = (fun x => mk (η x) 0) + fun x => imQCLM (c x) :=
    funext fun x => by
      show mk (η x) (c x) = mk (η x) 0 + imQCLM (c x)
      rw [← Manifold.FrameHodge.mk_coord (mk (η x) 0 + imQCLM (c x))]
      simp
  set Y : M → ℍ[ℝ] := fun x => imQCLM fun k => Manifold.frameCurl he (fun i y => b y i) k x
  have hY : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ Y :=
    Manifold.FrameHodge.contMDiff_imQCLM (Manifold.FrameHodge.contMDiff_frameCurl_pi he hb)
  have hS : systemApply Manifold.FrameHodge.unitMul (Manifold.FrameHodge.zeroOrder he) e.toFun
      (fun x => mk (η x) (c x)) = (fun x => imQCLM (d x)) + Y := funext fun x => by
    refine (Manifold.FrameHodge.signatureAt_apply he x (mk (η x) (c x), _)).symm.trans ?_
    show signature he (fun x => mk (η x) (c x)) x = _
    rw [hqe, Manifold.FrameHodge.signature_add he ((hq0 x).mdifferentiableAt (by simp))
      ((hqc x).mdifferentiableAt (by simp)), hS0, hSc]
    rfl
  refine ⟨η, hη, ?_⟩
  show jetNorm e.toFun 1 (fun x => mk (η x) (c x)) ≤ _
  refine (hG _ (hqe ▸ hq0.add hqc)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hG0
  rw [hS, hqe]
  refine (add_le_add (meanNorm_add_le he hqd.continuous hY.continuous)
    (meanNorm_add_le he hq0.continuous hqc.continuous)).trans ?_
  nlinarith [hn y, hn Y]

/-- **Convergence up to exact forms.**  Along a subsequence bounded forms with bounded curl
converge in square mean up to differentials of functions that converge in square mean. -/
theorem exists_subseq_almostExact {b : ℕ → M → Fin 3 → ℝ}
    (hb : ∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (b n)) {K : ℝ} (hK : ∀ n x k, |b n x k| ≤ K)
    {L : ℝ} (hL : ∀ n x k, |Manifold.frameCurl e.isFrame (fun i y => b n y i) k x| ≤ L) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ η : ℕ → M → ℝ, (∀ n, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (η n)) ∧
      ∀ ε > 0, ∃ N, ∀ n, N ≤ n → ∀ m, N ≤ m → meanNorm e.toFun (η n - η m) ≤ ε ∧
        ∀ k, meanNorm e.toFun (fun x => (b (φ n) x k - b (φ m) x k) -
          (Manifold.frameDeriv e.toFun k (η n) x - Manifold.frameDeriv e.toFun k (η m) x)) ≤ ε := by
  set he := e.isFrame
  obtain ⟨C, hC⟩ := exists_hodgeSplit_le e
  choose η hη hηle using fun n => hC (b n) (hb n)
  have hle : ∀ (v : ℕ → M → Fin 3 → ℝ) (R : ℝ), (∀ n x k, |v n x k| ≤ R) → ∀ n,
      meanNorm e.toFun (fun x => imQCLM (v n x)) ≤
        ‖imQCLM‖ * |R| * meanNorm e.toFun (fun _ : M => (1 : ℝ)) := fun v R hv n =>
    meanNorm_le_mul he continuous_const (by positivity) fun x => by
      rw [norm_one, mul_one]
      exact (imQCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((pi_norm_le_iff_of_nonneg (abs_nonneg R)).2 fun k => (hv n x k).trans (le_abs_self R))
        (norm_nonneg _))
  set u : ℕ → M → ℍ[ℝ] := fun n x =>
    mk (η n x) fun k => b n x k - Manifold.frameDeriv e.toFun k (η n) x
  have hu : ∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (u n) := fun n => by
    have hc := Manifold.FrameHodge.contMDiff_imQCLM
      ((hb n).sub (Manifold.FrameHodge.contMDiff_frameDeriv_pi he (hη n)))
    refine ((Manifold.FrameHodge.contMDiff_mk_zero (hη n)).add hc).congr fun x => ?_
    show u n x = mk (η n x) 0 + imQCLM (b n x - fun k => Manifold.frameDeriv e.toFun k (η n) x)
    rw [← Manifold.FrameHodge.mk_coord (mk (η n x) 0 + imQCLM _)]
    simp [u]
  obtain ⟨φ, hφ, hcauchy⟩ := exists_subseq_cauchy_meanNorm he hu
    (C := |C| * (‖imQCLM‖ * |K| * meanNorm e.toFun (fun _ : M => (1 : ℝ)) +
      ‖imQCLM‖ * |L| * meanNorm e.toFun (fun _ : M => (1 : ℝ)))) fun n =>
      (hηle n).trans (mul_le_mul (le_abs_self C) (add_le_add (hle b K hK n)
        (hle (fun n x k => Manifold.frameCurl he (fun i y => b n y i) k x) L hL n))
        (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (abs_nonneg C))
  refine ⟨φ, hφ, η ∘ φ, fun n => hη _, fun ε hε => ?_⟩
  set R := ‖reCoord‖ + ∑ k, ‖imCoord k‖ + 1
  have hR : 0 < R := by positivity
  obtain ⟨N, hN⟩ := hcauchy (ε / R) (by positivity)
  refine ⟨N, fun n hn m hm => ?_⟩
  have hbound : ∀ L : ℍ[ℝ] →L[ℝ] ℝ, ‖L‖ ≤ R → ∀ f : M → ℝ,
      (∀ x, f x = L (u (φ n) x - u (φ m) x)) → meanNorm e.toFun f ≤ ε := fun L hL f hf => by
    refine (meanNorm_le_mul he (f := f) (g := u (φ n) - u (φ m))
      ((hu _).continuous.sub (hu _).continuous) hR.le fun x => ?_).trans ?_
    · rw [hf x]
      exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
    · calc R * meanNorm e.toFun (u (φ n) - u (φ m)) ≤ R * (ε / R) :=
            mul_le_mul_of_nonneg_left (hN n hn m hm).le hR.le
        _ = ε := by field_simp
  refine ⟨hbound reCoord ?_ _ fun x => ?_, fun k => hbound (imCoord k) ?_ _ fun x => ?_⟩
  · simp only [R]
    linarith [show 0 ≤ ∑ k, ‖imCoord k‖ by positivity]
  · simp [u]
  · simp only [R]
    linarith [Finset.single_le_sum (f := fun k => ‖imCoord k‖) (fun k _ => (imCoord k).opNorm_nonneg)
      (Finset.mem_univ k), norm_nonneg reCoord]
  · simp [u]
    ring

/-- **Almost gauge equivalence from a bound on the curvature.**  A sequence of connections with
bounded curvature has a subsequence with gauges in which it is bounded and its late terms are
almost gauge equivalent in square mean. -/
theorem exists_subseq_almostGauge {A : ℕ → Form M} (hA : ∀ n, IsConnection (A n)) {C : ℝ}
    (hC : ∀ n a x, ‖starCurvature e (A n) a x‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → M → ℍ[ℝ], (∀ n, g n ∈ gaugeGroup M) ∧ ∃ K : ℝ,
      (∀ n a x, ‖gaugeTransform e (g n) (A (φ n)) a x‖ ≤ K) ∧
      ∀ ε > 0, ∃ N, ∀ n, N ≤ n → ∃ q : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q ∧
        meanNorm e.toFun (fun x => q x - 1) ≤ ε ∧
        ∀ i, meanNorm e.toFun (fun x => e.deriv i q x +
          gaugeTransform e (g n) (A (φ n)) i x * q x -
            q x * gaugeTransform e (g N) (A (φ N)) i x) ≤ ε := by
  set he := e.isFrame
  obtain ⟨φ₀, hφ₀, g, hg, K, hK⟩ := exists_subseq_boundedGauge hA hC
  set B : ℕ → Form M := fun n => gaugeTransform e (g n) (A (φ₀ n))
  have hB : ∀ n, IsConnection (B n) := fun n => isConnection_gaugeTransform e (hg n) (hA _)
  set unit' : Fin 3 → ℍ[ℝ] := Manifold.FrameHodge.unit
  set β : Fin 3 → ℕ → M → Fin 3 → ℝ := fun c n x i => imCoord c (B n i x)
  have hβ : ∀ c n, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (β c n) := fun c n =>
    contMDiff_pi_space.2 fun i => (imCoord c).contMDiff.comp (hB n i).1
  set R := ∑ c, ‖imCoord c‖
  have hR : ∀ c (v : ℍ[ℝ]), |imCoord c v| ≤ R * ‖v‖ := fun c v =>
    ((imCoord c).le_opNorm v).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum
      (f := fun c => ‖imCoord c‖) (fun c _ => (imCoord c).opNorm_nonneg) (Finset.mem_univ c)) (norm_nonneg v))
  have hβK : ∀ c n x k, |β c n x k| ≤ R * |K| := fun c n x k =>
    (hR c _).trans (mul_le_mul_of_nonneg_left ((hK n k x).trans (le_abs_self K)) (by positivity))
  have hβL : ∀ c n x k, |Manifold.frameCurl he (fun i y => β c n y i) k x| ≤
      R * (|C| + 2 * |K| * |K|) := by
    intro c n x k
    have hd : ∀ i j, Manifold.frameDeriv e.toFun i (fun y => β c n y j) x =
        imCoord c (e.deriv i (B n j) x) := fun i j =>
      Manifold.frameDeriv_clm_apply e.toFun i (imCoord c) ((hB n j).1.mdifferentiableAt (by simp))
    rw [show Manifold.frameCurl he (fun i y => β c n y i) k x =
        imCoord c (starCurvature e (B n) k x - ⁅B n (k + 1) x, B n (k + 2) x⁆) by
      simp [Manifold.frameCurl, starCurvature, hd, β]]
    refine (hR c _).trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity))
    refine add_le_add ?_ ?_
    · have h1 : ‖g n x‖ = 1 := (hg n).2 x
      rw [starCurvature_gaugeTransform e (hg n) (hA _), norm_mul, norm_mul, norm_star, h1,
        one_mul, mul_one]
      exact (hC _ k x).trans (le_abs_self C)
    · rw [Ring.lie_def]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, mul_comm ‖B n (k + 2) x‖, ← two_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul ((hK n _ x).trans (le_abs_self K))
        ((hK n _ x).trans (le_abs_self K)) (norm_nonneg _) (abs_nonneg K)) two_pos.le
  obtain ⟨φ₁, h₁, η₁, hη₁, hc₁⟩ := exists_subseq_almostExact e (hβ 0) (hβK 0) (hβL 0)
  obtain ⟨φ₂, h₂, η₂, hη₂, hc₂⟩ := exists_subseq_almostExact e (b := fun n => β 1 (φ₁ n))
    (fun n => hβ 1 _) (fun n => hβK 1 _) (fun n => hβL 1 _)
  obtain ⟨φ₃, h₃, η₃, hη₃, hc₃⟩ := exists_subseq_almostExact e (b := fun n => β 2 (φ₁ (φ₂ n)))
    (fun n => hβ 2 _) (fun n => hβK 2 _) (fun n => hβL 2 _)
  set ψ := φ₁ ∘ φ₂ ∘ φ₃
  set η : Fin 3 → ℕ → M → ℝ :=
    ![fun n => η₁ (φ₂ (φ₃ n)), fun n => η₂ (φ₃ n), fun n => η₃ n]
  have hη : ∀ c n, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (η c n) := fun c n => by
    fin_cases c
    exacts [hη₁ _, hη₂ _, hη₃ _]
  have hlate : ∀ ε > 0, ∃ N, ∀ c n, N ≤ n → meanNorm e.toFun (η c N - η c n) ≤ ε ∧
      ∀ i, meanNorm e.toFun (fun x => (β c (ψ n) x i - β c (ψ N) x i) -
        (Manifold.frameDeriv e.toFun i (η c n) x - Manifold.frameDeriv e.toFun i (η c N) x)) ≤
          ε := by
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hc₁ ε hε
    obtain ⟨N₂, hN₂⟩ := hc₂ ε hε
    obtain ⟨N₃, hN₃⟩ := hc₃ ε hε
    refine ⟨max N₁ (max N₂ N₃), fun c n hn => ?_⟩
    set N := max N₁ (max N₂ N₃)
    have hid₂ := (h₂.comp h₃).id_le
    have k₁ : ∀ m, N ≤ m → N₁ ≤ φ₂ (φ₃ m) := fun m hm =>
      ((le_max_left _ _).trans hm).trans (hid₂ m)
    have k₂ : ∀ m, N ≤ m → N₂ ≤ φ₃ m := fun m hm =>
      (((le_max_left _ _).trans (le_max_right _ _)).trans hm).trans (h₃.id_le m)
    have k₃ : ∀ m, N ≤ m → N₃ ≤ m := fun m hm =>
      ((le_max_right _ _).trans (le_max_right _ _)).trans hm
    fin_cases c
    · exact ⟨(hN₁ _ (k₁ N le_rfl) _ (k₁ n hn)).1, (hN₁ _ (k₁ n hn) _ (k₁ N le_rfl)).2⟩
    · exact ⟨(hN₂ _ (k₂ N le_rfl) _ (k₂ n hn)).1, (hN₂ _ (k₂ n hn) _ (k₂ N le_rfl)).2⟩
    · exact ⟨(hN₃ _ (k₃ N le_rfl) _ (k₃ n hn)).1, (hN₃ _ (k₃ n hn) _ (k₃ N le_rfl)).2⟩
  refine ⟨φ₀ ∘ ψ, hφ₀.comp (h₁.comp (h₂.comp h₃)), fun n => g (ψ n), fun n => hg _, K,
    fun n a x => hK _ a x, fun ε hε => ?_⟩
  set S := ∑ c, ‖unit' c‖
  set T := (2 * |K| + 1) * S + S + 1
  have hS0 : 0 ≤ S := by positivity
  have hT : 0 < T := by positivity
  obtain ⟨N, hN⟩ := hlate (ε / T) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  set ζ : M → ℍ[ℝ] := fun x => ∑ c, (η c N x - η c n x) • unit' c
  have hζ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ζ :=
    contMDiff_finsetSum fun c _ => ((hη c N).sub (hη c n)).smul contMDiff_const
  have hζle : meanNorm e.toFun ζ ≤ ε / T * S := by
    have h1 := jetNorm_sum_le he 0 Finset.univ
      (f := fun c x => (η c N x - η c n x) • unit' c) fun c =>
        ((hη c N).sub (hη c n)).smul contMDiff_const
    rw [show ζ = ∑ c, fun x => (η c N x - η c n x) • unit' c from funext fun x => by
      simp [ζ, Finset.sum_apply], Finset.mul_sum]
    refine h1.trans (Finset.sum_le_sum fun c _ => ?_)
    rw [mul_comm]
    refine (meanNorm_le_mul he (g := η c N - η c n)
      ((hη c N).continuous.sub (hη c n).continuous) (norm_nonneg _) fun x => ?_).trans
        (mul_le_mul_of_nonneg_left (hN c n hn).1 (norm_nonneg _))
    rw [norm_smul, mul_comm]
    rfl
  refine ⟨fun x => 1 + ζ x, contMDiff_const.add hζ, ?_, fun i => ?_⟩
  · simp only [add_sub_cancel_left]
    refine hζle.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hT]
    exact mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg K]) hε.le
  set D : Fin 3 → M → ℝ := fun c x => (β c (ψ n) x i - β c (ψ N) x i) -
    (Manifold.frameDeriv e.toFun i (η c n) x - Manifold.frameDeriv e.toFun i (η c N) x)
  have hDs : ∀ c, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (D c) := fun c =>
    ((contMDiff_pi_space.1 (hβ c _) i).sub (contMDiff_pi_space.1 (hβ c _) i)).sub
      ((contMDiff_frameDeriv' he i (hη c n)).sub (contMDiff_frameDeriv' he i (hη c N)))
  have hdζ : ∀ x, e.deriv i (fun x => 1 + ζ x) x = ∑ c, (Manifold.frameDeriv e.toFun i (η c N) x -
      Manifold.frameDeriv e.toFun i (η c n) x) • unit' c := fun x => by
    refine (Manifold.frameDeriv_fun_add e.toFun i mdifferentiableAt_const
      ((hζ x).mdifferentiableAt (by simp))).trans ?_
    rw [Manifold.frameDeriv_fun_const, zero_add]
    have hterm : ∀ c ∈ (Finset.univ : Finset (Fin 3)), MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ])
        (fun x => (η c N x - η c n x) • unit' c) x := fun c _ =>
      (((hη c N).sub (hη c n)).smul contMDiff_const x).mdifferentiableAt (by simp)
    refine (Manifold.frameDeriv_finsetSum e.toFun i Finset.univ hterm).trans
      (Finset.sum_congr rfl fun c _ => ?_)
    refine (Manifold.frameDeriv_clm_apply e.toFun i ((ContinuousLinearMap.id ℝ ℝ).smulRight
      (unit' c)) (f := fun x => η c N x - η c n x)
        (((hη c N).sub (hη c n) x).mdifferentiableAt (by simp))).trans ?_
    have h1 := Manifold.frameDeriv_fun_add e.toFun i ((hη c N x).mdifferentiableAt (by simp))
      (g := fun x => (-ContinuousLinearMap.id ℝ ℝ) (η c n x))
      ((-ContinuousLinearMap.id ℝ ℝ).differentiableAt.mdifferentiableAt.comp x
        ((hη c n x).mdifferentiableAt (by simp)))
    rw [Manifold.frameDeriv_clm_apply e.toFun i (-ContinuousLinearMap.id ℝ ℝ)
      ((hη c n x).mdifferentiableAt (by simp))] at h1
    simp only [neg_apply, ContinuousLinearMap.id_apply, ← sub_eq_add_neg] at h1
    simp [h1]
  have hBsum : ∀ m x, B m i x = ∑ c, β c m x i • unit' c := fun m x => by
    ext <;> simp [β, unit', Manifold.FrameHodge.unit, Manifold.FrameHodge.imCoord_apply,
      Fin.sum_univ_three, SeibergWitten.imQ_re, SeibergWitten.imQ_imI, SeibergWitten.imQ_imJ,
      SeibergWitten.imQ_imK, (hB m i).2 x]
  set Z : M → ℍ[ℝ] := fun x => B (ψ n) i x * ζ x - ζ x * B (ψ N) i x
  have hmul : ∀ {p q : M → ℍ[ℝ]}, Continuous p → Continuous q → Continuous fun x => p x * q x :=
    fun hp hq => hp.mul hq
  have hZc : Continuous Z :=
    (hmul (hB _ i).1.continuous hζ.continuous).sub (hmul hζ.continuous (hB _ i).1.continuous)
  have hDc : Continuous fun x => ∑ c, D c x • unit' c :=
    continuous_finsetSum _ fun c _ => (hDs c).continuous.smul continuous_const
  show meanNorm e.toFun (fun x => e.deriv i (fun x => 1 + ζ x) x + B (ψ n) i x * (1 + ζ x) -
    (1 + ζ x) * B (ψ N) i x) ≤ ε
  rw [show (fun x => e.deriv i (fun x => 1 + ζ x) x + B (ψ n) i x * (1 + ζ x) -
      (1 + ζ x) * B (ψ N) i x) = (fun x => ∑ c, D c x • unit' c) + Z from funext fun x => by
    rw [Pi.add_apply, hdζ, mul_add, add_mul, mul_one, one_mul, hBsum (ψ n) x, hBsum (ψ N) x]
    simp only [D, Z, ← hBsum, sub_smul, Finset.sum_sub_distrib]
    simp only [hBsum]
    abel]
  refine (meanNorm_add_le he hDc hZc).trans ?_
  have h1 : meanNorm e.toFun (fun x => ∑ c, D c x • unit' c) ≤ ε / T * S := by
    rw [show (fun x => ∑ c, D c x • unit' c) = ∑ c, fun x => D c x • unit' c from funext fun x => by
      simp [Finset.sum_apply], Finset.mul_sum]
    refine (jetNorm_sum_le he 0 Finset.univ (f := fun c x => D c x • unit' c) fun c =>
      (hDs c).smul contMDiff_const).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [mul_comm]
    refine (meanNorm_le_mul he (g := D c) (hDs c).continuous (norm_nonneg _) fun x => ?_).trans
      (mul_le_mul_of_nonneg_left ((hN c n hn).2 i) (norm_nonneg _))
    rw [norm_smul, mul_comm]
  have h2 : meanNorm e.toFun Z ≤ 2 * |K| * (ε / T * S) := by
    refine (meanNorm_le_mul he hζ.continuous (by positivity) fun x => ?_).trans
      (mul_le_mul_of_nonneg_left hζle (by positivity))
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, mul_comm ‖ζ x‖, two_mul, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right ((hK _ i x).trans (le_abs_self K)) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right ((hK _ i x).trans (le_abs_self K)) (norm_nonneg _))
  refine (add_le_add h1 h2).trans ?_
  rw [show ε / T * S + 2 * |K| * (ε / T * S) = ε * ((2 * |K| + 1) * S) / T by ring,
    div_le_iff₀ hT]
  exact mul_le_mul_of_nonneg_left (by nlinarith) hε.le

end FarTopology.InstantonClosed

end

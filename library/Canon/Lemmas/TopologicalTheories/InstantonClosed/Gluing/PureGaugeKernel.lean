/-
No kernel vector along a solution of time dependent data is pure gauge at all times.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.PathGaugeRow

/-!
# Kernel vectors which are pure gauge at all times

Let `k` be a decaying section in the kernel of the linearised operator along a solution, with
forms `d_A η` at every time.  Where the covariant derivatives of the times are uniformly bounded
below, the linearised equation makes `η` differentiable in square mean with derivative the
functions of `k`.  The gauge condition then makes the product of `η` and its derivative, for the
density of the moving volume, a monotone function with limit zero at both ends, so `k` is zero.

* `FarTopology.InstantonClosed.Cylinder.eq_zero_of_forms_pureGauge`: such a section is zero.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set MeasureTheory Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

/-- A function on the line with exponentially small derivative is bounded above. -/
theorem exists_forall_le_of_abs_deriv_le {f f' : ℝ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ t, HasDerivAt f (f' t) t) (h : ∀ t, |f' t| ≤ C * Real.exp (-δ * |t|)) :
    ∃ K, ∀ t, f t ≤ K := by
  have key : ∀ g g' : ℝ → ℝ, (∀ t, HasDerivAt g (g' t) t) →
      (∀ t, 0 ≤ t → g' t ≤ C * Real.exp (-δ * t)) → ∀ t, 0 ≤ t → g t ≤ g 0 + C / δ := by
    intro g g' hg hg' t ht
    have hφ : ∀ s, HasDerivAt (fun s => g s + C / δ * Real.exp (-δ * s))
        (g' s - C * Real.exp (-δ * s)) s := fun s => by
      refine ((hg s).fun_add
        ((((hasDerivAt_id s).const_mul (-δ)).exp).const_mul (C / δ))).congr_deriv ?_
      simp only [id_eq]
      field_simp
      ring
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0 : ℝ))
      (fun s _ => (hφ s).continuousAt.continuousWithinAt)
      (fun s _ => (hφ s).hasDerivWithinAt)
      (fun s hs => sub_nonpos.2 (hg' s (by rw [interior_Ici] at hs; exact le_of_lt hs)))
    have h1 := hanti self_mem_Ici ht ht
    simp only [mul_zero, Real.exp_zero, mul_one] at h1
    have hC : 0 ≤ C := (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1
      ((abs_nonneg _).trans (h 0))
    nlinarith [mul_nonneg (div_nonneg hC hδ.le) (Real.exp_pos (-δ * t)).le]
  refine ⟨f 0 + C / δ, fun t => ?_⟩
  rcases le_total 0 t with ht | ht
  · exact key f f' hf (fun s hs => ((le_abs_self _).trans (h s)).trans
      (by rw [abs_of_nonneg hs])) t ht
  · have h1 := key (fun s => f (-s)) (fun s => -f' (-s))
      (fun s => ((hf (-s)).comp s (hasDerivAt_id s).neg).congr_deriv (by simp))
      (fun s hs => ((neg_le_abs _).trans (h (-s))).trans (by rw [abs_neg, abs_of_nonneg hs]))
      (-t) (neg_nonneg.2 ht)
    simpa using h1

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {A : ℝ → Form M} {F : ℝ → OrientedFrame o} {G : ℝ → Form M → Form M} {α β : Form M}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

variable (e) in
/-- Products with families of second order in square mean have derivative zero. -/
theorem hasDerivAt_integral_inner_of_small {ψ φ : ℝ → M → ℍ[ℝ]} {t : ℝ}
    (hψc : ∀ s, Continuous (ψ s)) (hφ : Continuous fun p : ℝ × M => φ p.1 p.2)
    (hψt : ∀ x, ψ t x = 0)
    (hψ : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝 t,
      ∫ x, ‖ψ s x‖ ^ 2 ∂Manifold.frameVolume e.toFun ≤ (ε * (s - t)) ^ 2) :
    HasDerivAt (fun s => ∫ x, ⟪ψ s x, φ s x⟫ ∂Manifold.frameVolume e.toFun) 0 t := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  set μ := Manifold.frameVolume e.toFun
  have hint : ∀ {f : M → ℝ}, Continuous f → Integrable f μ := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn hφ.continuousOn
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set W := μ.real univ + 1
  have hW : 0 < W := by positivity
  set ε := c / ((|B| + 1) * W)
  have hε : 0 < ε := by positivity
  filter_upwards [hψ ε hε, Icc_mem_nhds (sub_one_lt t) (lt_add_one t)] with s hs hst
  simp only [hψt, inner_zero_left, integral_zero, sub_zero, smul_zero, Real.norm_eq_abs]
  rcases eq_or_ne s t with rfl | hne
  · simp [hψt]
  set r := ε * |s - t|
  have hr : 0 < r := mul_pos hε (abs_pos.2 (sub_ne_zero.2 hne))
  have hpt : ∀ x, |⟪ψ s x, φ s x⟫| ≤ (|B| + 1) * (‖ψ s x‖ ^ 2 / r + r) := fun x => by
    have h1 : ‖φ s x‖ ≤ |B| + 1 :=
      (hB (s, x) ⟨hst, trivial⟩).trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))
    have h2 : ‖ψ s x‖ ≤ ‖ψ s x‖ ^ 2 / r + r := by
      rw [← sub_nonneg, show ‖ψ s x‖ ^ 2 / r + r - ‖ψ s x‖ =
        ((‖ψ s x‖ - r / 2) ^ 2 + 3 / 4 * r ^ 2) / r by field_simp; ring]
      positivity
    calc |⟪ψ s x, φ s x⟫| ≤ ‖ψ s x‖ * ‖φ s x‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖ψ s x‖ ^ 2 / r + r) * (|B| + 1) := mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
      _ = _ := mul_comm _ _
  calc |∫ x, ⟪ψ s x, φ s x⟫ ∂μ| ≤ ∫ x, |⟪ψ s x, φ s x⟫| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, (|B| + 1) * (‖ψ s x‖ ^ 2 / r + r) ∂μ := integral_mono
        (hint ((hψc s).inner (hφ.comp (continuous_const.prodMk continuous_id))).abs)
        (hint (continuous_const.mul ((((hψc s).norm.pow 2).div_const r).add continuous_const))) hpt
    _ = (|B| + 1) * ((∫ x, ‖ψ s x‖ ^ 2 ∂μ) / r + μ.real univ * r) := by
        rw [integral_const_mul, integral_add
          ((hint (f := fun x => ‖ψ s x‖ ^ 2) ((hψc s).norm.pow 2)).div_const r)
          (integrable_const r), integral_div, integral_const, smul_eq_mul]
    _ ≤ (|B| + 1) * (r + μ.real univ * r) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
        rw [div_le_iff₀ hr]
        refine hs.trans_eq ?_
        simp only [r, mul_pow, ← sq, sq_abs]
    _ = c * |s - t| := by
        simp only [r, ε, W]
        field_simp
        ring

/-- **A decaying kernel vector is not pure gauge at all times.**  Along a solution of time
dependent data with uniformly injective covariant derivatives near each time, a decaying section
in the kernel of the linearised operator with pure gauge forms at every time is zero. -/
theorem eq_zero_of_forms_pureGauge
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) (hGd : HasChainRule e F G)
    (hGc : ∀ g ∈ gaugeGroup M, ∀ t B, IsConnection B →
      G t (gaugeTransform e g B) = fun a x => star (g x) * G t B a x * g x)
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (hleft : ∀ t ≤ -R₀, F t = F (-R₀)) (hright : ∀ t, R₀ ≤ t → F t = F R₀)
    (hA : IsPathSolution e F G α β A)
    (hκ : ∀ t₀, ∃ κ > 0, ∀ᶠ s in 𝓝 t₀, ∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
      (∀ x, (ψ x).re = 0) → κ * ∫ x, ‖ψ x‖ ^ 2 ∂Manifold.frameVolume e.toFun ≤
        ∫ x, ∑ a, ‖covDeriv (F s) (A s) ψ a x‖ ^ 2 ∂Manifold.frameVolume e.toFun)
    {k : PairPath M} (hk : k ∈ sections e) (hL : pathLinearization e F G A k = 0)
    (hpure : ∀ t, ∃ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ ∧ (∀ x, (ψ x).re = 0) ∧
      (k t).2 = covDeriv (F t) (A t) ψ) : k = 0 := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have := Manifold.isOpenPosMeasure_frameVolume e.isFrame
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  set μ := Manifold.frameVolume e.toFun
  have hint : ∀ {f : M → ℝ}, Continuous f → Integrable f μ := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨hγ, hb, hcre, δ, hδ, hbd⟩ := hk
  choose η hηs hηre hkη using hpure
  set γ : ℝ → M → ℍ[ℝ] := fun t => (k t).1
  have hγs : IsSmoothFamily γ := hγ
  have hsl : ∀ t, Continuous (γ t) := fun t => (contMDiff_slice hγs t).continuous
  have hs : IsSmoothPath A := hA.2.1
  -- the function in square mean
  set ψ : ℝ → ℝ → M → ℍ[ℝ] := fun t s x => η s x - η t x - (s - t) • γ t x
  have hψc : ∀ t s, Continuous (ψ t s) := fun t s =>
    ((hηs s).continuous.sub (hηs t).continuous).sub ((hsl t).const_smul (s - t))
  have hψt : ∀ t x, ψ t t x = 0 := fun t x => by simp [ψ]
  have hsmall : ∀ t, ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝 t,
      ∫ x, ‖ψ t s x‖ ^ 2 ∂μ ≤ (ε * (s - t)) ^ 2 := by
    intro t ε hε
    have hd : ∀ {φ : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ → (∀ x, (φ x).re = 0) → ∀ a,
        IsSmoothFamily fun s x => covDeriv (F s) (A s) φ a x := fun hφ hre a =>
      (pathPureGauge_mem_smoothPaths hF hs hA.1 (ξ := fun _ => _) (hφ.comp contMDiff_snd)
        fun _ => hre).1.2 a
    set r : Fin 3 → ℝ → M → ℍ[ℝ] := fun a s x => (k s).2 a x -
      covDeriv (F s) (A s) (η t) a x - (s - t) • covDeriv (F s) (A s) (γ t) a x
    have hγre : ∀ x, (γ t x).re = 0 := fun x => (hcre t x).1
    have hr : ∀ a, IsSmoothFamily (r a) := fun a =>
      ((hb a).sub (hd (hηs t) (hηre t) a)).sub
        ((contMDiff_fst.sub contMDiff_const).smul (hd (contMDiff_slice hγs t) hγre a))
    have hr' : ∀ a x, deriv (fun s => r a s x) t = 0 := fun a x => by
      have h1 : deriv (fun s => (k s).2 a x) t =
          (pathOperatorAt e F G t (A t) (k t)).2 a x :=
        sub_eq_zero.1 (congrFun (congrFun (congrArg Prod.snd (congrFun hL t)) a) x)
      have h2 : deriv (fun s => covDeriv (F s) (A s) (η t) a x) t =
          (pathOperatorAt e F G t (A t)
            ((fun x => deriv (fun _ : ℝ => η t x) t), covDeriv (F t) (A t) (η t))).2 a x :=
        sub_eq_zero.1 (congrFun (congrFun (congrArg Prod.snd (pathLinearization_pureGauge hF hGd
          hGc hA (ξ := fun _ => η t) ((hηs t).comp contMDiff_snd) (fun _ => hηre t) t)) a) x)
      have hsmooth : ∀ {p : ℝ → M → ℍ[ℝ]}, IsSmoothFamily p →
          HasDerivAt (fun s => p s x) (deriv (fun s => p s x) t) t := fun hp =>
        ((contDiff_time hp x).differentiable (by simp) t).hasDerivAt
      have h3 := ((hsmooth (p := fun s x => (k s).2 a x) (hb a)).fun_sub
        (hsmooth (hd (hηs t) (hηre t) a))).fun_sub
        (((hasDerivAt_id t).sub_const t).fun_smul (hsmooth (hd (contMDiff_slice hγs t) hγre a)))
      simp only [id_eq, sub_self, zero_smul, zero_add, one_smul] at h3
      rw [h3.deriv, h1, h2]
      simp only [pathOperatorAt, extendedHessian, Prod.snd_add, Pi.add_apply, ← hkη,
        deriv_const]
      simp [γ, covDeriv, OrientedFrame.deriv, Manifold.frameDeriv, mfderiv_const, Ring.lie_def]
      exact add_zero _
    obtain ⟨κ, hκ0, hev⟩ := hκ t
    set W := μ.real univ + 1
    have hW : 0 < W := by positivity
    set ε' := min 1 (ε ^ 2 * κ / (3 * W))
    have hε' : 0 < ε' := lt_min one_pos (by positivity)
    have hsm : ∀ᶠ s in 𝓝 t, ∀ x ∈ univ, ∀ a, ‖deriv (fun u => r a u x) s‖ < ε' := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ =>
        eventually_all.2 fun a => ?_
      have hc := (contMDiff_timeDeriv (hr a)).continuous
      have h0 : Tendsto (fun p : ℝ × M => ‖deriv (fun u => r a u p.2) p.1‖) (𝓝 (t, x)) (𝓝 0) :=
        hc.norm.tendsto' _ _ (by simp only [hr', norm_zero])
      exact h0.eventually (eventually_lt_nhds hε')
    obtain ⟨d, hd0, hball⟩ := Metric.eventually_nhds_iff_ball.1 hsm
    filter_upwards [hev, Metric.ball_mem_nhds t hd0] with s hs' hsd
    have hrs : ∀ a x, ‖r a s x‖ ≤ ε' * |s - t| := fun a x => by
      have h := (convex_ball t d).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun u => r a u x) (f' := fun u => deriv (fun v => r a v x) u)
        (fun u _ => (((contDiff_time (hr a) x).differentiable (by simp) u).hasDerivAt
          ).hasDerivWithinAt)
        (fun u hu => (hball u hu x trivial a).le) (Metric.mem_ball_self hd0) hsd
      have h0 : r a t x = 0 := by simp [r, hkη]
      simpa [h0] using h
    have hlin : ∀ a x, covDeriv (F s) (A s) (ψ t s) a x = r a s x := fun a x => by
      have hm : ∀ {p : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ p →
          MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) p x := fun hp => (hp x).mdifferentiableAt (by simp)
      have hγc : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ((s - t) • γ t) :=
        (contMDiff_const (I' := 𝓘(ℝ, ℝ))).smul (contMDiff_slice hγs t)
      have hψm : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (ψ t s) := ((hηs s).sub (hηs t)).sub hγc
      have h1 : (F s).deriv a (η s) x = (F s).deriv a (ψ t s) x + (F s).deriv a (η t) x +
          (s - t) • (F s).deriv a (γ t) x := by
        rw [← (F s).deriv_const_smul a (s - t) (hm (contMDiff_slice hγs t)),
          ← (F s).deriv_fun_add a (hm hψm) (hm (hηs t)),
          ← (F s).deriv_fun_add a (p := fun y => ψ t s y + η t y) (hm (hψm.add (hηs t))) (hm hγc)]
        congr 1
        funext y
        simp [ψ]
        abel
      simp only [r, hkη s, covDeriv, h1]
      simp only [ψ, Ring.lie_def, mul_sub, sub_mul, smul_add, smul_sub, mul_smul_comm,
        smul_mul_assoc]
      abel
    have hψm : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (ψ t s) :=
      ((hηs s).sub (hηs t)).sub
        ((contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := s - t)).smul (contMDiff_slice hγs t))
    have h1 := hs' (ψ t s) hψm fun x => by simp [ψ, hηre, hγre]
    have h2 : ∫ x, ∑ a, ‖covDeriv (F s) (A s) (ψ t s) a x‖ ^ 2 ∂μ ≤
        3 * ((ε' * |s - t|) ^ 2 * μ.real univ) := by
      refine (integral_mono (hint (continuous_finsetSum _ fun a _ => ?_)) (integrable_const
        (3 * (ε' * |s - t|) ^ 2)) fun x => ?_).trans_eq (by simp; ring)
      · simp only [hlin]
        exact (contMDiff_slice (hr a) s).continuous.norm.pow 2
      · simp only [hlin, Fin.sum_univ_three]
        have := fun a => pow_le_pow_left₀ (norm_nonneg _) (hrs a x) 2
        linarith [this 0, this 1, this 2]
    have hε'2 : 3 * W * ε' ^ 2 ≤ ε ^ 2 * κ :=
      calc 3 * W * ε' ^ 2 ≤ 3 * W * ε' := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            nlinarith [min_le_left 1 (ε ^ 2 * κ / (3 * W))]
        _ ≤ 3 * W * (ε ^ 2 * κ / (3 * W)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = ε ^ 2 * κ := by field_simp
    refine le_of_mul_le_mul_left (h1.trans (h2.trans ?_)) hκ0
    rw [mul_pow, mul_pow, sq_abs]
    nlinarith [mul_le_mul_of_nonneg_right hε'2 (sq_nonneg (s - t)),
      mul_nonneg (sq_nonneg ε') (sq_nonneg (s - t))]
  -- the two functions of the time
  set J : ℝ → M → ℝ := fun t x => (e.transition (F t) x).det
  have hJs : IsSmoothFamily J := contMDiff_det_transition hF
  have hJp : ∀ t x, 0 < J t x := fun t x => det_transition_pos e (F t) x
  have hJi : IsSmoothFamily fun t x => (J t x)⁻¹ := hJs.inv₀ fun p => (hJp p.1 p.2).ne'
  set Φ : ℝ → M → ℍ[ℝ] := fun t x => (J t x)⁻¹ • γ t x
  have hΦs : IsSmoothFamily Φ := hJi.smul hγs
  have hΦd : ∀ t x, deriv (fun s => Φ s x) t =
      (J t x)⁻¹ • covAdjoint (F t) (A t) (k t).2 x := fun t x => by
    have h1 : deriv (fun s => γ s x) t =
        (pathOperatorAt e F G t (A t) (k t)).1 x :=
      sub_eq_zero.1 (congrFun (congrArg Prod.fst (congrFun hL t)) x)
    have h2 : HasDerivAt (fun s => Φ s x) _ t :=
      ((hasDerivAt_det_transition hF t x).inv (hJp t x).ne').fun_smul
        ((contDiff_time hγs x).differentiable (by simp) t).hasDerivAt
    rw [h2.deriv, h1]
    simp only [pathOperatorAt, extendedHessian, Prod.fst_add, Pi.add_apply, Pi.inv_apply,
      smul_add, smul_smul]
    rw [show -((pathVelocity e F t x).trace * J t x) / J t x ^ 2 =
      -((J t x)⁻¹ * (pathVelocity e F t x).trace) by
        have := (hJp t x).ne'; field_simp]
    simp only [neg_smul, γ]
    abel
  have hwith : ∀ (φ : ℝ → M → ℍ[ℝ]), IsSmoothFamily φ → ∀ t,
      HasDerivAt (fun s => ∫ x, ⟪η s x, φ s x⟫ ∂μ)
        (∫ x, ⟪γ t x, φ t x⟫ + ⟪η t x, deriv (fun s => φ s x) t⟫ ∂μ) t := by
    intro φ hφ t
    have hφc := hφ.continuous
    have hφsl : ∀ s, Continuous (φ s) := fun s => (contMDiff_slice hφ s).continuous
    have h1 := hasDerivAt_integral_family e
      (f := fun s x => ⟪η t x + (s - t) • γ t x, φ s x⟫)
      (f' := fun s x => ⟪η t x + (s - t) • γ t x, deriv (fun u => φ u x) s⟫ + ⟪γ t x, φ s x⟫)
      (fun s => ((hηs t).continuous.add ((hsl t).const_smul (s - t))).inner (hφsl s))
      (((((hηs t).continuous.comp continuous_snd).add
        ((continuous_fst.sub continuous_const).smul ((hsl t).comp continuous_snd))).inner
          (contMDiff_timeDeriv hφ).continuous).add (((hsl t).comp continuous_snd).inner hφc))
      (fun s x => ((((hasDerivAt_id s).sub_const t).smul_const (γ t x)).const_add
        (η t x)).congr_deriv (one_smul ℝ _) |>.inner ℝ
          ((contDiff_time hφ x).differentiable (by simp) s).hasDerivAt) t
    have h2 := hasDerivAt_integral_inner_of_small e (hψc t) hφc (hψt t) (hsmall t)
    refine ((h1.fun_add h2).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
    · simp only [sub_self, zero_smul, add_zero]
      exact integral_congr_ae (ae_of_all _ fun x => add_comm _ _)
    · dsimp only
      rw [← integral_add (hint (f := fun x => ⟪η t x + (s - t) • γ t x, φ s x⟫)
        (((hηs t).continuous.add ((hsl t).const_smul (s - t))).inner (hφsl s)))
        (hint (f := fun x => ⟪ψ t s x, φ s x⟫) ((hψc t s).inner (hφsl s)))]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [← inner_add_left, ψ]
      congr 1
      abel
  obtain ⟨C, hC⟩ := hbd 0 []
  have hγb : ∀ t x, ‖γ t x‖ ≤ |C| * Real.exp (-δ * |t|) := fun t x => (hC t trivial x).1.trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  obtain ⟨D, hD⟩ := ((isCompact_Icc (a := -R₀) (b := R₀)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn hJi.continuous.continuousOn
  have hJb : ∀ t x, (J t x)⁻¹ ≤ |D| := fun t x => by
    obtain ⟨t₀, ht₀, he⟩ : ∃ t₀ ∈ Icc (-R₀) R₀, F t = F t₀ := by
      by_cases ht : t ∈ Icc (-R₀) R₀
      · exact ⟨t, ht, rfl⟩
      rcases lt_or_ge t (-R₀) with h | h
      · exact ⟨-R₀, ⟨le_rfl, by linarith⟩, hleft t h.le⟩
      · exact ⟨R₀, ⟨by linarith, le_rfl⟩, hright t (not_le.1 fun h' => ht ⟨h, h'⟩).le⟩
    refine le_of_eq_of_le (by simp [J, he]) (((le_abs_self _).trans
      (hD (t₀, x) ⟨ht₀, trivial⟩)).trans (le_abs_self D))
  -- the function stays bounded in square mean
  set n : ℝ → ℝ := fun t => ∫ x, ‖η t x‖ ^ 2 ∂μ
  have hn : ∀ t, HasDerivAt n (2 * ∫ x, ⟪η t x, γ t x⟫ ∂μ) t := fun t => by
    have hη : IsSmoothFamily fun (_ : ℝ) => η t := (hηs t).comp contMDiff_snd
    have h1 := hwith _ hη t
    have h2 : HasDerivAt (fun s => ∫ x, ⟪ψ t s x, ψ t s x⟫ ∂μ) 0 t := by
      rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [hsmall t 1 one_pos, Metric.ball_mem_nhds t hc] with s hs' hsc
      simp only [hψt, inner_zero_left, integral_zero, sub_zero, smul_zero,
        real_inner_self_eq_norm_sq]
      rw [Real.norm_of_nonneg (integral_nonneg fun x => sq_nonneg _), Real.norm_eq_abs]
      refine hs'.trans ?_
      rw [one_mul, ← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right (le_of_lt hsc) (abs_nonneg _)
    have h3 : HasDerivAt (fun s => 2 * (s - t) * ∫ x, ⟪ψ t s x, γ t x⟫ ∂μ) 0 t := by
      refine ((((hasDerivAt_id t).sub_const t).const_mul (2 : ℝ)).fun_mul
        (hasDerivAt_integral_inner_of_small e (φ := fun _ => γ t) (hψc t)
          ((hsl t).comp continuous_snd) (hψt t) (hsmall t))).congr_deriv ?_
      simp [hψt]
    have h4 : HasDerivAt (fun s => (s - t) ^ 2 * ∫ x, ‖γ t x‖ ^ 2 ∂μ) 0 t :=
      ((((hasDerivAt_id t).sub_const t).fun_pow 2).mul_const _).congr_deriv (by simp)
    refine ((((h1.const_mul 2).sub_const (n t)).fun_add h2).fun_add (h3.fun_add h4)
      |>.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
    · simp [real_inner_comm]
    · simp only [n, ← integral_const_mul]
      have i1 := hint ((hηs s).continuous.inner (hηs t).continuous)
      have i2 := hint ((hψc t s).inner (hψc t s))
      have i3 := hint ((hψc t s).inner (hsl t))
      have i4 : Integrable (fun x => ‖γ t x‖ ^ 2) μ := hint ((hsl t).norm.pow 2)
      have i5 : Integrable (fun x => ‖η t x‖ ^ 2) μ := hint ((hηs t).continuous.norm.pow 2)
      have e1 : Integrable (fun x => 2 * ⟪η s x, η t x⟫ - ‖η t x‖ ^ 2) μ :=
        (i1.const_mul 2).sub i5
      have e2 : Integrable (fun x => 2 * ⟪η s x, η t x⟫ - ‖η t x‖ ^ 2 +
          ⟪ψ t s x, ψ t s x⟫) μ := e1.add i2
      have e3 : Integrable (fun x => 2 * (s - t) * ⟪ψ t s x, γ t x⟫ +
          (s - t) ^ 2 * ‖γ t x‖ ^ 2) μ := (i3.const_mul _).add (i4.const_mul _)
      rw [← integral_sub (i1.const_mul 2) i5, ← integral_add e1 i2,
        ← integral_add (i3.const_mul _) (i4.const_mul _), ← integral_add e2 e3]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [ψ, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm (η t x) (η s x),
        real_inner_comm (η t x) (γ t x), real_inner_comm (η s x) (γ t x)]
      ring
  have hn0 : ∀ t, 0 ≤ n t := fun t => integral_nonneg fun x => sq_nonneg _
  have hN : ∀ t, ∫ x, ‖η t x‖ ∂μ ≤ n t + (μ.real univ + 1) := fun t => by
    calc ∫ x, ‖η t x‖ ∂μ ≤ ∫ x, ‖η t x‖ ^ 2 + 1 ∂μ := integral_mono
          (hint (hηs t).continuous.norm)
          (hint (((hηs t).continuous.norm.pow 2).add continuous_const))
          fun x => by nlinarith [sq_nonneg (‖η t x‖ - 1), norm_nonneg (η t x)]
      _ = n t + μ.real univ := by
          rw [integral_add (hint (f := fun x => ‖η t x‖ ^ 2) ((hηs t).continuous.norm.pow 2))
            (integrable_const 1)]
          simp [n]
      _ ≤ _ := by linarith
  have hpair : ∀ (w : M → ℝ) (B : ℝ), 0 ≤ B → (∀ x, |w x| ≤ B) → Continuous w → ∀ t,
      |∫ x, w x * ⟪η t x, γ t x⟫ ∂μ| ≤
        B * (|C| * Real.exp (-δ * |t|)) * (n t + (μ.real univ + 1)) := fun w B hB hw hwc t => by
    calc |∫ x, w x * ⟪η t x, γ t x⟫ ∂μ| ≤ ∫ x, |w x * ⟪η t x, γ t x⟫| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, B * (|C| * Real.exp (-δ * |t|)) * ‖η t x‖ ∂μ := integral_mono
          (hint (hwc.mul ((hηs t).continuous.inner (hsl t))).abs)
          (hint ((hηs t).continuous.norm.const_mul _)) fun x => by
            rw [abs_mul, mul_assoc]
            exact mul_le_mul (hw x) ((abs_real_inner_le_norm _ _).trans ((mul_comm _ _).le.trans
              (mul_le_mul_of_nonneg_right (hγb t x) (norm_nonneg _)))) (abs_nonneg _) hB
      _ ≤ _ := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hN t) (by positivity)
  set S := μ.real univ + 1
  have hS : 0 < S := by positivity
  obtain ⟨K, hK⟩ := exists_forall_le_of_abs_deriv_le (f := fun t => Real.log (n t + S))
    (C := 2 * |C|) hδ
    (fun t => ((hn t).add_const S).log (add_pos_of_nonneg_of_pos (hn0 t) hS).ne') fun t => by
      have h1 := hpair (fun _ => 1) 1 zero_le_one (fun _ => by simp) continuous_const t
      simp only [one_mul] at h1
      have hp : 0 < n t + S := add_pos_of_nonneg_of_pos (hn0 t) hS
      rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_mul, abs_two]
      linarith
  have hnb : ∀ t, n t + S ≤ Real.exp K := fun t =>
    (Real.log_le_iff_le_exp (add_pos_of_nonneg_of_pos (hn0 t) hS)).1 (hK t)
  -- the monotone function
  set h : ℝ → ℝ := fun t => ∫ x, ⟪η t x, Φ t x⟫ ∂μ
  set g : ℝ → ℝ := fun t => ∫ x,
    (J t x)⁻¹ * (⟪γ t x, γ t x⟫ + ∑ a, ⟪(k t).2 a x, (k t).2 a x⟫) ∂μ
  have hJc : ∀ t, Continuous fun x => (J t x)⁻¹ := fun t => (contMDiff_slice hJi t).continuous
  have hks : ∀ t a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ((k t).2 a) := fun t a =>
    contMDiff_slice (F := fun t x => (k t).2 a x) (hb a) t
  have hkc : ∀ t a, Continuous ((k t).2 a) := fun t a => (hks t a).continuous
  have hh : ∀ t, HasDerivAt h (g t) t := fun t => by
    refine (hwith Φ hΦs t).congr_deriv ?_
    set f := F t
    have hρ : ∀ x, Manifold.frameRatio e.isFrame f.toFun x = (J t x)⁻¹ := fun x => by
      rw [Manifold.frameRatio, ← transition_eq_frameMatrix]
      exact congrArg (·⁻¹) (abs_of_pos (hJp t x))
    have hca : Continuous (covAdjoint f (A t) (k t).2) :=
      (isSmoothPair_extendedHessian f (hA.1 t) (u := ((0 : M → ℍ[ℝ]), (k t).2))
        ⟨contMDiff_const, fun _ => by simp,
          fun a => ⟨hks t a, fun x => (hcre t x).2 a⟩⟩).1.continuous
    have hgreen : ∫ x, (J t x)⁻¹ * ⟪η t x, covAdjoint f (A t) (k t).2 x⟫ ∂μ =
        ∫ x, (J t x)⁻¹ * ∑ a, ⟪(k t).2 a x, (k t).2 a x⟫ ∂μ := by
      have h1 := integral_inner_covAdjoint_covDeriv f (hA.1 t) (hηs t) (hηs t)
      rw [Manifold.integral_frameVolume_eq_integral_frameRatio_smul e.isFrame f.isFrame,
        Manifold.integral_frameVolume_eq_integral_frameRatio_smul e.isFrame f.isFrame] at h1
      simp only [hρ, smul_eq_mul] at h1
      rw [hkη t]
      refine Eq.trans ?_ h1
      exact integral_congr_ae (ae_of_all _ fun x => congrArg _ (real_inner_comm _ _))
    simp only [hΦd, Φ, real_inner_smul_right, g, mul_add]
    have i1 : Integrable (fun x => (J t x)⁻¹ * ⟪γ t x, γ t x⟫) μ :=
      hint ((hJc t).mul ((hsl t).inner (hsl t)))
    have i2 : Integrable (fun x => (J t x)⁻¹ * ⟪η t x, covAdjoint f (A t) (k t).2 x⟫) μ :=
      hint ((hJc t).mul ((hηs t).continuous.inner hca))
    have i3 : Integrable (fun x => (J t x)⁻¹ * ∑ a, ⟪(k t).2 a x, (k t).2 a x⟫) μ :=
      hint ((hJc t).mul (continuous_finsetSum _ fun a _ => (hkc t a).inner (hkc t a)))
    rw [integral_add i1 i2, integral_add i1 i3, hgreen]
  have hg0 : ∀ t x, 0 ≤ (J t x)⁻¹ * (⟪γ t x, γ t x⟫ + ∑ a, ⟪(k t).2 a x, (k t).2 a x⟫) :=
    fun t x => mul_nonneg (inv_nonneg.2 (hJp t x).le) (add_nonneg real_inner_self_nonneg
      (Finset.sum_nonneg fun a _ => real_inner_self_nonneg))
  have hmono : Monotone h := monotone_of_hasDerivAt_nonneg hh fun t => integral_nonneg (hg0 t)
  have hhb : ∀ t, |h t| ≤ |D| * (|C| * Real.exp (-δ * |t|)) * Real.exp K := fun t => by
    have h1 := hpair (fun x => (J t x)⁻¹) |D| (abs_nonneg D)
      (fun x => by rw [abs_of_nonneg (inv_nonneg.2 (hJp t x).le)]; exact hJb t x) (hJc t) t
    simp only [h, Φ, real_inner_smul_right]
    exact h1.trans (mul_le_mul_of_nonneg_left (hnb t) (by positivity))
  have hlim : ∀ l : Filter ℝ, Tendsto (fun t : ℝ => |t|) l atTop → Tendsto h l (𝓝 0) :=
    fun l hl => by
      refine squeeze_zero_norm hhb ?_
      simpa using (((Real.tendsto_exp_atBot.comp
        (hl.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul |C|).const_mul |D|).mul_const
          (Real.exp K)
  have hh0 : ∀ t, h t = 0 := fun t => le_antisymm
    (hmono.ge_of_tendsto (hlim _ tendsto_abs_atTop_atTop) t)
    (hmono.le_of_tendsto (hlim _ tendsto_abs_atBot_atTop) t)
  refine funext fun t => ?_
  have hgt : g t = 0 := (hh t).unique
    ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (.of_forall hh0))
  have hz := fun x => congrFun ((Continuous.ae_eq_iff_eq μ ((hJc t).mul (((hsl t).inner
    (hsl t)).add (continuous_finsetSum _ fun a _ => (hkc t a).inner (hkc t a))))
      continuous_const).1 ((integral_eq_zero_iff_of_nonneg (hg0 t) (hint ((hJc t).mul
        (((hsl t).inner (hsl t)).add
          (continuous_finsetSum _ fun a _ => (hkc t a).inner (hkc t a)))))).1 hgt)) x
  have hz' := fun x => (add_eq_zero_iff_of_nonneg real_inner_self_nonneg
    (Finset.sum_nonneg fun a _ => real_inner_self_nonneg)).1
      ((mul_eq_zero.1 (hz x)).resolve_left (inv_ne_zero (hJp t x).ne'))
  exact Prod.ext (funext fun x => inner_self_eq_zero.1 (hz' x).1)
    (funext fun a => funext fun x => inner_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => real_inner_self_nonneg).1 (hz' x).2 a
        (Finset.mem_univ a)))

end FarTopology.InstantonClosed.Cylinder

end

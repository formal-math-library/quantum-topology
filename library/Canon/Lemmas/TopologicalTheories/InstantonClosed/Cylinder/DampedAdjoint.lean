/-
The adjoint of the damped linearised operator of a trajectory on decaying sections.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.GaugeRow
import Canon.Lemmas.TopologicalTheories.InstantonFloer.EnergyIdentity
import Canon.Lemmas.TopologicalTheories.InstantonFloer.SliceDecay
import Canon.Lemmas.InstantonFloer.Closed.GradientDerivSymmetric

/-!
# Decaying solutions of a damped adjoint equation

Along a trajectory let a decaying path of pairs `(η, b)` solve the adjoint equation of the
linearised operator whose function row is damped by a non-increasing rate `c`:
`η' = -d_A^* b - c η` and `b' = -d_A η - (*d_A + D grad π) b`.  The derivative of
`-⟨η', η⟩ - c ‖η‖² / 2` is `-‖d_A η‖² - ‖η'‖² + c' ‖η‖² / 2`, so the function is constant in
time, hence zero, and the form lies in the Coulomb gauge.

## Main results

* `FarTopology.InstantonClosed.Cylinder.eq_zero_of_damped_adjoint`: the vanishing.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set MeasureTheory Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

variable (e) in
/-- The covariant derivative of functions and the covariant divergence are adjoint. -/
theorem integral_inner_covAdjoint_eq_l2Inner {B b : Form M} (hB : IsConnection B)
    (hb : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (b a)) {g : M → ℍ[ℝ]}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) :
    ∫ x, ⟪covAdjoint e B b x, g x⟫ ∂Manifold.frameVolume e.toFun =
      l2Inner e b (covDeriv e B g) := by
  have h := integral_inner_extendedHessian e B hB ((0 : M → ℍ[ℝ]), b) (g, 0)
    contMDiff_const hb hg fun _ => contMDiff_const
  have hc : ∀ a x, starCovCurl e B 0 a x = 0 := fun a x => by
    simp [starCovCurl, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
      Ring.lie_def]
    exact sub_self _
  simpa [pairInner, extendedHessian, hc, l2Inner] using h

variable {P : PerturbationFamily e} {π : P.Element} {α β : Form M} {A : ℝ → Form M}

/-- **The damped adjoint has no functions.**  A decaying solution of the adjoint equation damped
by a non-increasing bounded rate has zero function and is in the Coulomb gauge. -/
theorem eq_zero_of_damped_adjoint (hA : IsFlowLine P π α β A) {c c' : ℝ → ℝ}
    (hc : ∀ t, HasDerivAt c (c' t) t) (hneg : ∀ t, c' t ≤ 0) (hbd : ∃ K, ∀ t, |c t| ≤ K)
    {w : PairPath M} (hw : w ∈ sections e)
    (heq : ∀ t, timeDeriv w t = -hessian P π (A t) (w t) - (c t • (w t).1, 0)) (t : ℝ) :
    (w t).1 = 0 ∧ covAdjoint e (A t) (w t).2 = 0 := by
  obtain ⟨hw₁, hw₂, hre, δ, hδ, hdec⟩ := hw
  obtain ⟨K, hK⟩ := hbd
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have := Manifold.isOpenPosMeasure_frameVolume e.isFrame
  set μ := Manifold.frameVolume e.toFun
  set η : ℝ → M → ℍ[ℝ] := fun t => (w t).1
  set b : ℝ → Form M := fun t => (w t).2
  have hηs : IsSmoothFamily η := hw₁
  have hbs : IsSmoothPath b := hw₂
  set η' : ℝ → M → ℍ[ℝ] := fun t x => deriv (fun s => η s x) t
  have hη' : IsSmoothFamily η' := contMDiff_timeDeriv hηs
  have hsA : IsSmoothPath A := hA.2.1
  have hint : ∀ {f : M → ℝ}, Continuous f → Integrable f μ := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcs : ∀ {F : ℝ → M → ℍ[ℝ]}, IsSmoothFamily F → ∀ s, Continuous (F s) :=
    fun hF s => (contMDiff_slice hF s).continuous
  have hη'e : ∀ t x, η' t x = -covAdjoint e (A t) (b t) x - c t • η t x := fun t x => by
    have h := congrFun (congrArg Prod.fst (heq t)) x
    simpa [timeDeriv, hessian, extendedHessian] using h
  have hb'e : ∀ t a x, formVelocity b t a x = -covDeriv e (A t) (η t) a x -
      starCovCurl e (A t) (b t) a x - P.gradientDeriv π (A t) (b t) a x := fun t a x => by
    have h := congrFun (congrFun (congrArg Prod.snd (heq t)) a) x
    simp [timeDeriv, hessian, extendedHessian] at h
    simp only [formVelocity]
    rw [h]
    abel
  set D : ℝ → Form M := fun s => covDeriv e (A s) (η s)
  have hDs : IsSmoothPath D := isSmoothFamily_covDeriv hsA hηs
  have hbc : ∀ t, IsConnection (b t) := fun t a =>
    ⟨contMDiff_slice (F := fun t => b t a) (hbs a) t, fun x => (hre t x).2 a⟩
  have hDc : ∀ t, IsConnection (D t) := fun t a =>
    ⟨contMDiff_slice (F := fun t => D t a) (hDs a) t, fun x => by
      simp [D, covDeriv, Ring.lie_def, re_deriv_eq_zero e (contMDiff_slice hηs t)
        (fun y => (hre t y).1) a x, (hA.1 t a).2 x, η, (hre t x).1]
      ring⟩
  set N : ℝ → ℝ := fun t => ∫ x, ⟪η t x, η t x⟫ ∂μ
  set p : ℝ → ℝ := fun t => ∫ x, ⟪η' t x, η t x⟫ ∂μ
  set G : ℝ → ℝ := fun t => ∫ x, ⟪η' t x, η' t x⟫ ∂μ
  have hN : ∀ t, HasDerivAt N (2 * p t) t := fun t => by
    refine (hasDerivAt_integral_family e (f' := fun s x => 2 * ⟪η' s x, η s x⟫)
      (fun s => (hcs hηs s).inner (hcs hηs s))
      (continuous_const.mul (hη'.continuous.inner hηs.continuous))
      (fun s x => ?_) t).congr_deriv (integral_const_mul _ _)
    have h := (((contDiff_time hηs x).differentiable (by simp) s).hasDerivAt).inner ℝ
      ((contDiff_time hηs x).differentiable (by simp) s).hasDerivAt
    exact h.congr_deriv (by rw [real_inner_comm _ (η s x)]; ring)
  have hpair : ∀ t {g : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g →
      l2Inner e (b t) (covDeriv e (A t) g) =
        -(∫ x, ⟪η' t x, g x⟫ ∂μ) - c t * ∫ x, ⟪η t x, g x⟫ ∂μ := fun t g hg => by
    rw [← integral_inner_covAdjoint_eq_l2Inner e (hA.1 t) (fun a => (hbc t a).1) hg,
      ← integral_neg, ← integral_const_mul,
      ← integral_sub (hint ((hcs hη' t).inner hg.continuous).fun_neg)
        (hint (continuous_const.fun_mul ((hcs hηs t).inner hg.continuous)))]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hη'e, inner_sub_left, inner_neg_left, real_inner_smul_left]
    ring
  set Q : ℝ → ℝ := fun t => l2Inner e (b t) (D t) + c t / 2 * N t
  set R : ℝ → ℝ := fun t => -l2Inner e (D t) (D t) - G t + c' t / 2 * N t
  have hQ : ∀ t, HasDerivAt Q (R t) t := fun t => by
    have hvel : ∀ a x, formVelocity D t a x = covDeriv e (A t) (η' t) a x +
        (starCovCurl e (A t) (D t) a x + P.gradientDeriv π (A t) (D t) a x) := fun a x => by
      rw [starCovCurl_add_gradientDeriv_covDeriv P π (hA.1 t) (contMDiff_slice hηs t)
        (fun y => (hre t y).1) a x]
      have hAx : HasDerivAt (fun s => A s a x) (vectorField P π (A t) a x) t :=
        hA.2.2.1 t a x ▸ hasDerivAt_formVelocity hsA t a x
      have hFx := ((contDiff_time hηs x).differentiable (by simp) t).hasDerivAt
      refine (((hasDerivAt_deriv_family e hηs a t x).fun_add
        ((hAx.fun_mul hFx).fun_sub (hFx.fun_mul hAx))).congr_deriv ?_).congr_of_eventuallyEq
          (.of_forall fun s => by simp [D, covDeriv, OrientedFrame.deriv, Ring.lie_def]) |>.deriv
      simp [covDeriv, OrientedFrame.deriv, Ring.lie_def, η']
      abel
    have hgc : ∀ {z : Form M}, IsConnection z → ∀ a,
        Continuous (P.gradientDeriv π (A t) z a) :=
      fun hz a => continuous_gradientDeriv P π (hA.1 t) hz a
    have hcc : ∀ {z : Form M}, IsConnection z → ∀ a, Continuous (starCovCurl e (A t) z a) :=
      fun {z} hz a => ((continuous_extendedHessian e (A t) (hA.1 t) (0, z) contMDiff_const
        fun i => (hz i).1).2 a).congr fun x => by
          simp [extendedHessian, covDeriv, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def,
            mfderiv_const, Ring.lie_def]
          exact zero_add _
    have hDv : ∀ a, Continuous (covDeriv e (A t) (η' t) a) := fun a =>
      hcs (isSmoothFamily_covDeriv hsA hη' a) t
    have e1 : l2Inner e (formVelocity b t) (D t) = -l2Inner e (D t) (D t) -
        (l2Inner e (starCovCurl e (A t) (b t)) (D t) +
          l2Inner e (P.gradientDeriv π (A t) (b t)) (D t)) := by
      simp only [l2Inner]
      rw [← integral_add (integrable_inner_forms e (hcc (hbc t)) (fun a => (hDc t a).1.continuous))
          (integrable_inner_forms e (hgc (hbc t)) (fun a => (hDc t a).1.continuous)),
        ← integral_neg, ← integral_sub (integrable_inner_forms e (fun a => (hDc t a).1.continuous)
          (fun a => (hDc t a).1.continuous)).fun_neg
          ((integrable_inner_forms e (hcc (hbc t)) (fun a => (hDc t a).1.continuous)).fun_add
          (integrable_inner_forms e (hgc (hbc t)) (fun a => (hDc t a).1.continuous)))]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [hb'e, D, inner_sub_left, inner_neg_left, ← Finset.sum_add_distrib,
        ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    have e2 : l2Inner e (b t) (formVelocity D t) = l2Inner e (b t) (covDeriv e (A t) (η' t)) +
        (l2Inner e (starCovCurl e (A t) (D t)) (b t) +
          l2Inner e (P.gradientDeriv π (A t) (D t)) (b t)) := by
      simp only [l2Inner]
      have hb0 : ∀ a, Continuous (b t a) := fun a => (hbc t a).1.continuous
      rw [← integral_add (integrable_inner_forms e (hcc (hDc t)) hb0)
          (integrable_inner_forms e (hgc (hDc t)) hb0),
        ← integral_add (integrable_inner_forms e hb0 hDv)
          ((integrable_inner_forms e (hcc (hDc t)) hb0).fun_add
          (integrable_inner_forms e (hgc (hDc t)) hb0))]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [hvel, inner_add_right, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by
        rw [real_inner_comm (b t a x), real_inner_comm (b t a x)]
    refine ((hasDerivAt_l2Inner e hbs hDs t).fun_add
      (((hc t).div_const 2).fun_mul (hN t))).congr_deriv ?_
    rw [e1, e2, l2Inner_starCovCurl_comm e (hA.1 t) (hbc t) (hDc t),
      l2Inner_gradientDeriv_comm P π (hA.1 t) (hbc t) (hDc t),
      hpair t (contMDiff_slice hη' t)]
    have hflip : l2Inner e (b t) (starCovCurl e (A t) (D t)) =
        l2Inner e (starCovCurl e (A t) (D t)) (b t) := by
      simp only [l2Inner, real_inner_comm]
    simp only [R, G, p, hflip, real_inner_comm (η t _) (η' t _)]
    ring
  have hN0 : ∀ t, 0 ≤ N t := fun t => integral_nonneg fun x => real_inner_self_nonneg
  have hR : ∀ t, R t ≤ 0 := fun t => by
    have h1 : 0 ≤ l2Inner e (D t) (D t) :=
      integral_nonneg fun x => Finset.sum_nonneg fun a _ => real_inner_self_nonneg
    have h2 : 0 ≤ G t := integral_nonneg fun x => real_inner_self_nonneg
    have h3 : c' t / 2 * N t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [hneg t]) (hN0 t)
    simp only [R]
    linarith
  obtain ⟨C₀, hC₀⟩ := hdec 0 []
  obtain ⟨C₁, hC₁⟩ := hdec 1 []
  have hQle : ∀ t, ‖Q t‖ ≤
      (|C₁| * |C₀| + K * (|C₀| * |C₀|)) * μ.real univ * Real.exp (-δ * |t|) := fun t => by
    have hE : Real.exp (-δ * |t|) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])
    have hb0 : ∀ x, ‖η t x‖ ≤ |C₀| * Real.exp (-δ * |t|) := fun x =>
      (hC₀ t trivial x).1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
    have hb1 : ∀ x, ‖η' t x‖ ≤ |C₁| * Real.exp (-δ * |t|) := fun x =>
      (hC₁ t trivial x).1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
    have hbound : ∀ {u v : M → ℍ[ℝ]} {C D : ℝ}, 0 ≤ C → 0 ≤ D →
        (∀ x, ‖u x‖ ≤ C * Real.exp (-δ * |t|)) → (∀ x, ‖v x‖ ≤ D * Real.exp (-δ * |t|)) →
        ‖∫ x, ⟪u x, v x⟫ ∂μ‖ ≤ C * D * μ.real univ * Real.exp (-δ * |t|) :=
      fun {u v C D} hC hD hu hv => by
      refine (norm_integral_le_of_norm_le_const (.of_forall fun x => ?_)).trans_eq
        (show C * D * Real.exp (-δ * |t|) * μ.real univ = _ by ring)
      refine (norm_inner_le_norm _ _).trans ((mul_le_mul (hu x) (hv x) (norm_nonneg _)
        (by positivity)).trans ?_)
      rw [show C * Real.exp (-δ * |t|) * (D * Real.exp (-δ * |t|)) =
        C * D * Real.exp (-δ * |t|) * Real.exp (-δ * |t|) by ring]
      exact mul_le_of_le_one_right (by positivity) hE
    have hQt : Q t = -p t - c t / 2 * N t := by
      simp only [Q, D, hpair t (contMDiff_slice hηs t), p, N]
      ring
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK t)
    rw [hQt]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_mul, add_mul, add_mul]
    refine add_le_add (hbound (abs_nonneg _) (abs_nonneg _) hb1 hb0) ?_
    rw [mul_assoc K, mul_assoc K]
    refine mul_le_mul ?_ ((hbound (abs_nonneg _) (abs_nonneg _) hb0 hb0).trans_eq (by ring))
      (norm_nonneg _) hK0
    rw [norm_div, Real.norm_eq_abs, Real.norm_two]
    linarith [hK t, abs_nonneg (c t)]
  have hlim : ∀ {l : Filter ℝ}, Tendsto (fun t => |t|) l atTop → Tendsto Q l (𝓝 0) := fun hl =>
    squeeze_zero_norm hQle (by
      simpa using (Real.tendsto_exp_atBot.comp
        (hl.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul _)
  have hanti : Antitone Q := antitone_of_hasDerivAt_nonpos hQ hR
  have hQz : ∀ t, Q t = 0 := fun t => le_antisymm
    (ge_of_tendsto (hlim tendsto_abs_atBot_atTop)
      ((eventually_le_atBot t).mono fun s hs => hanti hs))
    (le_of_tendsto (hlim tendsto_abs_atTop_atTop)
      ((eventually_ge_atTop t).mono fun s hs => hanti hs))
  have hGz : ∀ t, G t = 0 := fun t => by
    have h0 : R t = 0 := (hQ t).unique
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (.of_forall hQz))
    have h1 : 0 ≤ l2Inner e (D t) (D t) :=
      integral_nonneg fun x => Finset.sum_nonneg fun a _ => real_inner_self_nonneg
    have h2 : 0 ≤ G t := integral_nonneg fun x => real_inner_self_nonneg
    have h3 : c' t / 2 * N t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [hneg t]) (hN0 t)
    simp only [R] at h0
    linarith
  have hη'0 : ∀ t x, η' t x = 0 := fun t x => inner_self_eq_zero.1 (congrFun
    ((((hcs hη' t).inner (hcs hη' t)).ae_eq_iff_eq μ continuous_const).1
      ((integral_eq_zero_iff_of_nonneg (fun x => real_inner_self_nonneg)
        (hint ((hcs hη' t).inner (hcs hη' t)))).1 (hGz t))) x)
  have hη0 : ∀ t, η t = 0 := fun t => funext fun x => norm_le_zero_iff.1 <| by
    refine ge_of_tendsto (f := fun s => |C₀| * Real.exp (-δ * |s|)) (x := atTop) ?_
      (.of_forall fun s => ?_)
    · simpa using (Real.tendsto_exp_atBot.comp (tendsto_abs_atTop_atTop.const_mul_atTop_of_neg
        (neg_lt_zero.2 hδ))).const_mul |C₀|
    · rw [is_const_of_deriv_eq_zero ((contDiff_time hηs x).differentiable (by simp))
        (fun r => hη'0 r x) t s]
      exact (hC₀ s trivial x).1.trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  refine ⟨hη0 t, funext fun x => ?_⟩
  have h := hη'e t x
  simp only [η', hη0, Pi.zero_apply, deriv_const, smul_zero, sub_zero] at h
  simpa using h.symm

end FarTopology.InstantonClosed.Cylinder

/-
The trajectories over a reducible zero of monopole Floer theory.
-/
import Canon.Lemmas.MonopoleFloer.GaugeBlowUp
import Canon.Lemmas.MonopoleFloer.Tower.Path

/-!
# The trajectories over a flat connection

On the boundary of the blow-up, over a flat connection, the flow is that of the Dirac operator up to
positive factors.  A path that converges at both ends is a sum of finitely many eigenvectors, and it
goes from the largest to the smallest of their eigenvalues.

## Main results

* `MonopoleFloer.DiracBasis.exists_integral_inner_eq`: the coefficients of a trajectory.
* `MonopoleFloer.HasOneZero.isTrajectory_iff`: the trajectories.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ComplexConjugate Topology
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot Filter
open SeibergWitten (spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}

namespace DiracBasis

variable (h : HasOneZero he u q a) (F : DiracBasis he u q a)
include h

/-- The unit multiples of an eigenvector represent the same class. -/
theorem isRepresentedBy_line {A : CriticalClass he u q} {n : ℤ} {w w' : ℂ} (hw : ‖w‖ = 1)
    (hw' : ‖w'‖ = 1) (hA : A.IsRepresentedBy he u q ⟨a, 0, F.line n w⟩) :
    A.IsRepresentedBy he u q ⟨a, 0, F.line n w'⟩ := by
  obtain ⟨hc, rfl⟩ := hA
  have hu0 := h.field_ne_zero
  have hn := contMDiff_direction he u h.contMDiff_field hu0
  have hg : (fun _ : Y => w' / w) ∈ gaugeGroup Y :=
    const_mem_gaugeGroup (by rw [norm_div, hw, hw', div_one])
  have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (by simp [hw])
  have h1 : BlownUp.gauge (e := e) he u (fun _ => w' / w) ⟨a, 0, F.line n w⟩ =
      ⟨a, 0, F.line n w'⟩ := by
    refine BlownUp.ext (funext fun y => funext fun k => ?_) rfl (funext fun y => ?_)
    · simp [BlownUp.gauge, gaugeField, FrameHodge.frameDeriv_constant]
    · simp only [BlownUp.gauge, gaugeField, line, BlownUp.spinor_mk]
      rw [SeibergWitten.spinorSMul_spinorSMul
        (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y)), mul_div_cancel₀ _ hw0]
  have h2 : IsCriticalPoint he u q ⟨a, 0, F.line n w'⟩ := by
    rw [← h1]
    refine ⟨isConfiguration_gauge_point hu0 hn hg hc.1, ?_⟩
    rw [blownGradient_gauge_of_isTame hu0 hn hg h.isTame hc.1.1, hc.2]
    exact Prod.ext rfl (Prod.ext rfl (funext fun y => by simp [spinorSMul]))
  exact ⟨h2, (Quot.sound ⟨_, hg, h1.symm⟩).symm⟩

/-- **The coefficients of a solution of the flow equation** on the boundary of the blow-up are those
of a solution of the linear equation up to a positive factor. -/
theorem exists_integral_inner_eq {φ : ℝ → Y → ℍ[ℝ]} (hφ : IsSmoothFunctionFamily φ)
    (hφ' : ∀ t y, deriv (fun s => φ s y) t =
      -(reducibleDirac he u q a (φ t) y - rate he u q ⟨a, 0, φ t⟩ • φ t y)) :
    ∃ E : ℝ → ℝ, (∀ t, 0 < E t) ∧ ∀ n w t, ∫ y, ⟪F.line n w y, φ t y⟫ ∂frameVolume e =
      Real.exp (-(F.value n * t)) * E t * ∫ y, ⟪F.line n w y, φ 0 y⟫ ∂frameVolume e := by
  have hΛ : Continuous fun t => rate he u q ⟨a, 0, φ t⟩ :=
    (IsSmoothFunctionFamily.contDiff_integral he (IsSmoothFunctionFamily.inner hφ
      (v := fun t => spinorGradient he u q ⟨a, 0, φ t⟩) (contMDiff_spinorGradient_family
        h.contMDiff_field h.field_ne_zero h.isTame (z := fun t => (a, φ t))
        ⟨h.contMDiff.comp contMDiff_snd, hφ⟩ (r := fun _ => 0) contDiff_const))).continuous
  refine ⟨fun t => Real.exp (∫ s in (0 : ℝ)..t, rate he u q ⟨a, 0, φ s⟩), fun t => Real.exp_pos _,
    fun n w t => ?_⟩
  set L := F.line n w with hL
  have hLs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ L := F.contMDiff_line h n w
  set p : ℝ → ℝ := fun t => ∫ y, ⟪L y, φ t y⟫ ∂frameVolume e
  have h1 (t : ℝ) : HasDerivAt p ((rate he u q ⟨a, 0, φ t⟩ - F.value n) * p t) t := by
    refine (hasDerivAt_integral he (f := fun x : ℝ × Y => ⟪L x.2, φ x.1 x.2⟫)
      (IsSmoothFunctionFamily.inner (u := fun _ => L) (hLs.comp contMDiff_snd) hφ)
        t).congr_deriv ?_
    have h2 := integral_inner_reducibleDirac h.contMDiff_field h.field_ne_zero h.isTame h.contMDiff
      hLs (hφ.contMDiff t)
    have hD := contMDiff_reducibleDirac h.contMDiff_field h.field_ne_zero h.isTame h.contMDiff
      (hφ.contMDiff t)
    rw [hL, F.reducibleDirac_line h, ← hL] at h2
    simp only [Pi.smul_apply, real_inner_smul_left, integral_const_mul] at h2
    have h3 (y : Y) : deriv (fun s => ⟪L y, φ s y⟫) t =
        rate he u q ⟨a, 0, φ t⟩ * ⟪L y, φ t y⟫ - ⟪L y, reducibleDirac he u q a (φ t) y⟫ := by
      rw [((hasDerivAt_const t (L y)).inner ℝ (hφ.differentiableAt y t).hasDerivAt).deriv, hφ',
        inner_zero_left, add_zero, inner_neg_right, inner_sub_right, real_inner_smul_right]
      ring
    simp only [h3]
    rw [integral_sub, integral_const_mul, ← h2]
    · ring
    · exact (integrable_frameVolume he
        (hLs.continuous.inner (hφ.contMDiff t).continuous)).const_mul _
    · exact integrable_frameVolume he (hLs.continuous.inner hD.continuous)
  have h2 (t : ℝ) : HasDerivAt (fun t => Real.exp (F.value n * t -
      ∫ s in (0 : ℝ)..t, rate he u q ⟨a, 0, φ s⟩) * p t) 0 t := by
    refine ((((hasDerivAt_id t).const_mul (F.value n)).sub
      (hΛ.integral_hasStrictDerivAt 0 t).hasDerivAt).exp.mul (h1 t)).congr_deriv ?_
    simp
    ring
  have h3 := is_const_of_deriv_eq_zero (fun t => (h2 t).differentiableAt) (fun t => (h2 t).deriv)
    t 0
  simp only [mul_zero, intervalIntegral.integral_same, sub_zero, Real.exp_zero, one_mul] at h3
  change p t = _ * _ * p 0
  rw [← h3, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  simp

/-- A critical point that is a limit of a path on the boundary of the blow-up over the flat
connection is a unit multiple of an eigenvector. -/
private theorem exists_limit {A : CriticalClass he u q} {φ : ℝ → Y → ℍ[ℝ]}
    (hφ : IsSmoothFunctionFamily φ) {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated]
    (hl : ∃ c, A.IsRepresentedBy he u q c ∧ TendsToPoint e l (fun t => ⟨a, 0, φ t⟩) c) :
    ∃ (n : ℤ) (w : ℂ), ‖w‖ = 1 ∧ A.IsRepresentedBy he u q ⟨a, 0, F.line n w⟩ ∧
      ∀ k v, Tendsto (fun t => ∫ y, ⟪F.line k v y, φ t y⟫ ∂frameVolume e) l
        (𝓝 (if k = n then (conj v * w).re else 0)) := by
  obtain ⟨⟨b, r, ψ⟩, hc, hb, hr, hψ⟩ := hl
  obtain rfl : b = a := funext fun y =>
    tendsto_nhds_unique (tendsto_of_tendsSmoothly hb y) tendsto_const_nhds
  obtain rfl : r = 0 := tendsto_nhds_unique hr tendsto_const_nhds
  have hψs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ := hc.1.1.1.2
  have hψ1 : ∫ y, ‖ψ y‖ ^ 2 ∂frameVolume e = 1 := hc.1.1.2.2
  have h1 := hc.1.2
  rw [h.blownGradient_eq] at h1
  obtain ⟨n, w, -, hw⟩ := F.exists_eq (rate he u q ⟨b, 0, ψ⟩) ψ hψs
    (fun h0 => by simp [h0] at hψ1) (funext fun y => sub_eq_zero.1 (congrFun
      (congrArg (fun v : Tangent Y => v.2.2) h1) y))
  change ψ = F.line n w at hw
  subst hw
  refine ⟨n, w, ?_, hc, fun k v => ?_⟩
  · simp_rw [← real_inner_self_eq_norm_sq, F.integral_inner_line h, if_pos,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hψ1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero).1 hψ1
  · rw [← F.integral_inner_line h]
    have h2 := (F.contMDiff_line h k v).continuous
    exact tendsto_integral_inner he (fun _ => h2) (fun t => (hφ.contMDiff t).continuous) h2
      hψs.continuous (fun _ ε hε => .of_forall fun t x => by simpa using hε) hψ

end DiracBasis

/-- **The trajectories over a flat connection.** -/
theorem HasOneZero.isTrajectory_iff (h : HasOneZero he u q a) (F : DiracBasis he u q a)
    {A B : CriticalClass he u q} {γ : ℝ → BlownUp Y}
    (hγ : ∀ t, (γ t).form = a ∧ (γ t).radius = 0) :
    IsTrajectory he u q A B γ ↔ ∃ (z : ℤ →₀ ℂ) (hz : z.support.Nonempty), γ = F.path z ∧
      A.IsRepresentedBy he u q ⟨a, 0, F.vector (z.support.max' hz)⟩ ∧
        B.IsRepresentedBy he u q ⟨a, 0, F.vector (z.support.min' hz)⟩ := by
  constructor
  · obtain ⟨φ, rfl⟩ : ∃ φ : ℝ → Y → ℍ[ℝ], γ = fun t => ⟨a, 0, φ t⟩ :=
      ⟨fun t => (γ t).spinor, funext fun t => BlownUp.ext (hγ t).1 (hγ t).2 rfl⟩
    rintro ⟨h1, h2, h3, hA, hB⟩
    have hφ : IsSmoothFunctionFamily φ := h1.1.2
    obtain ⟨E, hE0, hE⟩ := F.exists_integral_inner_eq h hφ fun t y => by
      have h4 := h3 t
      rw [h.blownGradient_eq] at h4
      exact congrFun (congrArg (fun v : Tangent Y => v.2.2) h4) y
    obtain ⟨n, w, hw, hA, hn⟩ := F.exists_limit h hφ hA
    obtain ⟨m, v, hv, hB, hm⟩ := F.exists_limit h hφ hB
    let c (k : ℤ) : ℂ := ⟨∫ y, ⟪F.line k 1 y, φ 0 y⟫ ∂frameVolume e,
      ∫ y, ⟪F.line k Complex.I y, φ 0 y⟫ ∂frameVolume e⟩
    have hc (k : ℤ) (x : ℂ) : ∫ y, ⟪F.line k x y, φ 0 y⟫ ∂frameVolume e = (conj x * c k).re := by
      have h4 (x : ℂ) : Integrable (fun y => ⟪F.line k x y, φ 0 y⟫) (frameVolume e) :=
        integrable_frameVolume he
          ((F.contMDiff_line h k x).continuous.inner (hφ.contMDiff 0).continuous)
      rw [F.line_eq]
      simp only [Pi.add_apply, Pi.smul_apply, inner_add_left, real_inner_smul_left]
      rw [integral_add ((h4 _).const_mul _) ((h4 _).const_mul _), integral_const_mul,
        integral_const_mul]
      simp [c]
    have hcE (k : ℤ) (x : ℂ) (t : ℝ) : ∫ y, ⟪F.line k x y, φ t y⟫ ∂frameVolume e =
        Real.exp (-(F.value k * t)) * E t * (conj x * c k).re := by rw [hE, hc]
    have key {l : Filter ℝ} [l.NeBot] {n : ℤ} {w : ℂ} (hw : ‖w‖ = 1)
        (hl : ∀ k x, Tendsto (fun t => ∫ y, ⟪F.line k x y, φ t y⟫ ∂frameVolume e) l
          (𝓝 (if k = n then (conj x * w).re else 0))) : c n ≠ 0 ∧ ∀ k, c k ≠ 0 → k ≠ n →
            Tendsto (fun t => Real.exp (-((F.value k - F.value n) * t))) l (𝓝 0) := by
      simp only [hcE] at hl
      have h4 := hl n w
      rw [if_pos rfl, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq, hw, one_pow] at h4
      have h5 : (conj w * c n).re ≠ 0 := fun h0 => by
        simp only [h0, mul_zero] at h4
        exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h4)
      refine ⟨fun h0 => h5 (by simp [h0]), fun k hk hkn => ?_⟩
      have h6 := hl k (c k)
      rw [if_neg hkn, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re] at h6
      have h7 := Complex.normSq_pos.2 hk
      have h8 := (h6.div h4 one_ne_zero).mul_const ((conj w * c n).re / Complex.normSq (c k))
      rw [zero_div, zero_mul] at h8
      refine h8.congr fun t => ?_
      have h9 : -((F.value k - F.value n) * t) = -(F.value k * t) - -(F.value n * t) := by ring
      rw [h9, Real.exp_sub, Pi.div_apply]
      have h10 := (hE0 t).ne'
      have h11 := Real.exp_pos (-(F.value n * t))
      field_simp
    obtain ⟨hn0, hn⟩ := key hw hn
    obtain ⟨hm0, hm⟩ := key hv hm
    have hkn (k : ℤ) (hk : c k ≠ 0) : k ≤ n := by
      by_contra! hkn
      refine absurd (ge_of_tendsto (hn k hk hkn.ne') (b := 1) ?_) (by norm_num)
      filter_upwards [eventually_le_atBot 0] with t ht
      have h4 := sub_pos.2 (F.strictMono_value hkn)
      exact Real.one_le_exp (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos h4.le ht))
    have hkm (k : ℤ) (hk : c k ≠ 0) : m ≤ k := by
      by_contra! hkm
      refine absurd (ge_of_tendsto (hm k hk hkm.ne) (b := 1) ?_) (by norm_num)
      filter_upwards [eventually_ge_atTop 0] with t ht
      have h4 := sub_neg.2 (F.strictMono_value hkm)
      exact Real.one_le_exp (neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg h4.le ht))
    let z : ℤ →₀ ℂ := Finsupp.onFinset (Finset.Icc m n) c fun k hk =>
      Finset.mem_Icc.2 ⟨hkm k hk, hkn k hk⟩
    have hz (k : ℤ) : k ∈ z.support ↔ c k ≠ 0 := Finsupp.mem_support_iff
    have hzn : z.support.Nonempty := ⟨n, (hz n).2 hn0⟩
    have h4 : z.support.max' hzn = n :=
      le_antisymm (Finset.max'_le _ _ _ fun k hk => hkn k ((hz k).1 hk))
        (Finset.le_max' _ _ ((hz n).2 hn0))
    have h5 : z.support.min' hzn = m :=
      le_antisymm (Finset.min'_le _ _ ((hz m).2 hm0))
        (Finset.le_min' _ _ _ fun k hk => hkm k ((hz k).1 hk))
    refine ⟨z, hzn, funext fun t => ?_, ?_, ?_⟩
    · have hF := (F.isSmoothFunctionFamily_flow h z).contMDiff t
      have hEF : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (E t • F.flow z t) :=
        (E t • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hF
      have h6 : φ t = E t • F.flow z t := sub_eq_zero.1 (F.eq_zero _ ((hφ.contMDiff t).sub hEF)
        fun k x => by
          have hL := (F.contMDiff_line h k x).continuous
          change ∫ y, ⟪F.line k x y, φ t y - E t • F.flow z t y⟫ ∂frameVolume e = 0
          simp only [inner_sub_right, real_inner_smul_right]
          rw [integral_sub (integrable_frameVolume he (hL.inner (hφ.contMDiff t).continuous))
            ((integrable_frameVolume he (hL.inner hF.continuous)).const_mul _), integral_const_mul,
            F.integral_inner_line_flow h, hcE]
          change _ - E t * (_ * (conj x * c k).re) = 0
          ring)
      have h7 : ∫ y, ‖φ t y‖ ^ 2 ∂frameVolume e = 1 := (h2 t).2.2
      simp only [h6, Pi.smul_apply, norm_smul, mul_pow, integral_const_mul, Real.norm_eq_abs,
        sq_abs] at h7
      have h8 : E t = (√(∫ y, ‖F.flow z t y‖ ^ 2 ∂frameVolume e))⁻¹ := by
        rw [eq_inv_of_mul_eq_one_right h7, Real.sqrt_inv, Real.sqrt_sq (hE0 t).le, inv_inv]
      rw [h6, h8]
      rfl
    · rw [h4, ← F.line_one]
      exact F.isRepresentedBy_line h hw norm_one hA
    · rw [h5, ← F.line_one]
      exact F.isRepresentedBy_line h hv norm_one hB
  · rintro ⟨z, hz, rfl, hA, hB⟩
    have hz0 : z ≠ 0 := Finsupp.support_nonempty_iff.1 hz
    have h1 {n : ℤ} (hn : n ∈ z.support) : ‖‖z n‖⁻¹ • z n‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (Finsupp.mem_support_iff.1 hn))]
    exact ⟨F.isSmoothTangentPath_path h hz0, F.isConfiguration_path h hz0,
      F.tangentTimeDeriv_path h hz0,
      ⟨_, F.isRepresentedBy_line h norm_one (h1 (z.support.max'_mem hz)) (by rwa [F.line_one]),
        F.tendsToPoint_path_atBot h hz⟩,
      ⟨_, F.isRepresentedBy_line h norm_one (h1 (z.support.min'_mem hz)) (by rwa [F.line_one]),
        F.tendsToPoint_path_atTop h hz⟩⟩

end MonopoleFloer

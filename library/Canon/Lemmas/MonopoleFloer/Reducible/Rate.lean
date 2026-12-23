/-
The rate at which trajectories leave the boundary of the blow-up.
-/
import Canon.Lemmas.MonopoleFloer.CriticalKinds
import Canon.Lemmas.MonopoleFloer.Reducible.SpinorGradient
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trapezoid
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.GradientBound

/-!
# The rate of the distance from the reducible locus

The number `Λ (a, r, φ)` is the rate at which the distance `r` from the reducible locus decreases
along a trajectory.  It is continuous at the boundary of the blow-up.

## Main results

* `MonopoleFloer.exists_tendsto_rate`: the rate along paths that tend to a reducible class.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction direction_sq_add_sq_add_sq imQ)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

omit hu hu0 in
/-- The part of the rate that comes from the perturbation is a value of the derivative of the
perturbation. -/
private theorem exists_integral_blownPerturbation_eq (hu : ∀ x, u x ≠ 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {c : BlownUp Y}
    (hc : IsSmoothField (c.form, c.spinor)) (hr : 0 ≤ c.radius) :
    ∃ τ ∈ Icc 0 c.radius, ∫ y, ⟪c.spinor y, blownPerturbation q c y⟫ ∂frameVolume e =
      fieldInner e (fieldDerivative q ![((0, c.spinor) : Field Y)] (c.form, τ • c.spinor))
        (0, c.spinor) := by
  obtain ⟨a, r, φ⟩ := c
  have hφ : IsSmoothField ((0, φ) : Field Y) := ⟨contMDiff_const, hc.2⟩
  have hx (τ : ℝ) : IsSmoothField ((a, τ • φ) : Field Y) :=
    ⟨hc.1, (τ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.2⟩
  rcases hr.eq_or_lt with rfl | hr
  · refine ⟨0, left_mem_Icc.2 le_rfl, integral_congr_ae (ae_of_all _ fun y => ?_)⟩
    simp [blownPerturbation, fieldDerivative, real_inner_comm]
  have hd (τ : ℝ) : HasDerivAt (fun s => fieldInner e (q (a, s • φ)) (0, φ))
      (fieldInner e (fieldDerivative q ![((0, φ) : Field Y)] (a, τ • φ)) (0, φ)) τ := by
    have h := hasDerivAt_fieldInner he hq.smooth (hx τ) hφ hφ
    rw [← sub_self τ] at h
    refine (h.comp_sub_const τ τ).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp [← add_smul]
  obtain ⟨τ, hτ, h⟩ := exists_hasDerivAt_eq_slope _ _ hr
    (fun τ _ => (hd τ).continuousAt.continuousWithinAt) fun τ _ => hd τ
  refine ⟨τ, Ioo_subset_Icc_self hτ, ?_⟩
  have h0 : fieldInner e (q (a, (0 : ℝ) • φ)) (0, φ) = 0 := by
    simp [fieldInner, apply_snd_eq_zero hq hu hn hc.1]
  have h1 : fieldInner e (q (a, r • φ)) (0, φ) =
      r * ∫ y, ⟪φ y, blownPerturbation q ⟨a, r, φ⟩ y⟫ ∂frameVolume e := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp [blownPerturbation, hr.ne', BlownUp.blowDown, real_inner_smul_right, real_inner_comm]
  rw [h, h0, h1, sub_zero, sub_zero, mul_div_cancel_left₀ _ hr.ne']

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] hu hq in
/-- The Dirac operators of two connections. -/
private theorem norm_diracOperator_sub_le (a b : Y → Fin 3 → ℝ) (φ : Y → ℍ[ℝ]) (y : Y) :
    ‖diracOperator he u a φ y - diracOperator he u b φ y‖ ≤ 3 / 2 * ‖a y - b y‖ * ‖φ y‖ := by
  have h1 : diracOperator he u a φ y - diracOperator he u b φ y =
      ∑ i, imQ (Pi.single i 1) * (((a y i - b y i) / 2) • (φ y * imQ (direction he u y))) := by
    simp only [diracOperator, SeibergWitten.dirac, SeibergWitten.clifford,
      SeibergWitten.spinorDeriv, Fin.sum_univ_three, sub_div, sub_smul, mul_sub]
    abel
  have h2 : ‖φ y * imQ (direction he u y)‖ = ‖φ y‖ := by
    have h := SeibergWitten.norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y))
      Complex.norm_I (φ y)
    simpa [spinorSMul] using h
  rw [h1]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => ‖a y - b y‖ / 2 * ‖φ y‖)
    fun i _ => ?_).trans_eq ?_)
  · rw [norm_mul, SeibergWitten.norm_imQ_single, one_mul, norm_smul, h2, norm_div, Real.norm_ofNat]
    gcongr
    exact norm_le_pi_norm (a y - b y) i
  · simp
    ring

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] hq in
/-- The Dirac operator takes smooth spinors to smooth spinors. -/
private theorem contMDiff_diracOperator {a : Y → Fin 3 → ℝ} {φ : Y → ℍ[ℝ]}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (diracOperator he u a φ) :=
  (isSmoothField_apply (isSmoothMap_gradient (he := he) (contMDiff_direction he u hu hu0)
    isSmoothMap_zero) (x := (a, φ)) ⟨ha, hφ⟩).2.congr fun y => by simp [gradient]

omit [T2Space Y] hq in
/-- The terms of the Dirac operator for two connections. -/
private theorem abs_integral_diracOperator_sub_le {c : BlownUp Y} (hc : IsConfiguration e c)
    {a : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) {ε : ℝ}
    (h : ∀ y, ‖c.form y - a y‖ ≤ ε) :
    |(∫ y, ⟪c.spinor y, diracOperator he u c.form c.spinor y⟫ ∂frameVolume e) -
      ∫ y, ⟪c.spinor y, diracOperator he u a c.spinor y⟫ ∂frameVolume e| ≤ 3 / 2 * ε := by
  have hi : Continuous c.spinor := hc.1.2.continuous
  have hD {b : Y → Fin 3 → ℝ} (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) :
      Continuous (diracOperator he u b c.spinor) :=
    (contMDiff_diracOperator hu hu0 hb hc.1.2).continuous
  rw [← integral_sub (integrable_frameVolume he (hi.inner (hD hc.1.1)))
    (integrable_frameVolume he (hi.inner (hD ha)))]
  refine (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (ae_of_all _ fun y =>
    abs_nonneg _) ((integrable_frameVolume he (hi.norm.fun_pow 2)).const_mul (3 / 2 * ε)) (ae_of_all
      _ fun y => ?_))).trans_eq (by rw [integral_const_mul, hc.2.2, mul_one])
  beta_reduce
  rw [← inner_sub_right]
  refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
    (norm_diracOperator_sub_le hu0 c.form a c.spinor y) (norm_nonneg _)).trans ?_)
  have h1 := mul_le_mul_of_nonneg_right (h y) (sq_nonneg ‖c.spinor y‖)
  linarith

/-- The rate is the sum of the terms of the Dirac operator and of the perturbation. -/
private theorem rate_eq_add {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor)) :
    rate he u q c = (∫ y, ⟪c.spinor y, diracOperator he u c.form c.spinor y⟫ ∂frameVolume e) +
      ∫ y, ⟪c.spinor y, blownPerturbation q c y⟫ ∂frameVolume e := by
  have h1 := contMDiff_diracOperator (he := he) hu hu0 hc.1 hc.2
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (blownPerturbation q c) := by
    have h := (contMDiff_spinorGradient_family hu hu0 hq (isSmoothFamily_const (P := ℝ) hc)
      (r := fun _ => c.radius) contDiff_const).comp
        ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
    exact (h.sub h1).congr fun y => by simp [spinorGradient]
  rw [← integral_add (integrable_frameVolume he (hc.2.continuous.inner h1.continuous))
    (integrable_frameVolume he (hc.2.continuous.inner h2.continuous))]
  exact integral_congr_ae (ae_of_all _ fun y => inner_add_right _ _ _)

omit [T2Space Y] [CompactSpace Y] hu hu0 hq in
/-- The norm of the spinor of a configuration. -/
private theorem fieldNorm_spinor {c : BlownUp Y} (hc : IsConfiguration e c) :
    fieldNorm e 0 ((0, c.spinor) : Field Y) = 1 := by
  rw [← Real.sqrt_sq (show 0 ≤ fieldNorm e 0 ((0, c.spinor) : Field Y) from Real.sqrt_nonneg _),
    fieldNorm_zero_sq]
  simpa using hc.2.2

/-- The rates of two spinors on the boundary. -/
private theorem rate_sub_rate {a : Y → Fin 3 → ℝ} {φ ψ : Y → ℍ[ℝ]}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) :
    rate he u q ⟨a, 0, ψ⟩ - rate he u q ⟨a, 0, φ⟩ =
      fieldInner e (0, reducibleDirac he u q a (ψ - φ)) (0, ψ) +
        fieldInner e (0, reducibleDirac he u q a φ) (0, ψ - φ) := by
  have hL {ψ : Y → ℍ[ℝ]} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) :
      Continuous (reducibleDirac he u q a ψ) :=
    (contMDiff_reducibleDirac hu hu0 hq ha hψ).continuous
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (ψ - φ) := hψ.sub hφ
  have h2 := reducibleDirac_add hu hu0 hq ha hd hφ
  rw [sub_add_cancel] at h2
  simp only [rate, spinorGradient_reducible, fieldInner, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero]
  rw [← integral_sub (integrable_frameVolume he (hψ.continuous.inner (hL hψ)))
      (integrable_frameVolume he (hφ.continuous.inner (hL hφ))),
    ← integral_add (integrable_frameVolume he ((hL hd).inner hψ.continuous))
      (integrable_frameVolume he ((hL hφ).inner hd.continuous))]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [h2, Pi.add_apply, Pi.sub_apply, inner_add_right, inner_sub_right,
    real_inner_comm (ψ y), real_inner_comm (φ y)]
  ring

/-- The rate on the boundary is continuous in the spinor. -/
private theorem exists_abs_rate_sub_le {a : Y → Fin 3 → ℝ} {φ : Y → ℍ[ℝ]}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) :
    ∃ C : ℝ, ∀ ψ : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ → fieldNorm e 0 (0, ψ) = 1 →
      |rate he u q ⟨a, 0, ψ⟩ - rate he u q ⟨a, 0, φ⟩| ≤ C * fieldNorm e 1 (0, ψ - φ) := by
  have hs {ψ : Y → ℍ[ℝ]} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) :
      IsSmoothField ((0, ψ) : Field Y) := ⟨contMDiff_const, hψ⟩
  have hL {ψ : Y → ℍ[ℝ]} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) :=
    hs (contMDiff_reducibleDirac hu hu0 hq ha hψ)
  obtain ⟨C, -, hC⟩ := exists_fieldNorm_fieldDerivative_gradient_le hu hu0 hq (x := (a, 0))
    ⟨ha, contMDiff_const⟩ 0
  refine ⟨C + fieldNorm e 0 (0, reducibleDirac he u q a φ), fun ψ hψ h3 => ?_⟩
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (ψ - φ) := hψ.sub hφ
  have h4 := hC _ (hs hd)
  rw [fieldDerivative_reducible_spinor hu hu0 hq ha hd] at h4
  have h5 := abs_fieldInner_le he (hL hd) (hs hψ)
  have h6 := abs_fieldInner_le he (hL hφ) (hs hd)
  rw [h3, mul_one] at h5
  rw [rate_sub_rate hu hu0 hq ha hφ hψ, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h5.trans h4) (h6.trans (mul_le_mul_of_nonneg_left
    (fieldNorm_mono zero_le_one _) (Real.sqrt_nonneg _))))

/-- **The rate is continuous at the boundary** of the blow-up. -/
private theorem tendsto_rate {l : Filter ℝ} {γ : ℝ → BlownUp Y} {c : BlownUp Y}
    (hγ : ∀ t, IsConfiguration e (γ t)) (hc : IsConfiguration e c) (h0 : c.radius = 0)
    (h : TendsToPoint e l γ c) :
    Tendsto (fun t => rate he u q (γ t)) l (𝓝 (rate he u q c)) := by
  obtain ⟨a, r, φ⟩ := c
  obtain rfl : r = 0 := h0
  obtain ⟨ha, hr, hφ⟩ := h
  have hn := contMDiff_direction he u hu hu0
  have hs {ψ : Y → ℍ[ℝ]} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) :
      IsSmoothField ((0, ψ) : Field Y) := ⟨contMDiff_const, hψ⟩
  have hx : IsSmoothField ((a, 0) : Field Y) := ⟨hc.1.1, contMDiff_const⟩
  have hψ (t : ℝ) : IsConfiguration e ⟨a, 0, (γ t).spinor⟩ :=
    ⟨⟨hc.1.1, (hγ t).1.2⟩, le_rfl, (hγ t).2.2⟩
  have h1 (k : ℕ) : Tendsto (fun t => fieldNorm e k (0, (γ t).spinor - φ)) l (𝓝 0) := by
    simpa using (tendsToField_iff he (fun t => hs (hγ t).1.2) (hs hc.1.2)).1
      ⟨fun w ε hε => .of_forall fun t y => by simpa using hε, hφ⟩ k
  have h2 (k : ℕ) : Tendsto (fun t => fieldNorm e k ((γ t).form - a, 0)) l (𝓝 0) := by
    simpa using (tendsToField_iff he (z := fun t => ((γ t).form, 0))
      (fun t => ⟨(hγ t).1.1, contMDiff_const⟩) hx).1
      ⟨ha, fun w ε hε => .of_forall fun t y => by simpa using hε⟩ k
  have h3 : Tendsto (fun t => rate he u q ⟨a, 0, (γ t).spinor⟩) l
      (𝓝 (rate he u q ⟨a, 0, φ⟩)) := by
    obtain ⟨C, hC⟩ := exists_abs_rate_sub_le hu hu0 hq hc.1.1 hc.1.2
    have h4 := (h1 1).const_mul C
    rw [mul_zero] at h4
    exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun t => hC _ (hγ t).1.2 (fieldNorm_spinor (hγ t))) h4)
  have h4 : Tendsto (fun t => rate he u q (γ t) - rate he u q ⟨a, 0, (γ t).spinor⟩) l (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hq'⟩ := exists_near_of_extendsContinuously he
      (hq.derivative_sobolev 2 le_rfl 0 (Nat.zero_le 2) 0) hx (η := ε / 4) (by positivity)
    have h5 := (h2 2).add (hr.mul ((h1 2).add_const (fieldNorm e 2 (0, φ))))
    rw [zero_mul, add_zero] at h5
    filter_upwards [ha [] (ε / 3) (by positivity), h5.eventually_le_const hδ] with t h6 h7
    obtain ⟨τ, hτ, h8⟩ := exists_integral_blownPerturbation_eq hq hu0 hn (hγ t).1 (hγ t).2.1
    obtain ⟨τ', hτ', h9⟩ := exists_integral_blownPerturbation_eq hq hu0 hn (hψ t).1 le_rfl
    obtain rfl : τ' = 0 := le_antisymm hτ'.2 hτ'.1
    rw [Real.dist_eq, sub_zero, rate_eq_add hu hu0 hq (hγ t).1, rate_eq_add hu hu0 hq (hψ t).1, h8,
      h9, add_sub_add_comm]
    have h10 := abs_integral_diracOperator_sub_le (he := he) hu hu0 (hγ t) hc.1.1 fun y => (h6 y).le
    have h11 : |fieldInner e (fieldDerivative q ![((0, (γ t).spinor) : Field Y)]
        ((γ t).form, τ • (γ t).spinor)) (0, (γ t).spinor) -
          fieldInner e (fieldDerivative q ![((0, (γ t).spinor) : Field Y)]
            (a, (0 : ℝ) • (γ t).spinor)) (0, (γ t).spinor)| ≤ ε / 4 := by
      have hi : IsSmoothField ((0, (γ t).spinor) : Field Y) := hs (hγ t).1.2
      have hz : IsSmoothField (((γ t).form, τ • (γ t).spinor) : Field Y) :=
        ⟨(hγ t).1.1, (τ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (hγ t).1.2⟩
      have hd : IsSmoothField ((0, (γ t).spinor - φ) : Field Y) := hs ((hγ t).1.2.sub hc.1.2)
      have h12 : fieldNorm e 2 (((γ t).form, τ • (γ t).spinor) - ((a, 0) : Field Y)) ≤ δ := by
        have h13 := fieldNorm_add_le he 2 (x := ((γ t).form - a, 0))
          ⟨(hγ t).1.1.sub hc.1.1, contMDiff_const⟩ (isSmoothField_smul hi τ)
        have h14 := fieldNorm_add_le he 2 hd (hs hc.1.2)
        rw [Prod.mk_add_mk, add_zero, sub_add_cancel] at h14
        rw [fieldNorm_smul he 2 hi, abs_of_nonneg hτ.1] at h13
        refine le_trans (le_of_eq_of_le (by simp) (h13.trans (add_le_add_right (mul_le_mul hτ.2 h14
          (Real.sqrt_nonneg _) (hγ t).2.1) _))) h7
      have h13 := hq' _ hz h12 ![(0, (γ t).spinor)] fun i => by simpa using hi
      have h14 : fieldNorm e 0 ((0, (γ t).spinor) : Field Y) = 1 := fieldNorm_spinor (hγ t)
      have hD {z : Field Y} (hz : IsSmoothField z) :=
        isSmoothField_fieldDerivative hq.smooth hz hi
      rw [pathNormNat_const, Fin.prod_univ_one] at h13
      rw [zero_smul, ← fieldInner_sub_left he (hD hz) (hD hx) hi]
      refine (abs_fieldInner_le he ⟨(hD hz).1.sub (hD hx).1, (hD hz).2.sub (hD hx).2⟩ hi).trans ?_
      rw [h14, mul_one]
      refine h13.trans_eq ?_
      simp [pathNormNat_const, h14]
    refine (abs_add_le _ _).trans_lt ?_
    linarith
  simpa using h4.add h3

/-- The rate along a path that tends to a representative of a boundary stable or unstable class. -/
theorem exists_tendsto_rate {l : Filter ℝ} {γ : ℝ → BlownUp Y} {a : CriticalClass he u q}
    (hγ : ∀ t, IsConfiguration e (γ t))
    (h : ∃ c, a.IsRepresentedBy he u q c ∧ TendsToPoint e l γ c) :
    (a ∈ stableClasses he u q → ∃ L, 0 < L ∧ Tendsto (fun t => rate he u q (γ t)) l (𝓝 L)) ∧
      (a ∈ unstableClasses he u q → ∃ L, L < 0 ∧
        Tendsto (fun t => rate he u q (γ t)) l (𝓝 L)) := by
  obtain ⟨c, hc, hl⟩ := h
  constructor <;> intro ha
  · obtain ⟨h0, h1⟩ := (mem_stableClasses_iff hu hu0 hq hc).1 ha
    exact ⟨_, h1, tendsto_rate hu hu0 hq hγ hc.1.1 h0 hl⟩
  · obtain ⟨h0, h1⟩ := (mem_unstableClasses_iff hu hu0 hq hc).1 ha
    exact ⟨_, h1, tendsto_rate hu hu0 hq hγ hc.1.1 h0 hl⟩

end MonopoleFloer

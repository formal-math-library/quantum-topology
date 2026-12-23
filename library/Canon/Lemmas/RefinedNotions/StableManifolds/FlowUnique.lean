/-
The gradient flow on the blow-up is determined by its value at one time.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Rate
import Canon.Lemmas.RefinedNotions.StableManifolds.Gluing
import Canon.Lemmas.FurtherNotions.MongeAmpere.Weights
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.WeightedContinuation

/-!
# Flow lines on the blow-up are determined by their value at one time

Off the boundary of the blow-up the pairs below determine a flow line.  On the boundary the
one-forms are a flow line of pairs without spinor, and the spinors, up to positive functions of
time, solve the linear equation of the Dirac operators along it.

## Main results

* `RefinedNotions.spinor_eq_zero_of_reducibleDirac`: unique continuation for the linear equation.
* `RefinedNotions.eq_of_isTrajectoryOn`: **flow lines on the blow-up with a common value are equal**.
* `RefinedNotions.eqOn_of_isTrajectoryOn`: the same for half-trajectories.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction imQCLM)

noncomputable section

namespace RefinedNotions

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- The Dirac operators along a path of one-forms differ from a fixed one by operators which are
bounded near each time. -/
private theorem exists_integral_sub_le {a : ℝ → Y → Fin 3 → ℝ}
    (ha : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => a p.1 p.2) (t : ℝ) :
    ∃ C, ∀ᶠ r in 𝓝 t, ∀ χ : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ χ →
      ∫ y, ‖diracOperator he u 0 χ y - reducibleDirac he u q (a r) χ y‖ ^ 2 ∂frameVolume e ≤
        C * ∫ y, ‖χ y‖ ^ 2 ∂frameVolume e := by
  have hz : IsSmoothFamily fun r => ((a r, 0) : MonopoleFloer.Field Y) := ⟨ha, contMDiff_const⟩
  have hzt := isSmoothField_slice hz t
  obtain ⟨ε, hε, C, hC⟩ := exists_le_of_extendsContinuously he hq.smooth
    (hq.derivative_sobolev 2 le_rfl 0 (Nat.zero_le _) 0) hzt
  have h1 := (continuous_fieldNorm_family he (z := fun s => ((a s, 0) : MonopoleFloer.Field Y) -
    (a t, 0)) ⟨hz.1.sub (hzt.1.comp contMDiff_snd), hz.2.sub (hzt.2.comp contMDiff_snd)⟩
      2).tendsto' t 0 (by
        rw [sub_self, ← zero_smul ℝ ((a t, 0) : MonopoleFloer.Field Y), fieldNorm_smul he 2 hzt,
          abs_zero, zero_mul])
  obtain ⟨K, hK⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod
    (isCompact_univ (X := Y))).exists_bound_of_continuousOn
      (f := fun p : ℝ × Y => imQCLM (a p.1 p.2))
      (imQCLM.continuous.comp ha.continuous).continuousOn
  refine ⟨K ^ 2 / 2 + 2 * C ^ 2, ?_⟩
  filter_upwards [h1.eventually_le_const hε, Icc_mem_nhds (sub_one_lt t) (lt_add_one t)] with
    r hr hrt χ hχ
  have hzr := isSmoothField_slice hz r
  have hh : IsSmoothField ((0, χ) : MonopoleFloer.Field Y) := ⟨contMDiff_const, hχ⟩
  have hD := isSmoothField_fieldDerivative hq.smooth hzr hh
  have i1 : Integrable (fun y => ‖χ y‖ ^ 2) (frameVolume e) :=
    integrable_frameVolume he (hχ.continuous.norm.pow 2)
  have i2 : Integrable (fun y => ‖(fieldDerivative q ![(0, χ)] (a r, 0)).2 y‖ ^ 2)
      (frameVolume e) :=
    integrable_frameVolume he (hD.2.continuous.norm.pow 2)
  have h2 : ∫ y, ‖(fieldDerivative q ![(0, χ)] (a r, 0)).2 y‖ ^ 2 ∂frameVolume e ≤
      C ^ 2 * ∫ y, ‖χ y‖ ^ 2 ∂frameVolume e := by
    have h3 : fieldNorm e 0 (fieldDerivative q ![(0, χ)] (a r, 0)) ≤
        C * fieldNorm e 0 ((0, χ) : MonopoleFloer.Field Y) := by
      simpa [pathNormNat_const] using hC _ hzr hr ![(0, χ)] fun i => by fin_cases i; exact hh
    have h4 : fieldNorm e 0 (fieldDerivative q ![(0, χ)] (a r, 0)) ^ 2 ≤
        (C * fieldNorm e 0 ((0, χ) : MonopoleFloer.Field Y)) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
    rw [mul_pow, fieldNorm_zero_sq, fieldNorm_zero_sq] at h4
    refine (integral_mono i2 (integrable_frameVolume he ((hD.2.continuous.norm.pow 2).add
      (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hD.1.continuous).pow 2)))
        fun y => le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)).trans
          (h4.trans_eq ?_)
    simp
  have h3 (y : Y) : ‖diracOperator he u 0 χ y - reducibleDirac he u q (a r) χ y‖ ^ 2 ≤
      K ^ 2 / 2 * ‖χ y‖ ^ 2 + 2 * ‖(fieldDerivative q ![(0, χ)] (a r, 0)).2 y‖ ^ 2 := by
    set S := spinorSMul (direction he u y) Complex.I (SeibergWitten.clifford (a r y) (χ y))
    have h5 : diracOperator he u 0 χ y - reducibleDirac he u q (a r) χ y =
        (1 / 2 : ℝ) • S - (fieldDerivative q ![(0, χ)] (a r, 0)).2 y := by
      have h6 : (fieldDerivative q ![((0, χ) : MonopoleFloer.Field Y)] (a r, 0)).2 y =
          deriv (fun s : ℝ => (q (a r, s • χ)).2 y) 0 := by simp [fieldDerivative]
      rw [h6]
      simp only [reducibleDirac, diracOperator, Pi.zero_apply]
      rw [SeibergWitten.dirac_eq_add he u y (a r y)]
      abel
    have h6 : ‖S‖ ≤ K * ‖χ y‖ := by
      rw [SeibergWitten.norm_spinorSMul (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y))
        (by simp), SeibergWitten.clifford, norm_mul]
      exact mul_le_mul_of_nonneg_right (hK (r, y) ⟨hrt, mem_univ y⟩) (norm_nonneg _)
    have h7 : ‖(1 / 2 : ℝ) • S - (fieldDerivative q ![(0, χ)] (a r, 0)).2 y‖ ≤
        ‖S‖ / 2 + ‖(fieldDerivative q ![(0, χ)] (a r, 0)).2 y‖ := by
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_smul, Real.norm_of_nonneg one_half_pos.le]
      ring
    rw [h5]
    have h8 := pow_le_pow_left₀ (norm_nonneg _) h7 2
    have h9 := pow_le_pow_left₀ (norm_nonneg _) h6 2
    nlinarith [sq_nonneg (‖S‖ / 2 - ‖(fieldDerivative q ![(0, χ)] (a r, 0)).2 y‖)]
  have h4 : Continuous (diracOperator he u 0 χ) := by
    simpa [MonopoleFloer.gradient] using
      (isSmoothField_gradient he (contMDiff_direction he u hu hu0) hh).2.continuous
  refine (integral_mono (integrable_frameVolume he ((h4.sub
    (contMDiff_reducibleDirac hu hu0 hq hzr.1 hχ).continuous).norm.pow 2))
      ((i1.const_mul _).add (i2.const_mul _)) h3).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
  linarith

/-- **Unique continuation** for the linear equation of the Dirac operators along a path of
one-forms. -/
theorem spinor_eq_zero_of_reducibleDirac {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    (h : ∀ t, (timeDeriv 1 z t).2 = -reducibleDirac he u q (z t).1 (z t).2) {t₀ : ℝ}
    (h0 : (z t₀).2 = 0) (t : ℝ) : (z t).2 = 0 := by
  refine spinor_eq_zero_of_integral_le he hu hu0 hz ordConnected_univ (fun t _ => ?_) (mem_univ t₀)
    h0 (mem_univ t)
  refine (exists_integral_sub_le hu hu0 hq (a := fun t => (z t).1) hz.1 t).imp fun C hC =>
    hC.mono fun r hr => ?_
  refine le_of_eq_of_le ?_ (hr _ (isSmoothField_slice hz r).2)
  simp only [h r, Pi.neg_apply, neg_add_eq_sub]

/-- The spinors of a flow line in the boundary, times a positive function of time, solve the linear
equation of the Dirac operators. -/
private theorem exists_weight {γ : ℝ → BlownUp Y} (hγ : IsTrajectoryOn he u (fun _ => q) univ γ)
    (hr : ∀ t, (γ t).radius = 0) (t₀ : ℝ) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ t, 0 < ρ t) ∧ ρ t₀ = 1 ∧ ∀ t y,
      HasDerivAt (fun s => ρ s • (γ s).spinor y)
        (-reducibleDirac he u q (γ t).form (ρ t • (γ t).spinor) y) t := by
  obtain ⟨hL, hL'⟩ := FurtherNotions.MongeAmpere.contDiff_integral (contDiff_rate hu hu0 hq hγ.1) t₀
  set L : ℝ → ℝ := fun t => ∫ x in t₀..t, rate he u q (γ x)
  refine ⟨fun t => Real.exp (-L t), Real.contDiff_exp.comp hL.neg, fun t => Real.exp_pos _, ?_,
    fun t y => ?_⟩
  · simp [L]
  have h1 : spinorGradient he u q (γ t) = reducibleDirac he u q (γ t).form (γ t).spinor := by
    rw [← spinorGradient_reducible]
    exact congrArg _ (BlownUp.ext rfl (hr t) rfl)
  have h2 : HasDerivAt (fun s => (γ s).spinor y) _ t :=
    ((contDiff_of_isSmoothFamily hγ.1.1 y).2.differentiable (by simp) t).hasDerivAt
  have h3 := ((hL.differentiable (by simp) t).hasDerivAt.neg.exp).smul (h2.congr_deriv
    (congrFun (congrArg (fun v : Tangent Y => v.2.2) (hγ.3 t trivial)) y))
  refine h3.congr_deriv ?_
  have h4 := (hγ.2 t).1
  rw [Pi.neg_apply, reducibleDirac_smul hu hu0 hq h4.1 h4.2, hL', ← h1]
  simp only [Prod.snd_neg, Pi.neg_apply, blownGradient, Pi.smul_apply]
  module

/-- **Flow lines on the blow-up** are equal if they agree at one time. -/
theorem eq_of_isTrajectoryOn {γ γ' : ℝ → BlownUp Y} (hγ : IsTrajectoryOn he u (fun _ => q) univ γ)
    (hγ' : IsTrajectoryOn he u (fun _ => q) univ γ') {t₀ : ℝ} (h0 : γ t₀ = γ' t₀) : γ = γ' := by
  have hz {γ : ℝ → BlownUp Y} (hγ : IsTrajectoryOn he u (fun _ => q) univ γ) :
      IsSmoothFamily (fun t => (γ t).blowDown) ∧ ∀ t, timeDeriv 1 (fun t => (γ t).blowDown) t =
        -MonopoleFloer.gradient he u q (γ t).blowDown := by
    refine ⟨⟨hγ.1.1.1, (hγ.1.2.contMDiff.comp contMDiff_fst).smul hγ.1.1.2⟩, fun t => ?_⟩
    rw [timeDeriv_blowDown hγ.1, hγ.3 t trivial,
      ← pushTangent_blownGradient_of_isTame hu hu0 hq (hγ.2 t).1]
    refine Prod.ext rfl ?_
    simp [pushTangent, neg_add_rev, add_comm]
  obtain ⟨hz1, hz2⟩ := hz hγ
  obtain ⟨hz1', hz2'⟩ := hz hγ'
  have h1 := congrFun (eq_of_flow hu hu0 hq hz1 hz1' hz2 hz2' (t₀ := t₀) (by simp only [h0]))
  have h2 {c : BlownUp Y} (hc : IsConfiguration e c) : c.blowDown.2 = 0 ↔ c.radius = 0 := by
    simp [BlownUp.blowDown, FurtherProofs.MonopoleKnot.spinor_ne_zero hc]
  by_cases hr : ∃ t, (γ t).radius = 0
  swap
  · have hr (t : ℝ) : (γ t).radius ≠ 0 := fun h => hr ⟨t, h⟩
    exact funext fun t => by
      rw [← blowUp_blowDown (hγ.2 t) (hr t), ← blowUp_blowDown (hγ'.2 t) fun h => hr t
        ((h2 (hγ.2 t)).1 ((congrArg Prod.snd (h1 t)).trans ((h2 (hγ'.2 t)).2 h))), h1 t]
  obtain ⟨t₁, ht₁⟩ := hr
  have hr (t : ℝ) : (γ t).radius = 0 := (h2 (hγ.2 t)).1
    (spinor_eq_zero_of_flow he hu hu0 hq hz1 hz2 ((h2 (hγ.2 t₁)).2 ht₁) t)
  have hr' (t : ℝ) : (γ' t).radius = 0 := (h2 (hγ'.2 t)).1
    ((congrArg Prod.snd (h1 t)).symm.trans ((h2 (hγ.2 t)).2 (hr t)))
  obtain ⟨ρ, hρ, hρ0, hρ1, hd⟩ := exists_weight hu hu0 hq hγ hr t₀
  obtain ⟨ρ', hρ', hρ0', hρ1', hd'⟩ := exists_weight hu hu0 hq hγ' hr' t₀
  have h3 (t : ℝ) : (γ t).form = (γ' t).form := congrArg Prod.fst (h1 t)
  have hs {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) {γ : ℝ → BlownUp Y}
      (hγ : IsSmoothTangentPath (coordinates γ)) :
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => ρ p.1 • (γ p.1).spinor p.2 :=
    (hρ.contMDiff.comp contMDiff_fst).smul hγ.1.2
  have hs' (r : ℝ) {c : BlownUp Y} (hc : IsConfiguration e c) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (r • c.spinor) :=
    (r • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.1.2
  have h4 (t : ℝ) : ρ t • (γ t).spinor - ρ' t • (γ' t).spinor = 0 := by
    refine spinor_eq_zero_of_reducibleDirac hu hu0 hq
      (z := fun t => ((γ t).form, ρ t • (γ t).spinor - ρ' t • (γ' t).spinor))
      ⟨hγ.1.1.1, (hs hρ hγ.1).sub (hs hρ' hγ'.1)⟩ (fun t => ?_) (t₀ := t₀)
      (by simp [h0, hρ1, hρ1']) t
    have h5 := hs' (ρ' t) (hγ'.2 t)
    have h6 := reducibleDirac_add (φ := ρ t • (γ t).spinor - ρ' t • (γ' t).spinor) hu hu0 hq
      (hγ.2 t).1.1 ((hs' (ρ t) (hγ.2 t)).sub h5) h5
    rw [sub_add_cancel] at h6
    rw [timeDeriv_one]
    refine funext fun y => ((hd t y).sub (hd' t y)).deriv.trans ?_
    rw [← h3, h6]
    simp only [Pi.neg_apply, Pi.add_apply]
    abel
  refine funext fun t => BlownUp.ext (h3 t) ((hr t).trans (hr' t).symm) ?_
  have h5 := sub_eq_zero.1 (h4 t)
  have h6 : ρ t ^ 2 = ρ' t ^ 2 := by
    have h6 := congrArg (fun φ : Y → ℍ[ℝ] => ∫ y, ‖φ y‖ ^ 2 ∂frameVolume e) h5
    simpa [norm_smul, mul_pow, integral_const_mul, (hγ.2 t).2.2, (hγ'.2 t).2.2] using h6
  rw [← (pow_left_inj₀ (hρ0 t).le (hρ0' t).le two_ne_zero).1 h6] at h5
  exact smul_right_injective _ (hρ0 t).ne' h5

/-- **Half-trajectories** agree with a flow line if they do so at time zero. -/
theorem eqOn_of_isTrajectoryOn {γ γ' : ℝ → BlownUp Y} {I : Set ℝ} (hI : I = Iic 0 ∨ I = Ici 0)
    (hγ : IsTrajectoryOn he u (fun _ => q) univ γ) (hγ' : IsTrajectoryOn he u (fun _ => q) I γ')
    (h0 : γ' 0 = γ 0) : EqOn γ' γ I := by
  intro t ht
  have hγI (I : Set ℝ) : IsTrajectoryOn he u (fun _ => q) I γ :=
    ⟨hγ.1, hγ.2, fun t _ => hγ.3 t trivial⟩
  obtain rfl | rfl := hI
  · have h1 := eq_of_isTrajectoryOn hu hu0 hq (isTrajectoryOn_ite hu hu0 hq hγ' (hγI _) h0) hγ
      (t₀ := 0) (by simpa using h0)
    simpa [show t ≤ 0 from ht] using congrFun h1 t
  · rcases (show 0 ≤ t from ht).eq_or_lt with rfl | ht
    · exact h0
    have h1 := eq_of_isTrajectoryOn hu hu0 hq (isTrajectoryOn_ite hu hu0 hq (hγI _) hγ' h0.symm) hγ
      (t₀ := 0) (by simp)
    simpa [ht.not_ge] using congrFun h1 t

end RefinedNotions

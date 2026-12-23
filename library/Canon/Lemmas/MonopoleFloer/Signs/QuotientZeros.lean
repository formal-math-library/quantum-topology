/-
Zeros of the gradient on the quotient of the blow-up by gauge.
-/
import Canon.Lemmas.MonopoleFloer.Signs.GaugeAction
import Canon.Lemmas.MonopoleFloer.Signs.Velocity

/-!
# Zeros on the quotient by gauge

Critical points are the zeros of the vector field `V^σ + q^σ` on the quotient of the blow-up by the
gauge group.  Such a zero is a point where the vector field is tangent to the gauge orbit.  As the
vector field is orthogonal to the orbits, it vanishes there.

## Main results

* `MonopoleFloer.isCriticalPoint_iff_isOrbitTangent_blownGradient`: critical points are the zeros
  on the quotient by gauge.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- **Critical points are the zeros on the quotient by gauge**: the points of the blow-up where the
vector field is tangent to the gauge orbit. -/
theorem isCriticalPoint_iff_isOrbitTangent_blownGradient
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    {c : BlownUp Y} : IsCriticalPoint he u q c ↔
      IsConfiguration e c ∧ IsOrbitTangent he u c (blownGradient he u q c) := by
  refine ⟨fun h => ⟨h.1, 0, contMDiff_const, h.2.trans (gaugeDirection_zero c).symm⟩,
    fun ⟨hc, f, hf, h⟩ => ⟨hc, ?_⟩⟩
  have hn := contMDiff_direction he u hu hu0
  have hr (r : ℝ) : IsSmoothField (c.form, r • c.spinor) :=
    ⟨hc.1.1, (r • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.1.2⟩
  -- the gauge fixing of the direction `i f` of the orbit
  have h1 := gaugeFixing_blownGradient hu hu0 hq hc.1
  have h2 : ((blownGradient he u q c).1, fun y => (blownGradient he u q c).2.2 y +
      (blownGradient he u q c).2.1 • c.spinor y) = orbitDirection he u (c.form, c.spinor) f := by
    rw [h]
    exact Prod.ext rfl (funext fun y => (congrArg _ (zero_smul ℝ _)).trans (add_zero _))
  have h3 := integral_mul_gaugeFixing (he := he) hn hc.1
    (isSmoothField_orbitDirection hf hn hc.1) hf
  have h4 (y : Y) : ⟪spinorSMul (direction he u y) Complex.I (c.spinor y),
      (orbitDirection he u (c.form, c.spinor) f).2 y⟫ = ‖c.spinor y‖ ^ 2 * f y := by
    simp only [orbitDirection, real_inner_smul_right, real_inner_self_eq_norm_sq,
      SeibergWitten.norm_spinorSMul (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y))
        Complex.norm_I, mul_comm]
  have h5 : fieldInner e (orbitDirection he u (c.form, c.radius ^ 2 • c.spinor) f)
      (orbitDirection he u (c.form, c.spinor) f) =
        fieldInner e (orbitDirection he u (c.form, c.radius • c.spinor) f)
          (orbitDirection he u (c.form, c.radius • c.spinor) f) := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [orbitDirection, Pi.smul_apply, SeibergWitten.spinorSMul_smul, real_inner_smul_left,
      real_inner_smul_right]
    ring
  rw [← h2, h1, h2, h5] at h3
  simp only [h4, Pi.zero_apply, mul_zero, integral_zero] at h3
  have h6 : 0 ≤ fieldInner e (orbitDirection he u (c.form, c.radius • c.spinor) f)
      (orbitDirection he u (c.form, c.radius • c.spinor) f) :=
    integral_nonneg fun y => add_nonneg real_inner_self_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun k _ => mul_self_nonneg _))
  have h7 := (add_eq_zero_iff_of_nonneg h6 (mul_self_nonneg _)).1 h3.symm
  -- both terms vanish, and so does `f`
  have h8 (k : Fin 3) (y : Y) : frameDeriv e k f y = 0 := by
    have h9 := congrFun (congrFun (congrArg Prod.fst (eq_zero_of_fieldInner_self he
      (isSmoothField_orbitDirection hf hn (hr c.radius)) h7.1)) y) k
    simpa [orbitDirection] using h9
  have hφ : Continuous fun y => ‖c.spinor y‖ ^ 2 := hc.1.2.continuous.norm.pow 2
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  obtain ⟨K, -, hK⟩ := exists_integral_sq_le_energy_add_sq he C
  have h9 := hK _ hφ (fun y => ⟨sq_nonneg _, (le_abs_self _).trans (hC y (mem_univ y))⟩) hc.2.2 f hf
  simp only [h8, mul_self_eq_zero.1 h7.2] at h9
  have := isOpenPosMeasure_frameVolume he
  have h10 : (fun y => f y ^ 2) = 0 :=
    ((hf.continuous.pow 2).ae_eq_iff_eq (frameVolume e) continuous_zero).1
      ((integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg _)
        (integrable_frameVolume he (hf.continuous.pow 2))).1
          (le_antisymm (by simpa using h9) (integral_nonneg fun y => sq_nonneg _)))
  rw [h, show f = 0 from funext fun y => pow_eq_zero_iff two_ne_zero |>.1 (congrFun h10 y),
    gaugeDirection_zero]

end MonopoleFloer

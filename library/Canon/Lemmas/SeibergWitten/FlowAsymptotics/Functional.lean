/-
The degree of nearly parallel unit quaternions and the Chern-Simons functional.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.GaugeDegree
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.GaugeEnergy
import Canon.Lemmas.SeibergWitten.ConjugationChain
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.BoundedGauge
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.Degree

/-!
# The degree against the functional

The Chern-Simons functional of a one-form is one half of its helicity, up to the size of the form.
So it is minus the degree of nearly parallel unit quaternions, up to an error which is small where
they are parallel; both change in one way under gauge transformations.

## Main result

* `SeibergWitten.FlowAsymptotics.exists_abs_gaugeDegree_add_chernSimonsDirac_le_integral`
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate
open Set Manifold MeasureTheory MonopoleFloer
open FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.FlowAsymptotics

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The exterior derivative of one half of a one-form. -/
theorem frameCurl_div_two {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {a : Y → Fin 3 → ℝ}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (k : Fin 3) (y : Y) :
    frameCurl he (fun k y => a y k / 2) k y = frameCurl he (fun k y => a y k) k y / 2 := by
  have h (i k : Fin 3) : frameDeriv e i (fun y => a y k / 2) y =
      frameDeriv e i (fun y => a y k) y / 2 := by
    have h1 : (fun y => a y k / 2) = (2⁻¹ : ℝ) • fun y => a y k :=
      funext fun y => div_eq_inv_mul _ _
    rw [h1, frameDeriv_const_smul i _ ((contMDiff_pi_space.1 ha k).mdifferentiableAt (by simp)),
      smul_eq_mul, div_eq_inv_mul]
  simp only [frameCurl, h, Fin.sum_univ_three]
  ring

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **The functional at a pair without spinor** is a helicity, up to the size of the one-form. -/
theorem exists_abs_chernSimonsDirac_sub_le {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Y → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a →
      |chernSimonsDirac he u (a, 0) - 1 / 8 *
        ∫ y, ∑ k, a y k * frameCurl he (fun k y => a y k) k y ∂frameVolume e| ≤
          C * ∫ y, ∑ k, |a y k| ∂frameVolume e := by
  have hF : Continuous fun y => starCurvature he u 0 y := continuous_pi fun k =>
    (contMDiff_starCurvature_family (P := ℝ) he hn (z := fun _ => 0)
      ⟨contMDiff_const, contMDiff_const⟩ k).continuous.comp (by fun_prop : Continuous
        fun y : Y => ((0 : ℝ), y))
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨1 / 4 * |B|, by positivity, fun a ha => ?_⟩
  have hc (k : Fin 3) : Continuous fun y => a y k := (continuous_apply k).comp ha.continuous
  have hx : IsSmoothField ((a, 0) : MonopoleFloer.Field Y) := ⟨ha, contMDiff_const⟩
  have h1 (y : Y) : functionalDensity he u (a, 0) y - 1 / 8 *
      ∑ k, a y k * frameCurl he (fun k y => a y k) k y =
        1 / 4 * ∑ k, a y k * starCurvature he u 0 y k := by
    have h (i : Fin 3) : frameDeriv e i (fun _ : Y => (0 : ℝ)) y = 0 :=
      frameDeriv_fun_const e i 0 y
    simp only [functionalDensity, starCurvature, curvature, frameCurl, h, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, inner_zero_left, Fin.sum_univ_three]
    ring
  have h2 : Integrable (fun y => 1 / 8 * ∑ k, a y k * frameCurl he (fun k y => a y k) k y)
      (frameVolume e) := by
    have := (integrable_functionalDensity he u hn hx).sub (integrable_frameVolume he
      (continuous_const.mul (continuous_finsetSum Finset.univ fun k _ => (hc k).mul
        ((continuous_apply k).comp hF)) : Continuous
          fun y => 1 / 4 * ∑ k, a y k * starCurvature he u 0 y k))
    refine this.congr (ae_of_all _ fun y => ?_)
    change functionalDensity he u (a, 0) y - 1 / 4 * ∑ k, a y k * starCurvature he u 0 y k = _
    rw [← h1, sub_sub_cancel]
  have hi (k : Fin 3) := integrable_frameVolume he (hc k).abs
  rw [chernSimonsDirac_eq he u hx, ← integral_const_mul,
    ← integral_sub (integrable_functionalDensity he u hn hx) h2, ← Real.norm_eq_abs]
  simp only [h1]
  refine (norm_integral_le_of_norm_le ((integrable_finsetSum _ fun k _ => hi k).const_mul
    (1 / 4 * |B|)) (ae_of_all _ fun y => ?_)).trans_eq (integral_const_mul _ _)
  rw [norm_mul, Real.norm_of_nonneg (by norm_num), mul_assoc, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun k _ => ?_) (by norm_num)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (((norm_le_pi_norm _ k).trans (hB y (mem_univ y))).trans
    (le_abs_self _)) (abs_nonneg _)

/-- The derivative of a turned spinor against a multiple of its turn by a right angle. -/
theorem spinorSMul_sub_smul {n : Fin 3 → ℝ} (hn : imQ n * imQ n = -1) (h d d' : ℍ[ℝ]) (z : ℂ)
    (a t : ℝ) :
    spinorSMul n (-Complex.I * (-t : ℝ) * z) h + (spinorSMul n z d - z.im • (h * d')) -
        ((a - 2 * t) / 2) • (spinorSMul n z h * imQ n) =
      spinorSMul n z (d - (a / 2) • (h * imQ n)) - z.im • (h * d') := by
  have h1 : (-Complex.I * (-t : ℝ) * z).re = -(t * z.im) := by simp
  have h2 : (-Complex.I * (-t : ℝ) * z).im = t * z.re := by simp
  simp only [spinorSMul]
  rw [h1, h2]
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, hn, mul_neg, mul_one,
    Quaternion.mul_coe_eq_smul]
  module

variable [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y}
  (e : InstantonFloer.Closed.OrientedFrame o) {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- **The degree of nearly parallel unit quaternions** is the functional, up to an error which is
small where they are parallel. -/
theorem exists_abs_gaugeDegree_add_chernSimonsDirac_le_integral
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (K : ℝ) :
    ∃ C : ℝ, ∀ r ≥ 1, ∀ a : Y → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a →
      (∀ k y, |frameCurl e.isFrame (fun k y => a y k) k y| ≤ K * r ^ 2) →
      ∀ h ∈ InstantonFloer.Closed.gaugeGroup Y, (∀ k y, ‖twistedDeriv e.toFun
        (fun y => imQ (direction e.isFrame u y)) (fun k y => a y k / 2) k h y‖ ≤ K * r) →
      |2 * Real.pi ^ 2 * InstantonFloer.Closed.gaugeDegree e h +
        chernSimonsDirac e.isFrame u (a, 0)| ≤
          C * (r * (1 + ∫ y, ∑ k, (|frameCurl e.isFrame (fun k y => a y k) k y| +
            ‖twistedDeriv e.toFun (fun y => imQ (direction e.isFrame u y))
              (fun k y => a y k / 2) k h y‖ ^ 2) ∂frameVolume e.toFun)) := by
  have := isFiniteMeasure_frameVolume e.isFrame
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hu1 (y : Y) := direction_sq_add_sq_add_sq e.isFrame u (hu0 y)
  set n : Y → ℍ[ℝ] := fun y => imQ (direction e.isFrame u y)
  have hn' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ n := imQCLM.contMDiff.comp hn
  have hn1 (y : Y) : n y * n y = -1 := imQ_mul_self_of_dotProduct_self (by
    simpa only [dotProduct, Fin.sum_univ_three, ← sq] using hu1 y)
  obtain ⟨N, hN⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_pi fun k =>
    (contMDiff_frameDeriv (e.contMDiff_toFun k) hn').continuous).continuousOn
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_integral_gaugeField_sq_le e.isFrame hu0
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_abs_chernSimonsDirac_sub_le e.isFrame hn
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_abs_gaugeDegree_add_le e hn' hn1 (K := |K| + |N|) (by positivity)
  set V := (frameVolume e.toFun).real univ
  refine ⟨C₃ * (C₁ * (1 + |K|) + (2 + 6 * N ^ 2 * V)) + C₂ * (C₁ * (1 + |K|) + 3 * V),
    fun r hr a ha hcurl h hh hhd => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  have hx : IsSmoothField ((a, h) : MonopoleFloer.Field Y) := ⟨ha, hh.1⟩
  obtain ⟨g, hg, hg1⟩ := hC₁ (a, h) hx
  set x := gaugeField e.isFrame u g (a, h)
  have hx' : IsSmoothField x := isSmoothField_gaugeField hn hg hx
  have hxG : x.2 ∈ InstantonFloer.Closed.gaugeGroup Y :=
    ⟨hx'.2, fun y => (norm_spinorSMul (hu1 y) (hg.2 y) _).trans (hh.2 y)⟩
  have hd (k : Fin 3) (y : Y) : ‖twistedDeriv e.toFun n (fun k y => x.1 y k / 2) k x.2 y‖ ≤
      ‖twistedDeriv e.toFun n (fun k y => a y k / 2) k h y‖ + |N| := by
    have h1 : x.1 y k = a y k - 2 * (conj (g y) * frameDeriv e.toFun k g y).im := by
      rw [← inv_eq_conj hg]
      rfl
    have h2 : twistedDeriv e.toFun n (fun k y => x.1 y k / 2) k x.2 y =
        spinorSMul (direction e.isFrame u y) (g y)
          (twistedDeriv e.toFun n (fun k y => a y k / 2) k h y) -
            (g y).im • (h y * frameDeriv e.toFun k n y) := by
      rw [twistedDeriv, frameDeriv_gaugeField_snd hn hg hx, h1]
      exact spinorSMul_sub_smul (hn1 y) _ _ _ _ _ _
    rw [h2]
    refine (norm_sub_le _ _).trans (add_le_add (norm_spinorSMul (hu1 y) (hg.2 y) _).le ?_)
    rw [norm_smul, norm_mul, hh.2 y, one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((Complex.abs_im_le_norm _).trans_eq
      (hg.2 y))).trans ((norm_le_pi_norm _ k).trans ((hN y (mem_univ y)).trans (le_abs_self _)))
  set b : Fin 3 → Y → ℝ := fun k y => x.1 y k / 2
  have hb (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (b k) :=
    (contMDiff_pi_space.1 hx'.1 k).div_const 2
  have hbc (k : Fin 3) (y : Y) : frameCurl e.isFrame b k y =
      frameCurl e.isFrame (fun k y => a y k) k y / 2 := by
    rw [frameCurl_div_two e.isFrame hx'.1, frameCurl_gaugeField e.isFrame hg hx]
  set P : Y → ℝ := fun y => ∑ k, x.1 y k ^ 2
  set Q : Y → ℝ := fun y => ∑ k, (|frameCurl e.isFrame (fun k y => a y k) k y| +
    ‖twistedDeriv e.toFun n (fun k y => a y k / 2) k h y‖ ^ 2)
  set A := ∫ y, P y ∂frameVolume e.toFun
  set D := ∫ y, Q y ∂frameVolume e.toFun
  have hh1 (k : Fin 3) : Continuous (twistedDeriv e.toFun n (fun k y => a y k / 2) k h) :=
    (e.contMDiff_deriv k hh.1).continuous.sub (((contMDiff_pi_space.1 ha k).continuous.div_const
      2).smul (hh.1.continuous.mul hn'.continuous))
  have hQ : Integrable Q (frameVolume e.toFun) :=
    integrable_frameVolume e.isFrame (continuous_finsetSum _ fun k _ => ((continuous_apply k).comp
      (FrameHodge.contMDiff_frameCurl_pi e.isFrame ha).continuous).abs.add ((hh1 k).norm.pow 2))
  have hP : Integrable P (frameVolume e.toFun) := integrable_frameVolume e.isFrame
    (continuous_finsetSum _ fun k _ => (contMDiff_pi_space.1 hx'.1 k).continuous.pow 2)
  have hD0 : 0 ≤ D := integral_nonneg fun y => Finset.sum_nonneg fun _ _ =>
    add_nonneg (abs_nonneg _) (sq_nonneg _)
  have hA : A / r ≤ C₁ * (1 + |K|) * (r * (1 + D)) := by
    have h1 : ∫ y, ∑ k, frameCurl e.isFrame (fun k y => a y k) k y ^ 2 ∂frameVolume e.toFun ≤
        |K| * r ^ 2 * D := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (hQ.const_mul _) (ae_of_all _ fun y => (Finset.sum_le_sum fun k _ => ?_).trans_eq
          (Finset.mul_sum _ _ _).symm)
      rw [← sq_abs, sq]
      exact mul_le_mul ((hcurl k y).trans (mul_le_mul_of_nonneg_right (le_abs_self K)
        (sq_nonneg r))) (le_add_of_nonneg_right (sq_nonneg _)) (abs_nonneg _) (by positivity)
    rw [div_le_iff₀ hr0, mul_assoc]
    refine hg1.trans (mul_assoc C₁ _ _ ▸ mul_le_mul_of_nonneg_left ?_ hC₁0)
    have h2 : 1 ≤ r ^ 2 := one_le_pow₀ hr
    have h3 : 0 ≤ |K| * r ^ 2 := by positivity
    have h4 : 0 ≤ r ^ 2 * D := by positivity
    linarith
  have hD : ∫ y, ∑ k, (|frameCurl e.isFrame b k y| +
      ‖twistedDeriv e.toFun n b k x.2 y‖ ^ 2) ∂frameVolume e.toFun ≤ 2 * D + 6 * N ^ 2 * V := by
    have h1 : ∫ y, ∑ k, (|frameCurl e.isFrame b k y| +
        ‖twistedDeriv e.toFun n b k x.2 y‖ ^ 2) ∂frameVolume e.toFun ≤
          ∫ y, (2 * Q y + 6 * N ^ 2) ∂frameVolume e.toFun := by
      refine integral_mono_of_nonneg (ae_of_all _ fun y => Finset.sum_nonneg fun _ _ =>
        add_nonneg (abs_nonneg _) (sq_nonneg _)) ((hQ.const_mul 2).add (integrable_const _))
          (ae_of_all _ fun y => (Finset.sum_le_sum (g := fun k =>
            2 * (|frameCurl e.isFrame (fun k y => a y k) k y| +
              ‖twistedDeriv e.toFun n (fun k y => a y k / 2) k h y‖ ^ 2) + 2 * N ^ 2)
                fun k _ => ?_).trans_eq ?_)
      · have h2 := pow_le_pow_left₀ (norm_nonneg _) (hd k y) 2
        have h3 := sq_nonneg (‖twistedDeriv e.toFun n (fun k y => a y k / 2) k h y‖ - |N|)
        have h4 := abs_nonneg (frameCurl e.isFrame (fun k y => a y k) k y)
        rw [hbc, abs_div, abs_two]
        linarith [sq_abs N]
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Q]
        simp
        ring
    rwa [integral_add (hQ.const_mul 2) (integrable_const _), integral_const_mul, integral_const,
      smul_eq_mul, mul_comm V] at h1
  have hb2 : ∫ y, ∑ k, b k y ^ 2 ∂frameVolume e.toFun ≤ A := by
    refine integral_mono_of_nonneg (ae_of_all _ fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      hP (ae_of_all _ fun y => Finset.sum_le_sum fun k _ => ?_)
    rw [div_pow]
    exact div_le_self (sq_nonneg _) (by norm_num)
  have hx1 : ∫ y, ∑ k, |x.1 y k| ∂frameVolume e.toFun ≤ A / r + 3 * r * V := by
    have h1 : ∫ y, ∑ k, |x.1 y k| ∂frameVolume e.toFun ≤
        ∫ y, (P y / r + 3 * r) ∂frameVolume e.toFun := by
      refine integral_mono_of_nonneg (ae_of_all _ fun y => Finset.sum_nonneg fun _ _ =>
        abs_nonneg _) ((hP.div_const r).add (integrable_const _)) (ae_of_all _ fun y =>
          (Finset.sum_le_sum (g := fun k => x.1 y k ^ 2 / r + r) fun k _ => ?_).trans_eq ?_)
      · have h2 := div_nonneg (sq_nonneg (|x.1 y k| - r)) hr0.le
        have h3 : (|x.1 y k| - r) ^ 2 / r = x.1 y k ^ 2 / r + r - 2 * |x.1 y k| := by
          rw [← sq_abs (x.1 y k)]
          field_simp
          ring
        linarith [abs_nonneg (x.1 y k)]
      · simp [Finset.sum_add_distrib, ← Finset.sum_div, P]
    rwa [integral_add (hP.div_const r) (integrable_const _), integral_div, integral_const,
      smul_eq_mul, mul_comm V] at h1
  have h1 := hC₃ r hr0 b hb x.2 hxG fun k y => ?_
  · have h2 := hC₂ x.1 hx'.1
    have h3 : ∫ y, ∑ k, b k y * frameCurl e.isFrame b k y ∂frameVolume e.toFun = 1 / 4 *
        ∫ y, ∑ k, x.1 y k * frameCurl e.isFrame (fun k y => x.1 y k) k y ∂frameVolume e.toFun := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [b, frameCurl_div_two e.isFrame hx'.1, Fin.sum_univ_three]
      ring
    have h4 : InstantonFloer.Closed.gaugeDegree e x.2 = InstantonFloer.Closed.gaugeDegree e h +
        InstantonFloer.Closed.gaugeDegree e (gaugeQuaternion e.isFrame u g) := by
      have h5 : x.2 = fun y => h y * gaugeQuaternion e.isFrame u g y :=
        funext fun y => spinorSMul_eq_mul_gaugeQuaternion _ _ g y (h y)
      rw [h5, InstantonFloer.Closed.gaugeDegree, InstantonFloer.Closed.integral_tripleProduct_mul e
        hh (gaugeQuaternion_mem hu0 hn hg), mul_add]
      rfl
    have h5 := chernSimonsDirac_gaugeField_sub e hu hu0 hg (x := (a, 0)) ⟨ha, contMDiff_const⟩
    have h6 : gaugeField e.isFrame u g (a, 0) = (x.1, 0) :=
      Prod.ext rfl (funext fun y => by simp [gaugeField, spinorSMul])
    rw [h6] at h5
    rw [h3, h4] at h1
    have hV : 0 ≤ V := measureReal_nonneg
    have hrD : 0 ≤ r * D := mul_nonneg hr0.le hD0
    have h7 := h1.trans (mul_le_mul_of_nonneg_left (add_le_add ((div_le_div_of_nonneg_right hb2
      hr0.le).trans hA) (mul_le_mul_of_nonneg_left hD hr0.le)) hC₃0)
    have h8 := h2.trans (mul_le_mul_of_nonneg_left (hx1.trans (add_le_add_left hA _)) hC₂0)
    have h9 : 0 ≤ C₃ * (2 * r + 6 * N ^ 2 * V * (r * D)) := by positivity
    have h10 : 0 ≤ C₂ * (3 * V * (r * D)) := by positivity
    rw [abs_le] at h7 h8 ⊢
    constructor <;> linarith
  · have h1 : |K| * r + |N| ≤ (|K| + |N|) * r := by
      rw [add_mul]
      exact add_le_add_right (le_mul_of_one_le_right (abs_nonneg N) hr) _
    exact (hd k y).trans ((add_le_add_left ((hhd k y).trans (mul_le_mul_of_nonneg_right
      (le_abs_self K) hr0.le)) _).trans h1)

/-- **The degree of nearly parallel unit quaternions** is the functional, up to a smaller error. -/
theorem exists_abs_gaugeDegree_add_chernSimonsDirac_le
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (K : ℝ) :
    ∃ C : ℝ, ∀ r ≥ 1, ∀ a : Y → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a →
      (∀ k y, |frameCurl e.isFrame (fun k y => a y k) k y| ≤ r ^ 2) →
      ∀ h ∈ InstantonFloer.Closed.gaugeGroup Y, (∀ k y, ‖twistedDeriv e.toFun
        (fun y => imQ (direction e.isFrame u y)) (fun k y => a y k / 2) k h y‖ ≤ K * r) →
      |2 * Real.pi ^ 2 * InstantonFloer.Closed.gaugeDegree e h +
        chernSimonsDirac e.isFrame u (a, 0)| ≤ C * r ^ 3 := by
  have := isFiniteMeasure_frameVolume e.isFrame
  obtain ⟨C, hC⟩ := exists_abs_gaugeDegree_add_chernSimonsDirac_le_integral e hu hu0 (max 1 K)
  refine ⟨|C| * (1 + 3 * (1 + K ^ 2) * (frameVolume e.toFun).real univ),
    fun r hr a ha hcurl h hh hhd => ?_⟩
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  set n : Y → ℍ[ℝ] := fun y => imQ (direction e.isFrame u y)
  have h1 : ∫ y, ∑ k, (|frameCurl e.isFrame (fun k y => a y k) k y| + ‖twistedDeriv e.toFun n
      (fun k y => a y k / 2) k h y‖ ^ 2) ∂frameVolume e.toFun ≤
        ∫ _, 3 * (1 + K ^ 2) * r ^ 2 ∂frameVolume e.toFun := by
    refine integral_mono_of_nonneg (ae_of_all _ fun y => Finset.sum_nonneg fun _ _ =>
      add_nonneg (abs_nonneg _) (sq_nonneg _)) (integrable_const _) (ae_of_all _ fun y =>
        (Finset.sum_le_card_nsmul _ _ (r ^ 2 + (K * r) ^ 2) fun k _ => add_le_add (hcurl k y)
          (pow_le_pow_left₀ (norm_nonneg _) (hhd k y) 2)).trans_eq ?_)
    simp
    ring
  rw [integral_const, smul_eq_mul] at h1
  refine (hC r hr a ha (fun k y => (hcurl k y).trans (le_mul_of_one_le_left (sq_nonneg r)
    (le_max_left 1 K))) h hh fun k y => (hhd k y).trans (mul_le_mul_of_nonneg_right
      (le_max_right 1 K) hr0)).trans ?_
  have h2 := one_le_pow₀ hr (n := 2)
  rw [mul_assoc]
  refine mul_le_mul (le_abs_self C) ((mul_le_mul_of_nonneg_left (add_le_add h2 h1) hr0).trans_eq
    (by ring)) (mul_nonneg hr0 (add_nonneg zero_le_one (integral_nonneg fun y =>
      Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (sq_nonneg _)))) (abs_nonneg C)

end SeibergWitten.FlowAsymptotics

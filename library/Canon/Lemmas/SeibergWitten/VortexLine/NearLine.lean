/-
Operators near the linear part of the equations along a line.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.LinearEstimate

/-!
# Operators near the linear part of the equations along a line

The linear estimate near a vortex along a closed orbit holds for all expressions that differ from
the linear part of the equations by a small multiple of the terms which the estimate controls.

## Main definition

* `SeibergWitten.VortexLine.planeEnergy`: the squares of a pair and its covariant derivatives.

## Main result

* `SeibergWitten.VortexLine.exists_le_of_norm_sub_le`: the estimate.
-/

open Complex MeasureTheory Metric Set SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Topology

noncomputable section

namespace SeibergWitten.VortexLine

variable {κ : ℝ} {q α : ℂ → ℂ} {x : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} {R : ℝ}

/-- The sum of the squares of a pair of a function and a section and of their covariant derivatives
in the plane. -/
def planeEnergy (q : ℂ → ℂ) (x : ℂ → EuclideanSpace ℂ (Fin 2)) (z : ℂ) : ℝ :=
  ‖x z‖ ^ 2 + ‖fderiv ℝ (fun w => x w 0) z‖ ^ 2 + ‖del q (fun w => x w 1) z‖ ^ 2 +
    ‖dbar q (fun w => x w 1) z‖ ^ 2

/-- The energy of a smooth family is continuous. -/
theorem continuous_planeEnergy (hq : Continuous q)
    (hx : ContDiff ℝ ∞ fun p : ℝ × ℂ => x p.1 p.2) :
    Continuous fun p : ℝ × ℂ => planeEnergy q (x p.1) p.2 := by
  have h := contDiff_apply_family hx
  have hw := contDiff_wirtinger_family (η := fun t z => x t z 1) (h 1)
  have hf : Continuous fun p : ℝ × ℂ => fderiv ℝ (fun w => x p.1 w 0) p.2 := by
    exact continuous_clm_apply.2 fun v =>
      (contDiff_fderiv (x := fun t z => x t z 0) (h 0) v).continuous
  have hq' : Continuous fun p : ℝ × ℂ => q p.2 := hq.comp continuous_snd
  exact (((hx.continuous.norm.pow 2).add (hf.norm.pow 2)).add
    (((continuous_const.mul hw.1.continuous).sub ((continuous_const.mul
      (continuous_conj.comp hq')).mul (h 1).continuous)).norm.pow 2)).add
    (((continuous_const.mul hw.2.continuous).sub ((continuous_const.mul hq').mul
      (h 1).continuous)).norm.pow 2)

/-- The energy vanishes where the pair does. -/
theorem planeEnergy_of_eventuallyEq_zero {x : ℂ → EuclideanSpace ℂ (Fin 2)} {z : ℂ}
    (hx : x =ᶠ[𝓝 z] 0) : planeEnergy q x z = 0 := by
  have h : ∀ i, (fun w => x w i) =ᶠ[𝓝 z] fun _ => 0 := fun i => by
    filter_upwards [hx] with w hw
    rw [hw]
    rfl
  have h0 : wirtinger (fun _ => 0) z = 0 ∧ wirtingerBar (fun _ => 0) z = 0 := by
    simp [wirtinger, wirtingerBar]
  have h1 := fun i => wirtinger_congr (h i)
  have h2 : x z = 0 := hx.eq_of_nhds
  rw [planeEnergy, (h 0).fderiv_eq]
  simp [dbar, del, h1, h0, h2]

/-- The energy is not negative. -/
theorem planeEnergy_nonneg (x : ℂ → EuclideanSpace ℂ (Fin 2)) (z : ℂ) : 0 ≤ planeEnergy q x z := by
  unfold planeEnergy
  positivity

/-- **The linear estimate for operators near the linear part of the equations.** -/
theorem exists_le_of_norm_sub_le (h : IsVortex κ q α) (hκ : 0 < κ) :
    ∃ c, 0 < c ∧ ∀ (ρ l R : ℝ) (x y f F G : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)) (P : ℝ → ℝ)
      (k : ℝ → ℂ → ℝ), 0 < ρ → 0 < l →
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => x p.1 p.2) → ContDiff ℝ ∞ (fun p : ℝ × ℂ => y p.1 p.2) →
      Continuous (fun p : ℝ × ℂ => F p.1 p.2) → Continuous (fun p : ℝ × ℂ => G p.1 p.2) →
      IsModePath κ q α f → (∀ t, x (t + l) = x t) → (∀ t, y (t + l) = y t) →
      (∀ t z, R ≤ ‖z‖ → x t z = 0 ∧ y t z = 0 ∧ F t z = 0 ∧ G t z = 0) → Continuous P →
      (∀ t, 0 ≤ P t) → (∀ t, ∀ e ∈ zeroModes κ q α, ρ ^ 2 * ‖∫ z, inner ℂ (e z) (x t z)‖ ^ 2 +
        ‖∫ z, inner ℂ (e z) (deriv (fun s => x s z) t)‖ ^ 2 ≤ P t * ∫ z, ‖e z‖ ^ 2) →
      (∀ t, Integrable (k t)) → (∀ t, ∫ z, k t z ≤ c * ∫ z, ‖f t z‖ ^ 2) →
      (∀ t z, ‖I • deriv (fun s => x s z) t + (ρ : ℂ) • adjointLinearised κ q α (y t) z + f t z -
          F t z‖ ^ 2 +
        ‖(ρ : ℂ) • linearised κ q α (x t) z - I • deriv (fun s => y s z) t - G t z‖ ^ 2 ≤
          c * ρ ^ 2 * (planeEnergy q (x t) z + planeEnergy q (y t) z) + k t z) →
      c * ∫ t in 0..l, ((∫ z, ‖f t z‖ ^ 2) + ρ ^ 2 * ∫ z, (‖x t z‖ ^ 2 + ‖y t z‖ ^ 2)) ≤
        (∫ t in 0..l, ∫ z, (‖F t z‖ ^ 2 + ‖G t z‖ ^ 2)) + ∫ t in 0..l, P t := by
  obtain ⟨c, hc, hl⟩ := exists_le_line h hκ
  refine ⟨c / 4, by positivity,
    fun ρ l R x y f F G P k hρ hl0 hx hy hF hG hf hxl hyl h0 hPc hP0 hP hk hk1 hE => ?_⟩
  have h1 := hl ρ l R x y f P hρ hl0 hx hy hf hxl hyl
    (fun t z hz => ⟨(h0 t z hz).1, (h0 t z hz).2.1⟩) hPc hP0 hP
  have hP : 0 ≤ ∫ t in 0..l, P t := intervalIntegral.integral_nonneg hl0.le fun t _ => hP0 t
  have hq := h.contDiff_connection.continuous
  set Γ : ℝ × ℂ → ℝ := fun p => ‖deriv (fun s => x s p.2) p.1‖ ^ 2 +
    ‖deriv (fun s => y s p.2) p.1‖ ^ 2 +
      ρ ^ 2 * (planeEnergy q (x p.1) p.2 + planeEnergy q (y p.1) p.2) with hΓ
  have hΓc : Continuous Γ := (((contDiff_deriv hx).continuous.norm.pow 2).add
    ((contDiff_deriv hy).continuous.norm.pow 2)).add (continuous_const.mul
      ((continuous_planeEnergy hq hx).add (continuous_planeEnergy hq hy)))
  have hev : ∀ z : ℂ, R + 1 ≤ ‖z‖ → ∀ᶠ w in 𝓝 z, R ≤ ‖w‖ := fun z hz =>
    (continuous_norm.continuousAt.eventually (lt_mem_nhds (by linarith : R < ‖z‖))).mono
      fun w hw => hw.le
  have hΓ0 : ∀ t z, R + 1 ≤ ‖z‖ → Γ (t, z) = 0 := fun t z hz => by
    have e1 : planeEnergy q (x t) z = 0 :=
      planeEnergy_of_eventuallyEq_zero ((hev z hz).mono fun w hw => (h0 t w hw).1)
    have e2 : planeEnergy q (y t) z = 0 :=
      planeEnergy_of_eventuallyEq_zero ((hev z hz).mono fun w hw => (h0 t w hw).2.1)
    simp only [Γ, e1, e2, fun s => (h0 s z (by linarith)).1, fun s => (h0 s z (by linarith)).2.1,
      deriv_const]
    simp
  set N : ℝ × ℂ → ℝ := fun p => ‖F p.1 p.2‖ ^ 2 + ‖G p.1 p.2‖ ^ 2 with hN
  have hNc : Continuous N := (hF.norm.pow 2).add (hG.norm.pow 2)
  have hN0 : ∀ t z, R ≤ ‖z‖ → N (t, z) = 0 := fun t z hz => by
    simp [N, (h0 t z hz).2.2.1, (h0 t z hz).2.2.2]
  have hX0 : ∀ t z, R ≤ ‖z‖ → ‖x t z‖ ^ 2 + ‖y t z‖ ^ 2 = 0 := fun t z hz => by
    simp [(h0 t z hz).1, (h0 t z hz).2.1]
  have hXc : Continuous fun p : ℝ × ℂ => ‖x p.1 p.2‖ ^ 2 + ‖y p.1 p.2‖ ^ 2 :=
    (hx.continuous.norm.pow 2).add (hy.continuous.norm.pow 2)
  have hi : ∀ {f : ℝ × ℂ → ℝ} {r : ℝ}, Continuous f → (∀ t z, r ≤ ‖z‖ → f (t, z) = 0) →
      ∀ t, Integrable fun z => f (t, z) := fun {f r} hf h0 t =>
    (hf.comp (by fun_prop : Continuous fun z : ℂ => (t, z))).integrable_of_hasCompactSupport
      (.intro (isCompact_closedBall 0 r) fun z hz =>
        h0 t z (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)).le)
  have hNt := continuous_integral hNc hN0
  have hΓt := continuous_integral hΓc hΓ0
  have h2 : ∀ t, ∫ z, (‖I • deriv (fun s => x s z) t + (ρ : ℂ) • adjointLinearised κ q α (y t) z +
      f t z‖ ^ 2 + ‖(ρ : ℂ) • linearised κ q α (x t) z - I • deriv (fun s => y s z) t‖ ^ 2) ≤
      2 * (∫ z, N (t, z)) + c / 2 * ((∫ z, ‖f t z‖ ^ 2) + ∫ z, Γ (t, z)) := fun t => by
    have i1 := (hi hNc hN0 t).const_mul 2
    have i2 := (hi hΓc hΓ0 t).const_mul (c / 2)
    have i3 := (hk t).const_mul 2
    have i4 : Integrable fun z => 2 * N (t, z) + c / 2 * Γ (t, z) := i1.add i2
    have h3 : ∫ z, (2 * N (t, z) + c / 2 * Γ (t, z) + 2 * k t z) ≤
        2 * (∫ z, N (t, z)) + c / 2 * ((∫ z, ‖f t z‖ ^ 2) + ∫ z, Γ (t, z)) := by
      rw [integral_add i4 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
        integral_const_mul]
      linarith [hk1 t]
    refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun z => by positivity)
      (i4.add i3) (ae_of_all _ fun z => ?_)) h3
    have h4 := hE t z
    have h5 : ∀ a b : EuclideanSpace ℂ (Fin 2), ‖a‖ ^ 2 ≤ 2 * ‖b‖ ^ 2 + 2 * ‖a - b‖ ^ 2 :=
      fun a b => by
      have h6 : ‖a‖ ≤ ‖b‖ + ‖a - b‖ := by simpa using norm_add_le b (a - b)
      nlinarith [pow_le_pow_left₀ (norm_nonneg a) h6 2, sq_nonneg (‖b‖ - ‖a - b‖)]
    refine (add_le_add (h5 _ (F t z)) (h5 _ (G t z))).trans ?_
    simp only [N, Γ, Pi.add_apply]
    nlinarith [mul_nonneg hc.le (sq_nonneg ‖deriv (fun s => x s z) t‖),
      mul_nonneg hc.le (sq_nonneg ‖deriv (fun s => y s z) t‖)]
  have h3 : c * ∫ t in 0..l, ((∫ z, ‖f t z‖ ^ 2) + ∫ z, Γ (t, z)) ≤
      2 * (∫ t in 0..l, ∫ z, N (t, z)) +
        c / 2 * (∫ t in 0..l, ((∫ z, ‖f t z‖ ^ 2) + ∫ z, Γ (t, z))) + ∫ t in 0..l, P t := by
    refine le_trans (le_of_eq_of_le ?_ h1) (add_le_add ?_ le_rfl)
    · simp only [Γ, planeEnergy]
      congr 2
      funext t
      congr 2
      funext z
      ring
    · have c1 : Continuous fun t => 2 * ∫ z, N (t, z) := hNt.const_mul 2
      have c2 : Continuous fun t => c / 2 * ((∫ z, ‖f t z‖ ^ 2) + ∫ z, Γ (t, z)) :=
        (hf.continuous_integral.add hΓt).const_mul _
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
        intervalIntegral.integral_of_le hl0.le, intervalIntegral.integral_of_le hl0.le]
      exact integral_mono_of_nonneg (ae_of_all _ fun t => integral_nonneg fun z => by positivity)
        (((c1.add c2).integrableOn_Icc).mono_set Ioc_subset_Icc_self) (ae_of_all _ h2)
  have h4 : ∫ t in 0..l, ((∫ z, ‖f t z‖ ^ 2) + ρ ^ 2 * ∫ z, (‖x t z‖ ^ 2 + ‖y t z‖ ^ 2)) ≤
      ∫ t in 0..l, ((∫ z, ‖f t z‖ ^ 2) + ∫ z, Γ (t, z)) := by
    refine intervalIntegral.integral_mono_on hl0.le ((hf.continuous_integral.add
      ((continuous_integral hXc hX0).const_mul _)).intervalIntegrable _ _)
        ((hf.continuous_integral.add hΓt).intervalIntegrable _ _) fun t _ => ?_
    rw [← integral_const_mul]
    refine add_le_add le_rfl (integral_mono ((hi hXc hX0 t).const_mul _) (hi hΓc hΓ0 t) fun z => ?_)
    simp only [Γ, planeEnergy]
    nlinarith [sq_nonneg ‖deriv (fun s => x s z) t‖, sq_nonneg ‖deriv (fun s => y s z) t‖,
      mul_nonneg (sq_nonneg ρ) (sq_nonneg ‖fderiv ℝ (fun w => x t w 0) z‖),
      mul_nonneg (sq_nonneg ρ) (sq_nonneg ‖fderiv ℝ (fun w => y t w 0) z‖),
      mul_nonneg (sq_nonneg ρ) (sq_nonneg ‖del q (fun w => x t w 1) z‖),
      mul_nonneg (sq_nonneg ρ) (sq_nonneg ‖del q (fun w => y t w 1) z‖),
      mul_nonneg (sq_nonneg ρ) (sq_nonneg ‖dbar q (fun w => x t w 1) z‖),
      mul_nonneg (sq_nonneg ρ) (sq_nonneg ‖dbar q (fun w => y t w 1) z‖)]
  have h5 := mul_le_mul_of_nonneg_left h4 hc.le
  simp only [N] at h3
  linarith

end SeibergWitten.VortexLine

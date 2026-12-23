/-
Real trigonometric polynomials on the torus and the orthogonal projection onto them.
-/
import Canon.Lemmas.Parabolic.Torus.Integral
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Trigonometric spaces on the torus

The finite-dimensional spaces used in the Galerkin method on the torus. The functions
`trigFun n`, `n : Fin d → ℤ`, are the products of one-variable waves: `1` for the frequency `0`,
`√2 cos (2π k t)` for `k > 0` and `√2 sin (2π k t)` for `k < 0`. They are orthonormal on the cube,
a partial derivative takes one to a multiple of another of the same size of frequency, and they
are dense. Hence the projection `trigProj m` onto the frequencies bounded by `m` commutes with
partial derivatives, does not increase any Sobolev sum, and converges in every Sobolev sum.
-/

open scoped ContDiff Topology Real
open MeasureTheory Set Function Filter

noncomputable section

namespace Parabolic

variable {d : ℕ}

/-- The real wave of frequency `k`: constant, cosine or sine according to the sign of `k`,
normalised in the square integral over a period. -/
def wave (k : ℤ) (t : ℝ) : ℝ :=
  if k = 0 then 1 else if 0 < k then √2 * Real.cos (2 * π * k * t)
    else √2 * Real.sin (2 * π * k * t)

/-- The product of the waves of frequencies `n i` in the coordinates. -/
def trigFun (n : Fin d → ℤ) (x : Fin d → ℝ) : ℝ := ∏ i, wave (n i) (x i)

/-- The frequencies bounded by `m` in every coordinate. -/
def freq (d m : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(m : ℤ)) m

/-- The coefficient of a function on a product of waves. -/
def trigCoef (f : (Fin d → ℝ) → ℝ) (n : Fin d → ℤ) : ℝ :=
  ∫ x in cube d, f x * trigFun n x

/-- The projection onto the trigonometric polynomials of frequency at most `m`. -/
def trigProj (m : ℕ) (f : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  ∑ n ∈ freq d m, trigCoef f n • trigFun n

/-- The trigonometric polynomials of frequency at most `m`. -/
def trigSpace (d m : ℕ) : Submodule ℝ ((Fin d → ℝ) → ℝ) :=
  Submodule.span ℝ (trigFun '' (freq d m : Set (Fin d → ℤ)))

/-! ### One variable -/

/-- A wave is smooth. -/
theorem contDiff_wave (k : ℤ) : ContDiff ℝ ∞ (wave k) := by
  unfold wave
  split_ifs <;> fun_prop

/-- Waves have period one. -/
theorem wave_add_one (k : ℤ) (t : ℝ) : wave k (t + 1) = wave k t := by
  have e : 2 * π * k * (t + 1) = 2 * π * k * t + k * (2 * π) := by ring
  unfold wave
  split_ifs
  · rfl
  · rw [e, Real.cos_add_int_mul_two_pi]
  · rw [e, Real.sin_add_int_mul_two_pi]

/-- The derivative of a wave is a multiple of the wave of opposite frequency. -/
theorem hasDerivAt_wave (k : ℤ) (t : ℝ) :
    HasDerivAt (wave k) (2 * π * k * wave (-k) t) t := by
  have h : HasDerivAt (fun s => 2 * π * k * s) (2 * π * k) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π * k)
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have e : wave k = fun s => √2 * Real.sin (2 * π * k * s) := by
      funext s; simp [wave, hk.ne, hk.not_gt]
    have e' : wave (-k) t = √2 * Real.cos (2 * π * k * t) := by
      simp [wave, hk.ne, hk]
    rw [e, e']
    exact (h.sin.const_mul (√2)).congr_deriv (by ring)
  · have e : wave (0 : ℤ) = fun _ => (1 : ℝ) := by funext s; simp [wave]
    simpa [e] using hasDerivAt_const t (1 : ℝ)
  · have e : wave k = fun s => √2 * Real.cos (2 * π * k * s) := by
      funext s; simp [wave, hk.ne', hk]
    have e' : wave (-k) t = -(√2 * Real.sin (2 * π * k * t)) := by
      simp [wave, hk.ne', hk.not_gt]
    rw [e, e']
    exact (h.cos.const_mul (√2)).congr_deriv (by ring)

/-- The mean of a cosine over a period. -/
theorem integral_cos_period (k : ℤ) :
    ∫ t in (0:ℝ)..1, Real.cos (2 * π * k * t) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · simp [hk]
  · have hs : Real.sin (2 * π * k) = 0 := by
      rw [show 2 * π * (k:ℝ) = ((2 * k : ℤ) : ℝ) * π by push_cast; ring]
      exact Real.sin_int_mul_pi _
    rw [intervalIntegral.integral_comp_mul_left _ (by positivity), integral_cos]
    simp [hs]

/-- The mean of a sine over a period. -/
theorem integral_sin_period (k : ℤ) :
    ∫ t in (0:ℝ)..1, Real.sin (2 * π * k * t) = 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hc : Real.cos (2 * π * k) = 1 := by
      rw [show 2 * π * (k:ℝ) = (k:ℝ) * (2 * π) by ring]
      exact Real.cos_int_mul_two_pi k
    rw [intervalIntegral.integral_comp_mul_left _ (by positivity), integral_sin]
    simp [hc]

/-- Waves are orthonormal over a period. -/
theorem integral_wave_mul_wave (a b : ℤ) :
    ∫ t in (0:ℝ)..1, wave a t * wave b t = if a = b then 1 else 0 := by
  have s2 : √2 * √2 = (2:ℝ) := Real.mul_self_sqrt two_pos.le
  have ii : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 1 :=
    fun f hf => hf.intervalIntegrable 0 1
  have cc : ∀ a b : ℤ, ∫ t in (0:ℝ)..1,
      (√2 * Real.cos (2 * π * a * t)) * (√2 * Real.cos (2 * π * b * t)) =
        (if a - b = 0 then 1 else 0) + if a + b = 0 then 1 else 0 := by
    intro a b
    rw [← integral_cos_period (a - b), ← integral_cos_period (a + b),
      ← intervalIntegral.integral_add (ii _ (by fun_prop)) (ii _ (by fun_prop))]
    refine intervalIntegral.integral_congr fun t _ => ?_
    push_cast
    rw [mul_sub, sub_mul, mul_add, add_mul, Real.cos_sub, Real.cos_add]
    linear_combination (Real.cos (2 * π * a * t) * Real.cos (2 * π * b * t)) * s2
  have ss : ∀ a b : ℤ, ∫ t in (0:ℝ)..1,
      (√2 * Real.sin (2 * π * a * t)) * (√2 * Real.sin (2 * π * b * t)) =
        (if a - b = 0 then 1 else 0) - if a + b = 0 then 1 else 0 := by
    intro a b
    rw [← integral_cos_period (a - b), ← integral_cos_period (a + b),
      ← intervalIntegral.integral_sub (ii _ (by fun_prop)) (ii _ (by fun_prop))]
    refine intervalIntegral.integral_congr fun t _ => ?_
    push_cast
    rw [mul_sub, sub_mul, mul_add, add_mul, Real.cos_sub, Real.cos_add]
    linear_combination (Real.sin (2 * π * a * t) * Real.sin (2 * π * b * t)) * s2
  have sc : ∀ a b : ℤ, ∫ t in (0:ℝ)..1,
      (√2 * Real.sin (2 * π * a * t)) * (√2 * Real.cos (2 * π * b * t)) = 0 := by
    intro a b
    have h : ∫ t in (0:ℝ)..1, (Real.sin (2 * π * (a + b : ℤ) * t) +
        Real.sin (2 * π * (a - b : ℤ) * t)) = 0 := by
      rw [intervalIntegral.integral_add (ii _ (by fun_prop)) (ii _ (by fun_prop)),
        integral_sin_period, integral_sin_period, add_zero]
    refine (intervalIntegral.integral_congr fun t _ => ?_).trans h
    push_cast
    rw [mul_sub, sub_mul, mul_add, add_mul, Real.sin_sub, Real.sin_add]
    linear_combination (Real.sin (2 * π * a * t) * Real.cos (2 * π * b * t)) * s2
  have c0 : ∀ a : ℤ, a ≠ 0 → ∫ t in (0:ℝ)..1, √2 * Real.cos (2 * π * a * t) = 0 := by
    intro a ha; rw [intervalIntegral.integral_const_mul, integral_cos_period, if_neg ha, mul_zero]
  have s0 : ∀ a : ℤ, ∫ t in (0:ℝ)..1, √2 * Real.sin (2 * π * a * t) = 0 := by
    intro a; rw [intervalIntegral.integral_const_mul, integral_sin_period, mul_zero]
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · simp only [wave, ha.ne, hb.ne, ha.not_gt, hb.not_gt, if_false, ss]
    have hab : a + b ≠ 0 := by omega
    simp [sub_eq_zero, hab]
  · simp [wave, ha.ne, ha.not_gt, s0]
  · simp only [wave, ha.ne, hb.ne', ha.not_gt, hb, if_false, if_true, sc]
    have hab : a ≠ b := by omega
    simp [hab]
  · simp [wave, hb.ne, hb.ne', hb.not_gt, s0]
  · simp [wave]
  · simp [wave, hb.ne, hb.ne', hb, c0 _ hb.ne']
  · simp only [wave, ha.ne', hb.ne, ha, hb.not_gt, if_false, if_true]
    simp only [mul_comm (√2 * Real.cos _) (√2 * Real.sin _), sc]
    have hab : a ≠ b := by omega
    simp [hab]
  · simp [wave, ha.ne', ha, c0 _ ha.ne']
  · simp only [wave, ha.ne', hb.ne', ha, hb, if_false, if_true, cc]
    have hab : a + b ≠ 0 := by omega
    simp [sub_eq_zero, hab]

/-! ### Products of waves -/

/-- A product of waves is smooth. -/
theorem contDiff_trigFun (n : Fin d → ℤ) : ContDiff ℝ ∞ (trigFun n) :=
  contDiff_prod fun i _ => (contDiff_wave (n i)).comp (contDiff_apply ℝ ℝ i)

/-- A product of waves is continuous. -/
theorem continuous_trigFun (n : Fin d → ℤ) : Continuous (trigFun n) :=
  (contDiff_trigFun n).continuous

/-- A product of waves is periodic. -/
theorem isPeriodic_trigFun (n : Fin d → ℤ) : IsPeriodic (trigFun n) := by
  intro x i
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases eq_or_ne j i with rfl | h
  · simp [wave_add_one]
  · simp [h]

/-- The partial derivative of a product of waves. -/
theorem pd_trigFun (i : Fin d) (n : Fin d → ℤ) :
    pd i (trigFun n) = (2 * π * n i) • trigFun (update n i (-n i)) := by
  funext x
  have h : HasFDerivAt (trigFun n) (∑ j ∈ Finset.univ, (∏ k ∈ Finset.univ.erase j, wave (n k) (x k)) •
      (2 * π * n j * wave (-n j) (x j)) •
        (ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ)) x :=
    HasFDerivAt.finsetProd (g := fun j (y : Fin d → ℝ) => wave (n j) (y j)) fun j _ =>
      HasDerivAt.comp_hasFDerivAt (h₂ := wave (n j)) (f := fun y : Fin d → ℝ => y j) x
        (hasDerivAt_wave (n j) (x j)) (hasFDerivAt_apply j x)
  rw [pd, h.fderiv, _root_.sum_apply, Finset.sum_eq_single i
    (fun j _ hj => by simp [hj]) (fun hi => absurd (Finset.mem_univ i) hi)]
  have e : trigFun (update n i (-n i)) x =
      wave (-n i) (x i) * ∏ k ∈ Finset.univ.erase i, wave (n k) (x k) := by
    rw [trigFun, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by rw [update_of_ne (Finset.ne_of_mem_erase hk)]
  simp [e]
  ring

/-- Products of waves are orthonormal on the cube. -/
theorem integral_trigFun_mul_trigFun (a b : Fin d → ℤ) :
    ∫ x in cube d, trigFun a x * trigFun b x = if a = b then 1 else 0 := by
  have hc : (volume : Measure (Fin d → ℝ)).restrict (cube d) =
      Measure.pi fun _ => volume.restrict (Icc (0:ℝ) 1) := by
    rw [cube, ← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
    rfl
  simp only [trigFun, ← Finset.prod_mul_distrib]
  rw [hc, integral_fintype_prod_eq_prod (f := fun i t => wave (a i) t * wave (b i) t)]
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_wave_mul_wave]
  split_ifs with h
  · simp [h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-! ### The space and the projection -/

/-- Membership among the bounded frequencies. -/
theorem mem_freq {m : ℕ} {n : Fin d → ℤ} : n ∈ freq d m ↔ ∀ i, -(m : ℤ) ≤ n i ∧ n i ≤ m := by
  simp [freq]

/-- Reversing one frequency preserves the bound. -/
theorem update_neg_mem_freq {m : ℕ} {n : Fin d → ℤ} (hn : n ∈ freq d m) (i : Fin d) :
    update n i (-n i) ∈ freq d m := by
  rw [mem_freq] at *
  intro j
  rcases eq_or_ne j i with rfl | h
  · simpa using ⟨(hn j).2, neg_le.1 (hn j).1⟩
  · simpa [h] using hn j

/-- The trigonometric spaces increase with the bound on the frequency. -/
theorem trigSpace_mono {m m' : ℕ} (h : m ≤ m') : trigSpace d m ≤ trigSpace d m' :=
  Submodule.span_mono <| image_mono fun n hn => by
    rw [Finset.mem_coe, mem_freq] at *
    exact fun i => ⟨le_trans (by simpa using h) (hn i).1, (hn i).2.trans (by simpa using h)⟩

/-- A product of waves of bounded frequency belongs to the space. -/
theorem trigFun_mem_trigSpace {m : ℕ} {n : Fin d → ℤ} (hn : n ∈ freq d m) :
    trigFun n ∈ trigSpace d m :=
  Submodule.subset_span ⟨n, hn, rfl⟩

/-- A combination of waves of bounded frequency belongs to the space. -/
theorem sum_smul_mem_trigSpace (m : ℕ) (c : (Fin d → ℤ) → ℝ) :
    ∑ n ∈ freq d m, c n • trigFun n ∈ trigSpace d m :=
  Submodule.sum_mem _ fun _ hn => Submodule.smul_mem _ _ (trigFun_mem_trigSpace hn)

/-- The projection takes its values in the space. -/
theorem trigProj_mem (m : ℕ) (f : (Fin d → ℝ) → ℝ) : trigProj m f ∈ trigSpace d m :=
  sum_smul_mem_trigSpace m _

/-- A trigonometric polynomial is periodic and smooth. -/
theorem isPeriodic_contDiff_of_mem_trigSpace {m : ℕ} {w : (Fin d → ℝ) → ℝ}
    (hw : w ∈ trigSpace d m) : IsPeriodic w ∧ ContDiff ℝ ∞ w := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, -, rfl⟩ := hx
    exact ⟨isPeriodic_trigFun n, contDiff_trigFun n⟩
  | zero => exact ⟨IsPeriodic.zero, contDiff_const⟩
  | add x y _ _ hx hy => exact ⟨hx.1.add hy.1, hx.2.add hy.2⟩
  | smul c x _ hx => exact ⟨hx.1.smul c, hx.2.const_smul c⟩

/-- The space is stable under partial derivatives. -/
theorem pd_mem_trigSpace {m : ℕ} {w : (Fin d → ℝ) → ℝ} (hw : w ∈ trigSpace d m) (i : Fin d) :
    pd i w ∈ trigSpace d m := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, hn, rfl⟩ := hx
    rw [pd_trigFun]
    exact Submodule.smul_mem _ _ (trigFun_mem_trigSpace (update_neg_mem_freq hn i))
  | zero => simp
  | add x y hx hy ihx ihy =>
    rw [pd_add (isPeriodic_contDiff_of_mem_trigSpace hx).2
      (isPeriodic_contDiff_of_mem_trigSpace hy).2]
    exact add_mem ihx ihy
  | smul c x hx ihx =>
    rw [pd_smul (isPeriodic_contDiff_of_mem_trigSpace hx).2]
    exact Submodule.smul_mem _ _ ihx

/-- The space is stable under iterated partial derivatives. -/
theorem pdl_mem_trigSpace {m : ℕ} {w : (Fin d → ℝ) → ℝ} (hw : w ∈ trigSpace d m)
    (l : List (Fin d)) : pdl l w ∈ trigSpace d m := by
  induction l with
  | nil => exact hw
  | cons i l ih => exact pd_mem_trigSpace ih i

/-- A continuous function is integrable on the cube against a continuous one. -/
theorem integrableOn_cube_mul {f g : (Fin d → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    IntegrableOn (fun x => f x * g x) (cube d) :=
  (hf.mul hg).continuousOn.integrableOn_compact isCompact_cube

/-- Pairing a continuous function with a combination of waves. -/
theorem integral_mul_sum_smul {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) (S : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℝ) :
    ∫ x in cube d, f x * (∑ n ∈ S, c n • trigFun n) x = ∑ n ∈ S, c n * trigCoef f n := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [integral_finsetSum _ fun n _ => by
    simpa only [mul_left_comm] using (integrableOn_cube_mul hf (continuous_trigFun n)).const_mul (c n)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [trigCoef, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => mul_left_comm _ _ _)

/-- The coefficients of a combination of waves are the given ones. -/
theorem trigCoef_sum_smul (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℝ) (k : Fin d → ℤ) :
    trigCoef (∑ n ∈ S, c n • trigFun n) k = if k ∈ S then c k else 0 := by
  rw [trigCoef, show (fun x => (∑ n ∈ S, c n • trigFun n) x * trigFun k x) =
      fun x => trigFun k x * (∑ n ∈ S, c n • trigFun n) x from funext fun x => mul_comm _ _,
    integral_mul_sum_smul (continuous_trigFun k)]
  simp only [trigCoef, integral_trigFun_mul_trigFun, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]

/-- The coefficients of a sum. -/
theorem trigCoef_add {f g : (Fin d → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (n : Fin d → ℤ) : trigCoef (f + g) n = trigCoef f n + trigCoef g n := by
  simp only [trigCoef, Pi.add_apply, add_mul]
  exact integral_add (integrableOn_cube_mul hf (continuous_trigFun n))
    (integrableOn_cube_mul hg (continuous_trigFun n))

/-- The coefficients of a multiple. -/
theorem trigCoef_smul (c : ℝ) (f : (Fin d → ℝ) → ℝ) (n : Fin d → ℤ) :
    trigCoef (c • f) n = c * trigCoef f n := by
  simp only [trigCoef, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

/-- The projection is additive. -/
theorem trigProj_add (m : ℕ) {f g : (Fin d → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    trigProj m (f + g) = trigProj m f + trigProj m g := by
  simp [trigProj, trigCoef_add hf hg, add_smul, Finset.sum_add_distrib]

/-- The projection commutes with scalars. -/
theorem trigProj_smul (m : ℕ) (c : ℝ) (f : (Fin d → ℝ) → ℝ) :
    trigProj m (c • f) = c • trigProj m f := by
  simp [trigProj, trigCoef_smul, Finset.smul_sum, mul_smul]

/-- The projection fixes the space. -/
theorem trigProj_eq_self {m : ℕ} {w : (Fin d → ℝ) → ℝ} (hw : w ∈ trigSpace d m) :
    trigProj m w = w := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, hn, rfl⟩ := hx
    have hn' : n ∈ freq d m := hn
    simp only [trigProj, trigCoef, integral_trigFun_mul_trigFun, ite_smul, one_smul, zero_smul]
    simp [Finset.sum_ite_eq, hn']
  | zero => simp [trigProj, trigCoef]
  | add x y hx hy ihx ihy =>
    rw [trigProj_add m (isPeriodic_contDiff_of_mem_trigSpace hx).2.continuous
      (isPeriodic_contDiff_of_mem_trigSpace hy).2.continuous, ihx, ihy]
  | smul c x hx ihx => rw [trigProj_smul, ihx]

/-- The projection is orthogonal: it does not change the pairing with the space. -/
theorem integral_mul_trigProj {m : ℕ} {w f : (Fin d → ℝ) → ℝ} (hw : w ∈ trigSpace d m)
    (hf : Continuous f) :
    ∫ x in cube d, w x * trigProj m f x = ∫ x in cube d, w x * f x := by
  have hwc := (isPeriodic_contDiff_of_mem_trigSpace hw).2.continuous
  rw [trigProj, integral_mul_sum_smul hwc]
  conv_rhs => rw [← trigProj_eq_self hw]
  simp only [mul_comm (trigProj m w _)]
  rw [trigProj, integral_mul_sum_smul hf]
  exact Finset.sum_congr rfl fun n _ => mul_comm _ _

/-- Pythagoras for the projection. -/
theorem integral_sub_sq_eq {m : ℕ} {w f : (Fin d → ℝ) → ℝ} (hw : w ∈ trigSpace d m)
    (hf : Continuous f) :
    ∫ x in cube d, (f x - w x) ^ 2 = (∫ x in cube d, (f x - trigProj m f x) ^ 2) +
      ∫ x in cube d, (trigProj m f x - w x) ^ 2 := by
  have hP := (isPeriodic_contDiff_of_mem_trigSpace (trigProj_mem m f)).2.continuous
  have hwc := (isPeriodic_contDiff_of_mem_trigSpace hw).2.continuous
  have hd : trigProj m f - w ∈ trigSpace d m := sub_mem (trigProj_mem m f) hw
  have hint : ∀ {g : (Fin d → ℝ) → ℝ}, Continuous g → IntegrableOn g (cube d) :=
    fun hg => hg.continuousOn.integrableOn_compact isCompact_cube
  have h0 : ∫ x in cube d, (trigProj m f - w) x * (f x - trigProj m f x) = 0 := by
    have i1 : IntegrableOn (fun x => (trigProj m f - w) x * f x) (cube d) :=
      hint ((hP.sub hwc).mul hf)
    have i2 : IntegrableOn (fun x => (trigProj m f - w) x * trigProj m f x) (cube d) :=
      hint ((hP.sub hwc).mul hP)
    simp only [mul_sub]
    rw [integral_sub i1 i2, integral_mul_trigProj hd hf, sub_self]
  have i3 : IntegrableOn (fun x => (f x - trigProj m f x) ^ 2) (cube d) :=
    hint ((hf.sub hP).pow 2)
  have i4 : IntegrableOn (fun x => (trigProj m f x - w x) ^ 2) (cube d) :=
    hint ((hP.sub hwc).pow 2)
  have i5 : IntegrableOn (fun x => 2 * ((trigProj m f - w) x * (f x - trigProj m f x))) (cube d) :=
    hint (continuous_const.mul ((hP.sub hwc).mul (hf.sub hP)))
  have i34 : IntegrableOn (fun x => (f x - trigProj m f x) ^ 2 + (trigProj m f x - w x) ^ 2)
      (cube d) := i3.add i4
  calc ∫ x in cube d, (f x - w x) ^ 2
      = ∫ x in cube d, ((f x - trigProj m f x) ^ 2 + (trigProj m f x - w x) ^ 2 +
          2 * ((trigProj m f - w) x * (f x - trigProj m f x))) :=
        integral_congr_ae (.of_forall fun x => by simp only [Pi.sub_apply]; ring)
    _ = _ := by
        rw [integral_add i34 i5, integral_add i3 i4, integral_const_mul, h0, mul_zero,
          add_zero]

/-- The projection is the best approximation in the square integral. -/
theorem integral_sub_trigProj_sq_le {m : ℕ} {w f : (Fin d → ℝ) → ℝ} (hw : w ∈ trigSpace d m)
    (hf : Continuous f) :
    ∫ x in cube d, (f x - trigProj m f x) ^ 2 ≤ ∫ x in cube d, (f x - w x) ^ 2 := by
  rw [integral_sub_sq_eq hw hf]
  exact le_add_of_nonneg_right (integral_nonneg fun x => sq_nonneg _)

/-- The projection does not increase the square integral. -/
theorem integral_trigProj_sq_le (m : ℕ) {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) :
    ∫ x in cube d, trigProj m f x ^ 2 ≤ ∫ x in cube d, f x ^ 2 := by
  have h := integral_sub_sq_eq (zero_mem (trigSpace d m)) hf
  simp only [Pi.zero_apply, sub_zero] at h
  rw [h]
  exact le_add_of_nonneg_left (integral_nonneg fun x => sq_nonneg _)

/-! ### Periodic functions on the cube -/

/-- The projection of `ℝ^d` onto the torus `(ℝ/ℤ)^d`. -/
def toTorus (x : Fin d → ℝ) : Fin d → UnitAddCircle := fun i => x i

/-- A section of the projection onto the torus, with values in the half-open cube. -/
def ofTorus (y : Fin d → UnitAddCircle) : Fin d → ℝ :=
  fun i => (AddCircle.equivIoc (1:ℝ) 0 (y i) : ℝ)

/-- A periodic function factors through the projection onto the torus. -/
theorem IsPeriodic.apply_ofTorus_toTorus {f : (Fin d → ℝ) → ℝ} (hf : IsPeriodic f)
    (x : Fin d → ℝ) : f (ofTorus (toTorus x)) = f x := by
  have h : ∀ i, ∃ k : ℤ, ofTorus (toTorus x) i = x i + k := by
    intro i
    have h := AddCircle.coe_equivIoc (p := (1:ℝ)) (a := 0) (y := (x i : UnitAddCircle))
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
    refine ⟨-k, ?_⟩
    rw [zsmul_one] at hk
    simp only [ofTorus, toTorus]
    push_cast
    linarith
  choose k hk using h
  rw [show ofTorus (toTorus x) = x + fun i => (k i : ℝ) from funext hk, hf.add_int]

/-- The coefficients of a partial derivative of a smooth periodic function. -/
theorem trigCoef_pd {f : (Fin d → ℝ) → ℝ} (hf : IsPeriodic f) (hs : ContDiff ℝ ∞ f) (i : Fin d)
    (n : Fin d → ℤ) :
    trigCoef (pd i f) n = -(2 * π * n i) * trigCoef f (update n i (-n i)) := by
  have h := integral_pd (f := f * trigFun n) (hs.mul (contDiff_trigFun n))
    (hf.mul (isPeriodic_trigFun n)) i
  rw [pd_mul hs (contDiff_trigFun n)] at h
  simp only [Pi.add_apply, Pi.mul_apply, pd_trigFun, Pi.smul_apply, smul_eq_mul] at h
  have i1 : IntegrableOn (fun x => f x * (2 * π * n i * trigFun (update n i (-n i)) x)) (cube d) :=
    integrableOn_cube_mul hs.continuous
      (continuous_const.mul (continuous_trigFun (update n i (-n i))))
  rw [integral_add i1
    (integrableOn_cube_mul (contDiff_pd hs i).continuous (continuous_trigFun n))] at h
  simp only [mul_left_comm (f _), integral_const_mul] at h
  simp only [trigCoef] at *
  linarith

/-- The projection commutes with partial derivatives of smooth periodic functions. -/
theorem pd_trigProj (m : ℕ) {f : (Fin d → ℝ) → ℝ} (hf : IsPeriodic f) (hs : ContDiff ℝ ∞ f)
    (i : Fin d) : pd i (trigProj m f) = trigProj m (pd i f) := by
  rw [trigProj, pd_sum (f := fun n => trigCoef f n • trigFun n) (freq d m)
    (fun n _ => (contDiff_trigFun n).const_smul (trigCoef f n)) i]
  simp only [pd_smul (contDiff_trigFun _), pd_trigFun, smul_smul]
  rw [trigProj]
  refine Finset.sum_nbij' (fun n => update n i (-n i)) (fun n => update n i (-n i))
    (fun n hn => update_neg_mem_freq hn i) (fun n hn => update_neg_mem_freq hn i)
    (fun n _ => by simp) (fun n _ => by simp) fun n _ => ?_
  rw [trigCoef_pd hf hs, update_idem, update_self, neg_neg, update_eq_self]
  push_cast
  ring_nf

/-- The projection is periodic and smooth. -/
theorem isPeriodic_contDiff_trigProj (m : ℕ) (f : (Fin d → ℝ) → ℝ) :
    IsPeriodic (trigProj m f) ∧ ContDiff ℝ ∞ (trigProj m f) :=
  isPeriodic_contDiff_of_mem_trigSpace (trigProj_mem m f)

/-- The projection commutes with iterated partial derivatives. -/
theorem pdl_trigProj (m : ℕ) {f : (Fin d → ℝ) → ℝ} (hf : IsPeriodic f) (hs : ContDiff ℝ ∞ f)
    (l : List (Fin d)) : pdl l (trigProj m f) = trigProj m (pdl l f) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [pdl_cons, ih, pd_trigProj m (hf.pdl l) (contDiff_pdl hs l), pdl_cons]

/-- The projection does not increase Sobolev sums. -/
theorem sob_trigProj_le (m k : ℕ) {f : (Fin d → ℝ) → ℝ} (hf : IsPeriodic f)
    (hs : ContDiff ℝ ∞ f) : sob k (trigProj m f) ≤ sob k f := by
  induction k generalizing f with
  | zero => exact integral_trigProj_sq_le m hs.continuous
  | succ k ih =>
    refine add_le_add (integral_trigProj_sq_le m hs.continuous) (Finset.sum_le_sum fun i _ => ?_)
    rw [pd_trigProj m hf hs]
    exact ih (hf.pd i) (contDiff_pd hs i)

/-- The projection does not change the inner products of any order with the space. -/
theorem ip_trigProj (k : ℕ) {m : ℕ} {w f : (Fin d → ℝ) → ℝ} (hw : w ∈ trigSpace d m)
    (hf : IsPeriodic f) (hs : ContDiff ℝ ∞ f) : ip k w (trigProj m f) = ip k w f := by
  induction k generalizing f w with
  | zero => exact integral_mul_trigProj hw hs.continuous
  | succ k ih =>
    simp only [ip, pd_trigProj m hf hs]
    rw [integral_mul_trigProj hw hs.continuous]
    congr 1
    exact Finset.sum_congr rfl fun i _ => ih (pd_mem_trigSpace hw i) (hf.pd i) (contDiff_pd hs i)

/-- A coefficient is bounded by a bound of the function. -/
theorem abs_trigCoef_le {f : (Fin d → ℝ) → ℝ} {M : ℝ} (hM : ∀ x, |f x| ≤ M) (n : Fin d → ℤ) :
    |trigCoef f n| ≤ M * √2 ^ d := by
  have hb : ∀ x, |trigFun n x| ≤ √2 ^ d := by
    intro x
    have hw : ∀ (k : ℤ) (t : ℝ), |wave k t| ≤ √2 := by
      intro k t
      unfold wave
      split_ifs
      · simp [Real.one_le_sqrt]
      · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_cos_le_one _)
      · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _)
    rw [trigFun, Finset.abs_prod]
    calc ∏ i, |wave (n i) (x i)| ≤ ∏ _i : Fin d, √2 :=
          Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => hw _ _
      _ = √2 ^ d := by simp
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := cube d)
    isCompact_cube.measure_lt_top (C := M * √2 ^ d) fun x _ => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hM x) (hb x) (abs_nonneg _) ((abs_nonneg _).trans (hM x))
  simpa [trigCoef, cube, Measure.real, Real.volume_Icc_pi_toReal zero_le_one] using h

/-! ### Density -/

/-- A one-variable cosine or sine of integral frequency is a multiple of a wave. -/
theorem exists_cos_sin_eq_wave (k : ℤ) :
    (∃ c : ℝ, ∀ t, Real.cos (2 * π * k * t) = c * wave |k| t) ∧
      ∃ c : ℝ, ∀ t, Real.sin (2 * π * k * t) = c * wave (-|k|) t := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · refine ⟨⟨1 / √2, fun t => ?_⟩, ⟨1 / √2, fun t => ?_⟩⟩
    · simp [wave, abs_of_neg hk, hk.ne, hk]
    · simp [wave, abs_of_neg hk, hk.ne, hk.not_gt]
  · exact ⟨⟨1, fun t => by simp [wave]⟩, ⟨0, fun t => by simp⟩⟩
  · refine ⟨⟨1 / √2, fun t => ?_⟩, ⟨-(1 / √2), fun t => ?_⟩⟩
    · simp [wave, abs_of_pos hk, hk.ne', hk]
    · simp [wave, abs_of_pos hk, hk.ne', hk.not_gt]

/-- The real parts of the multiples of the complex exponentials are trigonometric polynomials. -/
theorem re_mul_mFourier_mem (c : ℂ) (n : Fin d → ℤ) {m : ℕ} (hm : ∀ i, |n i| ≤ m) :
    (fun x => (c * UnitAddTorus.mFourier n (toTorus x)).re) ∈ trigSpace d m := by
  classical
  choose cc hcc using fun i => (exists_cos_sin_eq_wave (n i)).1
  choose cs hcs using fun i => (exists_cos_sin_eq_wave (n i)).2
  let z : Finset (Fin d) → Fin d → ℤ := fun S i => if i ∈ S then |n i| else -|n i|
  let κ : Finset (Fin d) → ℂ := fun S =>
    c * ((∏ i ∈ S, (cc i : ℂ)) * ∏ i ∈ Finset.univ \ S, (cs i : ℂ) * Complex.I)
  have hz : ∀ S, z S ∈ freq d m := by
    intro S
    rw [mem_freq]
    intro i
    have h1 := hm i
    have h2 := abs_nonneg (n i)
    simp only [z]
    split_ifs <;> constructor <;> linarith
  have e : (fun x => (c * UnitAddTorus.mFourier n (toTorus x)).re) =
      ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset, (κ S).re • trigFun (z S) := by
    funext x
    have h1 : UnitAddTorus.mFourier n (toTorus x) =
        ∏ i, ((cc i * wave |n i| (x i) : ℝ) + (cs i * wave (-|n i|) (x i) : ℝ) * Complex.I) := by
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, toTorus]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← hcc, ← hcs, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I,
        fourier_coe_apply]
      push_cast
      ring_nf
    rw [h1, Finset.prod_add, Finset.mul_sum, Complex.re_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun S _ => ?_
    have h2 : (trigFun (z S) x : ℂ) = (∏ i ∈ S, (wave |n i| (x i) : ℂ)) *
        ∏ i ∈ Finset.univ \ S, (wave (-|n i|) (x i) : ℂ) := by
      rw [trigFun, Complex.ofReal_prod, ← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
      congr 1
      · exact Finset.prod_congr rfl fun i hi => by simp [z, hi]
      · exact Finset.prod_congr rfl fun i hi => by simp [z, (Finset.mem_sdiff.1 hi).2]
    have h3 : c * ((∏ i ∈ S, ((cc i * wave |n i| (x i) : ℝ) : ℂ)) *
        ∏ i ∈ Finset.univ \ S, ((cs i * wave (-|n i|) (x i) : ℝ) : ℂ) * Complex.I) =
        κ S * (trigFun (z S) x : ℂ) := by
      simp only [κ, h2, Complex.ofReal_mul, Finset.prod_mul_distrib]
      ring
    rw [h3, Complex.re_mul_ofReal, Pi.smul_apply, smul_eq_mul]
  rw [e]
  exact Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ (trigFun_mem_trigSpace (hz S))

/-- A continuous periodic function is uniformly approximated by trigonometric polynomials. -/
theorem exists_trigSpace_abs_sub_le {f : (Fin d → ℝ) → ℝ} (hf : IsPeriodic f)
    (hc : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ M, ∃ w ∈ trigSpace d M, ∀ x, |f x - w x| ≤ ε := by
  have hq : IsOpenQuotientMap (toTorus (d := d)) :=
    IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  let F : C(Fin d → UnitAddCircle, ℂ) :=
    ⟨fun y => (f (ofTorus y) : ℂ), hq.isQuotientMap.continuous_iff.2 (by
      simpa [Function.comp_def, hf.apply_ofTorus_toTorus] using
        Complex.continuous_ofReal.comp hc)⟩
  have hmem : F ∈ closure (Submodule.span ℂ (range (UnitAddTorus.mFourier (d := Fin d))) :
      Set C(Fin d → UnitAddCircle, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, UnitAddTorus.span_mFourier_closure_eq_top]
    trivial
  obtain ⟨G, hG, hFG⟩ := Metric.mem_closure_iff.1 hmem ε hε
  have key : ∀ c : ℂ, ∃ M, (fun x => (c * G (toTorus x)).re) ∈ trigSpace d M := by
    clear hFG
    induction hG using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨n, rfl⟩ := hg
      intro c
      obtain ⟨M, hM⟩ := (Set.finite_range fun i => |n i|.toNat).bddAbove
      refine ⟨M, re_mul_mFourier_mem c n fun i => ?_⟩
      have := hM ⟨i, rfl⟩
      simp only at this
      omega
    | zero => exact fun c => ⟨0, by simp; exact zero_mem _⟩
    | add g g' _ _ hg hg' =>
      intro c
      obtain ⟨M, hM⟩ := hg c
      obtain ⟨M', hM'⟩ := hg' c
      refine ⟨max M M', ?_⟩
      have e : (fun x => (c * (g + g') (toTorus x)).re) =
          (fun x => (c * g (toTorus x)).re) + fun x => (c * g' (toTorus x)).re :=
        funext fun x => by simp [mul_add]
      rw [e]
      exact add_mem (trigSpace_mono (le_max_left _ _) hM) (trigSpace_mono (le_max_right _ _) hM')
    | smul a g _ hg =>
      intro c
      obtain ⟨M, hM⟩ := hg (c * a)
      exact ⟨M, by simpa [mul_assoc] using hM⟩
  obtain ⟨M, hM⟩ := key 1
  refine ⟨M, _, hM, fun x => ?_⟩
  have h := (ContinuousMap.dist_apply_le_dist (f := F) (g := G) (toTorus x)).trans hFG.le
  rw [dist_eq_norm] at h
  have h2 := (Complex.abs_re_le_norm _).trans h
  simpa [F, hf.apply_ofTorus_toTorus] using h2

/-- The projections of a continuous periodic function converge to it in the square integral. -/
theorem tendsto_integral_sub_trigProj_sq {f : (Fin d → ℝ) → ℝ} (hf : IsPeriodic f)
    (hc : Continuous f) :
    Tendsto (fun m => ∫ x in cube d, (f x - trigProj m f x) ^ 2) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, w, hw, hfw⟩ := exists_trigSpace_abs_sub_le hf hc
    (ε := min 1 (ε / 2)) (lt_min one_pos (half_pos hε))
  refine ⟨M, fun m hm => ?_⟩
  have h1 := integral_sub_trigProj_sq_le (trigSpace_mono hm hw) hc
  have hwc := (isPeriodic_contDiff_of_mem_trigSpace hw).2.continuous
  have hvol : (volume (cube d)).toReal = 1 := by
    simp [cube, Real.volume_Icc_pi_toReal zero_le_one]
  have h2 : ∫ x in cube d, (f x - w x) ^ 2 ≤ ε / 2 := by
    refine (setIntegral_mono_on (((hc.sub hwc).pow 2).continuousOn.integrableOn_compact
      isCompact_cube) (integrableOn_const isCompact_cube.measure_lt_top.ne) measurableSet_Icc
      fun x _ => ?_).trans_eq (show ∫ _ in cube d, ε / 2 = ε / 2 by
        rw [setIntegral_const]; simp [Measure.real, hvol])
    calc (f x - w x) ^ 2 = |f x - w x| * |f x - w x| := by rw [← sq, sq_abs]
      _ ≤ 1 * (ε / 2) := mul_le_mul ((hfw x).trans (min_le_left _ _))
          ((hfw x).trans (min_le_right _ _)) (abs_nonneg _) zero_le_one
      _ = ε / 2 := one_mul _
  rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun x => sq_nonneg _)]
  linarith

/-- The projections of a smooth periodic function converge to it in every Sobolev sum. -/
theorem tendsto_sob_trigProj_sub (k : ℕ) {f : (Fin d → ℝ) → ℝ} (hf : IsPeriodic f)
    (hs : ContDiff ℝ ∞ f) :
    Tendsto (fun m => sob k (trigProj m f - f)) atTop (𝓝 0) := by
  induction k generalizing f with
  | zero =>
    refine (tendsto_integral_sub_trigProj_sq hf hs.continuous).congr fun m => ?_
    exact integral_congr_ae (.of_forall fun x => by simp only [Pi.sub_apply]; ring)
  | succ k ih =>
    have h0 : Tendsto (fun m => ∫ x in cube d, (trigProj m f - f) x ^ 2) atTop (𝓝 0) :=
      (tendsto_integral_sub_trigProj_sq hf hs.continuous).congr fun m =>
        integral_congr_ae (.of_forall fun x => by simp only [Pi.sub_apply]; ring)
    have h1 : Tendsto (fun m => ∑ i, sob k (trigProj m (pd i f) - pd i f)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ => ih (hf.pd i) (contDiff_pd hs i)
    have h := h0.add h1
    rw [add_zero] at h
    refine h.congr fun m => ?_
    simp only [sob]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    funext x
    simp [pd, ← congrFun (pd_trigProj m hf hs i) x,
      fderiv_sub ((isPeriodic_contDiff_trigProj m f).2.differentiable (by simp) x)
        (hs.differentiable (by simp) x)]

end Parabolic

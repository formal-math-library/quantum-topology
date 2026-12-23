/-
A mass for spinors which are small near curves.
-/
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.ComparableFrames
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Spaces
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# A mass for spinors which are small near curves

The solutions of the Seiberg–Witten equations for a large perturbation along a field with zeros are
small near the zeros. Off the zeros they have a direction, and the extended Hessian, turned by the
direction, is close to a mass: the square root of the size of the perturbation times the length of
the field. We extend the direction to a map into the unit quaternions on the whole manifold, and the
mass to a positive function, and bound the volume of the set where the Hessian is far from the mass.

## Main definition

* `SeibergWitten.FlowAsymptotics.IsSmallNearZeros`: the bounds of the solutions which are used

## Main result

* `SeibergWitten.FlowAsymptotics.exists_mass_of_isSmallNearZeros`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace SeibergWitten.FlowAsymptotics

/-- A negative power of a function with few small values has a bounded integral. -/
theorem integral_add_rpow_neg_le {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {s : X → ℝ} (hs : Measurable s) (hs0 : ∀ x, 0 ≤ s x) {K : ℝ}
    (h : ∀ ε > 0, ν.real {x | √(s x) ≤ ε} ≤ K * ε ^ 2) {δ : ℝ} (hδ : 0 < δ) :
    ∫ x, (s x + δ) ^ (-(7 / 8) : ℝ) ∂ν ≤ ν.real univ + 7 * K := by
  have hp (x : X) : 0 < s x + δ := add_pos_of_nonneg_of_pos (hs0 x) hδ
  have hi : Integrable (fun x => (s x + δ) ^ (-(7 / 8) : ℝ)) ν := by
    refine .of_bound ((hs.add_const δ).pow_const _).aestronglyMeasurable (δ ^ (-(7 / 8) : ℝ))
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by have := hp x; positivity)]
    exact Real.rpow_le_rpow_of_nonpos hδ (le_add_of_nonneg_left (hs0 x)) (by norm_num)
  rw [hi.integral_eq_integral_meas_lt (ae_of_all _ fun x => (Real.rpow_pos_of_pos (hp x) _).le)]
  have h1 {t : ℝ} (ht : 0 < t) :
      ν.real {x | t < (s x + δ) ^ (-(7 / 8) : ℝ)} ≤ K * t ^ (-(8 / 7) : ℝ) := by
    have h2 := h (√(t ^ (-(8 / 7) : ℝ))) (by positivity)
    rw [Real.sq_sqrt (by positivity)] at h2
    refine (measureReal_mono fun x hx => ?_).trans h2
    have h3 := Real.rpow_lt_rpow_of_neg ht hx (by norm_num : (-(8 / 7) : ℝ) < 0)
    rw [← Real.rpow_mul (hp x).le, show (-(7 / 8) : ℝ) * -(8 / 7) = 1 by norm_num,
      Real.rpow_one] at h3
    exact Real.sqrt_le_sqrt ((le_add_of_nonneg_right hδ.le).trans h3.le)
  have h2 : IntegrableOn (fun t : ℝ => K * t ^ (-(8 / 7) : ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul K
  have h3 : IntegrableOn (fun _ : ℝ => ν.real univ) (Ioc 0 1) := by simp
  have h4 := h3.integrable_indicator measurableSet_Ioc
  have h5 := h2.integrable_indicator measurableSet_Ioi
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg)
    (h4.add h5).integrableOn (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)).trans ?_
  · obtain h6 | h6 := le_or_gt t 1
    · simp [indicator, h6, not_lt.2 h6, mem_Ioi.1 ht, measureReal_mono]
    · simpa [indicator, h6, not_le.2 h6] using h1 ht
  · rw [integral_add' h4.integrableOn h5.integrableOn, setIntegral_indicator measurableSet_Ioc,
      setIntegral_indicator measurableSet_Ioi, inter_eq_right.2 Ioc_subset_Ioi_self,
      inter_eq_right.2 (Ioi_subset_Ioi zero_le_one), integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num) one_pos]
    norm_num
    linarith

/-- The scales near the zeros. -/
private theorem scales {s w t z A : ℝ} (ht : 1 ≤ t) (hz : 0 < z) (hA : 1 ≤ A) (hs : 0 ≤ s)
    (hw : 0 < w) (hws : w ^ 2 = s + A ^ 2 / t ^ 8) (hzs : z ^ 8 = s + 1 / t ^ 8) :
    1 ≤ t * z ∧ z ^ 4 ≤ w ∧ A / t ^ 4 ≤ w := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  refine ⟨(one_le_pow_iff_of_nonneg (by positivity) (by norm_num : 8 ≠ 0)).1 ?_,
    le_of_sq_le_sq ?_ hw.le, le_of_sq_le_sq ?_ hw.le⟩
  · rw [mul_pow, hzs, mul_add, mul_one_div_cancel (by positivity)]
    exact le_add_of_nonneg_left (by positivity)
  · rw [← pow_mul, hws, hzs]
    gcongr
    exact one_le_pow₀ hA
  · rw [div_pow, ← pow_mul, hws]
    exact le_add_of_nonneg_left hs

/-- The mean length of a spinor near the zeros. -/
private theorem sq_one_sub_le {s w P t z A K : ℝ} (ht : 1 ≤ t) (hz : 0 < z) (hA : 1 ≤ A)
    (hs : 0 ≤ s) (hw : 0 < w) (hws : w ^ 2 = s + A ^ 2 / t ^ 8) (hzs : z ^ 8 = s + 1 / t ^ 8)
    (hP0 : 0 ≤ P) (hP : P ≤ K * (t ^ 12 * √s + t ^ 8)) (hK : 0 ≤ K) :
    (1 - P / (t ^ 12 * w)) ^ 2 ≤
      (1 + 2 * K) * (A ^ 2 / t ^ 7 * (|t ^ 12 * √s - P| + 1 / z ^ 7)) := by
  have ht0 : 0 < t := by linarith
  obtain ⟨h2, h3, h4⟩ := scales ht hz hA hs hw hws hzs
  have h1 : √s ≤ w := Real.sqrt_le_iff.2 ⟨hw.le, hws ▸ le_add_of_nonneg_right (by positivity)⟩
  have h5 : |1 - P / (t ^ 12 * w)| ≤ 1 + 2 * K := by
    have h6 : P / (t ^ 12 * w) ≤ 2 * K := by
      rw [div_le_iff₀ (by positivity)]
      have h7 : t ^ 8 ≤ t ^ 12 * w := by
        have h8 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ t ^ 12)
        have h9 : t ^ 12 * (A / t ^ 4) = A * t ^ 8 := by
          field_simp
        nlinarith [pow_pos ht0 8]
      have h8 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ t ^ 12)
      have h9 := mul_le_mul_of_nonneg_left (add_le_add h8 h7) hK
      linarith
    have h7 : 0 ≤ P / (t ^ 12 * w) := by positivity
    rw [abs_le]
    constructor <;> linarith
  have h6 : (w - √s) / w ≤ A ^ 2 / t ^ 7 * (1 / z ^ 7) := by
    have h7 : (w - √s) / w ≤ (w ^ 2 - s) / w ^ 2 := by
      rw [div_le_div_iff₀ hw (by positivity)]
      nlinarith [Real.mul_self_sqrt hs, mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg s)]
    refine h7.trans ?_
    rw [hws, add_sub_cancel_left, ← hws]
    calc A ^ 2 / t ^ 8 / w ^ 2 ≤ A ^ 2 / t ^ 8 / (z ^ 4) ^ 2 := by gcongr
      _ = A ^ 2 / t ^ 7 * (1 / z ^ 7) / (t * z) := by field_simp
      _ ≤ _ := div_le_self (by positivity) h2
  have h7 : |t ^ 12 * √s - P| / (t ^ 12 * w) ≤ A ^ 2 / t ^ 7 * |t ^ 12 * √s - P| := by
    have h8 : 1 ≤ t * (t * z) ^ 4 := one_le_mul_of_one_le_of_one_le ht (one_le_pow₀ h2)
    calc |t ^ 12 * √s - P| / (t ^ 12 * w) ≤ |t ^ 12 * √s - P| / (t ^ 12 * z ^ 4) := by gcongr
      _ = 1 / t ^ 7 * |t ^ 12 * √s - P| / (t * (t * z) ^ 4) := by field_simp
      _ ≤ 1 / t ^ 7 * |t ^ 12 * √s - P| := div_le_self (by positivity) h8
      _ ≤ _ := by
        gcongr
        exact one_le_pow₀ hA
  have h8 : |1 - P / (t ^ 12 * w)| ≤ A ^ 2 / t ^ 7 * (|t ^ 12 * √s - P| + 1 / z ^ 7) := by
    have h9 : 1 - P / (t ^ 12 * w) = (w - √s) / w + (t ^ 12 * √s - P) / (t ^ 12 * w) := by
      field_simp
      ring
    rw [h9, mul_add, add_comm (_ * |_|)]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rwa [abs_of_nonneg (div_nonneg (sub_nonneg.2 h1) hw.le)]
    · rwa [abs_div, abs_of_pos (by positivity : 0 < t ^ 12 * w)]
  rw [← sq_abs, sq]
  exact mul_le_mul h5 h8 (abs_nonneg _) (by positivity)

/-- The size of the derivative of a spinor near the zeros. -/
private theorem add_div_le {s w D t z A : ℝ} (ht : 1 ≤ t) (hz : 0 < z) (hA : 1 ≤ A)
    (hs : 0 ≤ s) (hw : 0 < w) (hws : w ^ 2 = s + A ^ 2 / t ^ 8) (hzs : z ^ 8 = s + 1 / t ^ 8)
    (hD : 0 ≤ D) :
    (D / (t ^ 12 * w) + 1 / w ^ 2) / (t ^ 12 * w) ≤
      1 / t ^ 7 * (D / (t ^ 12 * z ^ 3) + 1 / z ^ 7) := by
  have ht0 : 0 < t := by linarith
  obtain ⟨h2, h3, h4⟩ := scales ht hz hA hs hw hws hzs
  have h5 : 1 / z ^ 5 ≤ t ^ 5 := by
    rw [div_le_iff₀ (by positivity), ← mul_pow]
    exact one_le_pow₀ h2
  calc (D / (t ^ 12 * w) + 1 / w ^ 2) / (t ^ 12 * w) ≤
        (D / (t ^ 12 * z ^ 4) + 1 / (z ^ 4) ^ 2) / (t ^ 12 * z ^ 4) := by gcongr
    _ = 1 / t ^ 12 * (1 / z ^ 5) * (D / (t ^ 12 * z ^ 3) + 1 / z ^ 7) := by
        field_simp
    _ ≤ 1 / t ^ 12 * t ^ 5 * (D / (t ^ 12 * z ^ 3) + 1 / z ^ 7) := by gcongr
    _ = _ := by
        field_simp

/-- The densities near the zeros: the mean length of a spinor and the size of its derivative. -/
private theorem density_le {s w P D t A K : ℝ} (ht : 1 ≤ t) (hA : 1 ≤ A) (hs : 0 ≤ s) (hw : 0 < w)
    (hws : w ^ 2 = s + A ^ 2 / t ^ 8) (hP0 : 0 ≤ P) (hP : P ≤ K * (t ^ 12 * √s + t ^ 8))
    (hK : 0 ≤ K) (hD : 0 ≤ D) :
    let Φ := |t ^ 12 * √s - P| + D / (t ^ 12 * (s + 1 / t ^ 8) ^ (3 / 8 : ℝ)) +
      (s + 1 / t ^ 8) ^ (-(7 / 8) : ℝ)
    (1 - P / (t ^ 12 * w)) ^ 2 ≤ (1 + 2 * K) * (A ^ 2 / t ^ 7 * Φ) ∧
      (D / (t ^ 12 * w) + 1 / w ^ 2) / (t ^ 12 * w) ≤ 1 / t ^ 7 * Φ := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hp : 0 < s + 1 / t ^ 8 := add_pos_of_nonneg_of_pos hs (by positivity)
  set z := (s + 1 / t ^ 8) ^ (1 / 8 : ℝ)
  have hz : 0 < z := Real.rpow_pos_of_pos hp _
  have hzn (n : ℕ) : z ^ n = (s + 1 / t ^ 8) ^ (n / 8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le, one_div_mul_eq_div]
  have h3 : (s + 1 / t ^ 8) ^ (3 / 8 : ℝ) = z ^ 3 := by rw [hzn, Nat.cast_ofNat]
  have h7 : (s + 1 / t ^ 8) ^ (-(7 / 8) : ℝ) = 1 / z ^ 7 := by
    rw [hzn, Real.rpow_neg hp.le, Nat.cast_ofNat, inv_eq_one_div]
  have h8 : z ^ 8 = s + 1 / t ^ 8 := by
    rw [hzn, Nat.cast_ofNat, div_self (by norm_num), Real.rpow_one]
  rw [h3, h7]
  constructor
  · refine (sq_one_sub_le ht hz hA hs hw hws h8 hP0 hP hK).trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · refine (add_div_le ht hz hA hs hw hws h8 hD).trans ?_
    gcongr
    exact le_add_of_nonneg_left (abs_nonneg _)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- **The mass** near the zeros of a field: with the square `s` of the length of the field, the
function `μ` is the square root of the length times the size of the field, made larger near the
zeros. -/
private theorem exists_massFunction {s : Y → ℝ} (hs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ s)
    (hs0 : ∀ y, 0 ≤ s y) {K A t : ℝ} (hsd : ∀ k y, |frameDeriv e k s y| ≤ K * √(s y)) (hA : 1 ≤ A)
    (hAK : 3 * K ≤ 2 * A) (hK : 0 ≤ K) (ht : 1 ≤ t) : ∃ w μ : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ μ ∧
      ∀ y, 0 < w y ∧ w y ^ 2 = s y + A ^ 2 / t ^ 8 ∧ t ^ 4 ≤ μ y ∧ μ y ^ 2 = t ^ 12 * w y ∧
        ∀ k, |frameDeriv e k μ y| ≤ μ y ^ 2 / 6 ∧
          |frameDeriv e k μ y| ≤ K * μ y / (4 * w y) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have h1 (y : Y) : 0 < s y + A ^ 2 / t ^ 8 := add_pos_of_nonneg_of_pos (hs0 y) (by positivity)
  have hsA : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => s y + A ^ 2 / t ^ 8 := hs.add contMDiff_const
  set w : Y → ℝ := fun y => √(s y + A ^ 2 / t ^ 8)
  have hw0 (y : Y) : 0 < w y := Real.sqrt_pos.2 (h1 y)
  have hw (y : Y) : w y ^ 2 = s y + A ^ 2 / t ^ 8 := Real.sq_sqrt (h1 y).le
  have hws : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ w := fun y =>
    ContDiffAt.comp_contMDiffAt (f := fun y => s y + A ^ 2 / t ^ 8)
      (Real.contDiffAt_sqrt (h1 y).ne') (hsA y)
  have hwt : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => t ^ 12 * w y := contMDiff_const.mul hws
  set μ : Y → ℝ := fun y => √(t ^ 12 * w y)
  have h2 (y : Y) : 0 < t ^ 12 * w y := mul_pos (by positivity) (hw0 y)
  have hμs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ μ := fun y =>
    ContDiffAt.comp_contMDiffAt (f := fun y => t ^ 12 * w y)
      (Real.contDiffAt_sqrt (h2 y).ne') (hwt y)
  have hμ0 (y : Y) : 0 < μ y := Real.sqrt_pos.2 (h2 y)
  have hμ (y : Y) : μ y ^ 2 = t ^ 12 * w y := Real.sq_sqrt (h2 y).le
  have h3 (k : Fin 3) (y : Y) : |frameDeriv e k w y| ≤ K / 2 := by
    have h4 : frameDeriv e k w y = frameDeriv e k s y * (1 / (2 * w y)) := by
      refine (frameDeriv_comp_real k ((hsA y).mdifferentiableAt (by simp))
        (Real.hasDerivAt_sqrt (h1 y).ne')).trans (congrArg (· * (1 / (2 * w y))) ?_)
      rw [frameDeriv_fun_add e k ((hs y).mdifferentiableAt (by simp)) mdifferentiableAt_const,
        frameDeriv_fun_const, add_zero]
    have h5 : √(s y) ≤ w y := Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
    have h6 := (hsd k y).trans (mul_le_mul_of_nonneg_left h5 hK)
    rw [h4, abs_mul, abs_of_pos (by have := hw0 y; positivity : 0 < 1 / (2 * w y)), mul_one_div,
      div_le_div_iff₀ (mul_pos zero_lt_two (hw0 y)) two_pos]
    linarith
  have h4 (k : Fin 3) (y : Y) : |frameDeriv e k μ y| ≤ K * μ y / (4 * w y) := by
    have h5 : frameDeriv e k μ y = frameDeriv e k w y * (t ^ 12 * 1 / (2 * μ y)) :=
      frameDeriv_comp_real k ((hws y).mdifferentiableAt (by simp))
        (((hasDerivAt_id (w y)).const_mul (t ^ 12)).sqrt (h2 y).ne')
    have h6 : 0 < t ^ 12 * 1 / (2 * μ y) := by
      have := hμ0 y
      positivity
    rw [h5, abs_mul, abs_of_pos h6]
    refine (mul_le_mul_of_nonneg_right (h3 k y) h6.le).trans_eq ?_
    have h7 := (hw0 y).ne'
    have h8 := (hμ0 y).ne'
    field_simp
    rw [hμ]
    ring
  have h5 (y : Y) : A / t ^ 4 ≤ w y := by
    refine le_of_sq_le_sq ?_ (hw0 y).le
    rw [div_pow, ← pow_mul, hw]
    exact le_add_of_nonneg_left (hs0 y)
  have h6 (y : Y) : t ^ 4 ≤ μ y := by
    refine le_of_sq_le_sq ?_ (hμ0 y).le
    rw [hμ]
    have h7 := mul_le_mul_of_nonneg_left (h5 y) (by positivity : 0 ≤ t ^ 12)
    have h8 : t ^ 12 * (A / t ^ 4) = A * t ^ 8 := by field_simp
    nlinarith [pow_pos ht0 8]
  refine ⟨w, μ, hμs, fun y => ⟨hw0 y, hw y, h6 y, hμ y, fun k => ⟨(h4 k y).trans ?_, h4 k y⟩⟩⟩
  have h7 : A ≤ w y * μ y := by
    have h8 := mul_le_mul (h5 y) (h6 y) (by positivity) (hw0 y).le
    rwa [div_mul_cancel₀ _ (by positivity)] at h8
  have h8 := hw0 y
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [hμ0 y]

/-- The derivative of a spinor turned by `n` and divided by the mass. -/
private theorem norm_twistedDeriv_inv_smul_mul_sq_le {n ψ : Y → ℍ[ℝ]} {μ : Y → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ n) (hn1 : ∀ y, ‖n y‖ = 1)
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) (hμ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ μ) (a : Fin 3 → Y → ℝ)
    {k : Fin 3} {y : Y} (hμ0 : 0 < μ y) {K L N S w : ℝ} (hw : 0 < w) (hwL : w ≤ L) (hK : 0 ≤ K)
    (hμd : |frameDeriv e k μ y| ≤ K * μ y / (4 * w)) (hN : ‖frameDeriv e k n y‖ ≤ N)
    (hS : ‖ψ y‖ ≤ S * μ y) (hS0 : 0 ≤ S) :
    ‖twistedDeriv e n a k (fun y => (μ y)⁻¹ • (ψ y * n y)) y‖ ^ 2 ≤
      2 * (1 + (K * S / 4 + N * S * L) ^ 2) *
        (‖twistedDeriv e n a k ψ y‖ ^ 2 / μ y ^ 2 + 1 / w ^ 2) := by
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hN0 : 0 ≤ N := (norm_nonneg _).trans hN
  have h1 : twistedDeriv e n a k (fun y => (μ y)⁻¹ • (ψ y * n y)) y =
      -(frameDeriv e k μ y / μ y ^ 2) • (ψ y * n y) +
        (μ y)⁻¹ • (twistedDeriv e n a k ψ y * n y + ψ y * frameDeriv e k n y) := by
    have e1 : frameDeriv e k (fun y => (μ y)⁻¹) y = frameDeriv e k μ y * -(μ y ^ 2)⁻¹ :=
      frameDeriv_comp_real k ((hμ y).mdifferentiableAt h0) (hasDerivAt_inv hμ0.ne')
    have e2 : frameDeriv e k (fun y => ψ y * n y) y =
        frameDeriv e k ψ y * n y + ψ y * frameDeriv e k n y :=
      frameDeriv_fun_bilin e k (ContinuousLinearMap.mul ℝ ℍ[ℝ]) ((hψ y).mdifferentiableAt h0)
        ((hn y).mdifferentiableAt h0)
    have e3 : frameDeriv e k (fun y => (μ y)⁻¹ • (ψ y * n y)) y =
        frameDeriv e k (fun y => (μ y)⁻¹) y • (ψ y * n y) +
          (μ y)⁻¹ • frameDeriv e k (fun y => ψ y * n y) y :=
      frameDeriv_fun_bilin e k (ContinuousLinearMap.lsmul ℝ ℝ)
        ((ContDiffAt.comp_contMDiffAt (f := μ) (contDiffAt_inv ℝ hμ0.ne') (hμ y)).mdifferentiableAt
          h0) (((contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hψ hn) y).mdifferentiableAt h0)
    rw [twistedDeriv, e3, e2, e1, twistedDeriv]
    simp only [sub_mul, smul_mul_assoc]
    rw [div_eq_mul_inv]
    module
  have h2 : ‖twistedDeriv e n a k (fun y => (μ y)⁻¹ • (ψ y * n y)) y‖ ≤
      ‖twistedDeriv e n a k ψ y‖ / μ y + (K * S / 4 + N * S * L) / w := by
    have e1 : ‖-(frameDeriv e k μ y / μ y ^ 2) • (ψ y * n y)‖ ≤ K * S / 4 / w := by
      rw [norm_smul, norm_neg, norm_mul, hn1, mul_one, norm_div, Real.norm_eq_abs,
        Real.norm_of_nonneg (sq_nonneg _)]
      refine (mul_le_mul (div_le_div_of_nonneg_right hμd (sq_nonneg _)) hS (norm_nonneg _)
        (by positivity)).trans_eq ?_
      field_simp
    have e2 : ‖(μ y)⁻¹ • (twistedDeriv e n a k ψ y * n y + ψ y * frameDeriv e k n y)‖ ≤
        ‖twistedDeriv e n a k ψ y‖ / μ y + N * S * L / w := by
      have e3 : ‖twistedDeriv e n a k ψ y * n y + ψ y * frameDeriv e k n y‖ ≤
          ‖twistedDeriv e n a k ψ y‖ + S * μ y * N := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, hn1, mul_one]
        · rw [norm_mul]
          exact mul_le_mul hS hN (norm_nonneg _) (by positivity)
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hμ0.le, ← div_eq_inv_mul]
      refine (div_le_div_of_nonneg_right e3 hμ0.le).trans ?_
      rw [add_div, mul_div_assoc (N * S)]
      refine add_le_add_right ?_ _
      rw [mul_right_comm, mul_div_cancel_right₀ _ hμ0.ne', mul_comm S]
      exact le_mul_of_one_le_right (by positivity) ((one_le_div hw).2 hwL)
    rw [h1, add_div]
    linarith [norm_add_le (-(frameDeriv e k μ y / μ y ^ 2) • (ψ y * n y))
      ((μ y)⁻¹ • (twistedDeriv e n a k ψ y * n y + ψ y * frameDeriv e k n y))]
  refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
  set x := ‖twistedDeriv e n a k ψ y‖ / μ y
  set b := K * S / 4 + N * S * L
  have h3 : (x + b / w) ^ 2 ≤ 2 * x ^ 2 + 2 * (b ^ 2 / w ^ 2) := by
    rw [← div_pow]
    linarith [sq_nonneg (x - b / w)]
  have h4 : 0 ≤ b ^ 2 * x ^ 2 := by positivity
  have h5 : 0 ≤ 1 / w ^ 2 := by positivity
  rw [← div_pow]
  refine h3.trans ?_
  rw [← mul_one_div (b ^ 2)]
  linarith

variable [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **A spinor which is small near curves**, at the scale `t`: the function `s` is the square of the
length of a field with zeros along curves, and the square of the length of the spinor `ψ` is at most
`t¹²` times the length of the field, up to smaller terms. -/
structure IsSmallNearZeros (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (n : Y → ℍ[ℝ]) (K t : ℝ) (s : Y → ℝ) (a : Fin 3 → Y → ℝ) (ψ : Y → ℍ[ℝ]) : Prop where
  contMDiff_sq : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ s
  sq_mem (y : Y) : 0 ≤ s y ∧ s y ≤ K
  abs_frameDeriv_le (k : Fin 3) (y : Y) : |frameDeriv e k s y| ≤ K * √(s y)
  volume_le {ε : ℝ} (hε : 0 < ε) : (frameVolume e).real {y | √(s y) ≤ ε} ≤ K * ε ^ 2
  contMDiff_form (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (a k)
  abs_frameCurl_le (k : Fin 3) (y : Y) : |frameCurl he a k y| ≤ K * t ^ 12
  contMDiff_spinor : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ
  norm_sq_le (y : Y) : ‖ψ y‖ ^ 2 ≤ K * (t ^ 12 * √(s y) + t ^ 8)
  norm_twistedDeriv_sq_le (k : Fin 3) (y : Y) :
    ‖twistedDeriv e n a k ψ y‖ ^ 2 ≤ K * (t ^ 24 * s y + t ^ 16)

variable [CompactSpace Y]

/-- **Integrals over a spinor which is small near curves** are at most the integral of the deviation
of the spinor, and a constant. -/
private theorem IsSmallNearZeros.integral_le {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      e univ} {n ψ : Y → ℍ[ℝ]} {K t : ℝ} {s : Y → ℝ} {a : Fin 3 → Y → ℝ}
    (hs : IsSmallNearZeros he n K t s a ψ) (hn : Continuous n) (hK : 0 ≤ K) (ht : 0 < t) {F : Y → ℝ}
    (hF : Continuous F) {c : ℝ} (hc : 0 ≤ c) (hle : ∀ y, F y ≤ c * (|t ^ 12 * √(s y) - ‖ψ y‖ ^ 2| +
      (∑ k, ‖twistedDeriv e n a k ψ y‖ ^ 2) / (t ^ 12 * (s y + 1 / t ^ 8) ^ (3 / 8 : ℝ)) +
        (s y + 1 / t ^ 8) ^ (-(7 / 8) : ℝ))) :
    ∫ y, F y ∂frameVolume e ≤ c * (1 + K * (K + 1) ^ 2 + 7 * K) *
      (1 + ∫ y, (|t ^ 12 * √(s y) - ‖ψ y‖ ^ 2| + (∑ k, ‖twistedDeriv e n a k ψ y‖ ^ 2) /
        (t ^ 12 * (s y + 1 / t ^ 8) ^ (3 / 8 : ℝ))) ∂frameVolume e) := by
  set J : Y → ℝ := fun y => |t ^ 12 * √(s y) - ‖ψ y‖ ^ 2| + (∑ k, ‖twistedDeriv e n a k ψ y‖ ^ 2) /
    (t ^ 12 * (s y + 1 / t ^ 8) ^ (3 / 8 : ℝ))
  have hp (y : Y) : 0 < s y + 1 / t ^ 8 :=
    add_pos_of_nonneg_of_pos (hs.sq_mem y).1 (by positivity)
  have := isFiniteMeasure_frameVolume he
  have hψ := hs.contMDiff_spinor
  have hd (k : Fin 3) : Continuous (twistedDeriv e n a k ψ) :=
    (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn k)) hψ).continuous.sub
      ((hs.contMDiff_form k).continuous.smul (hψ.continuous.mul hn))
  have hpc (p : ℝ) : Continuous fun y => (s y + 1 / t ^ 8) ^ p :=
    (hs.contMDiff_sq.continuous.add continuous_const).rpow_const fun y => .inl (hp y).ne'
  have hJ : Continuous J :=
    ((continuous_const.mul hs.contMDiff_sq.continuous.sqrt).sub
      (hψ.continuous.norm.pow 2)).abs.add ((continuous_finsetSum _ fun k _ =>
        (hd k).norm.pow 2).div (continuous_const.mul (hpc _)) fun y =>
          (mul_pos (pow_pos ht 12) (Real.rpow_pos_of_pos (hp y) _)).ne')
  have hi {f : Y → ℝ} (hf : Continuous f) : Integrable f (frameVolume e) := by
    have := isLocallyFiniteMeasure_frameVolume he
    exact hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h4 := integral_add_rpow_neg_le hs.contMDiff_sq.continuous.measurable
    (fun y => (hs.sq_mem y).1) (fun ε => hs.volume_le) (by positivity : 0 < 1 / t ^ 8)
  have h5 := hs.volume_le (ε := K + 1) (add_pos_of_nonneg_of_pos hK zero_lt_one)
  have h6 : {y | √(s y) ≤ K + 1} = univ := eq_univ_of_forall fun y =>
    Real.sqrt_le_iff.2 ⟨add_nonneg hK zero_le_one, by nlinarith [(hs.sq_mem y).2]⟩
  have h7 : 0 ≤ ∫ y, J y ∂frameVolume e := integral_nonneg fun y => by
    have := hp y
    positivity
  rw [h6] at h5
  refine (integral_mono (hi hF) ((hi (hJ.add (hpc _))).const_mul c) hle).trans ?_
  rw [integral_const_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  refine (integral_add (hi hJ) (hi (hpc _))).trans_le ?_
  have h8 : 0 ≤ (K * (K + 1) ^ 2 + 7 * K) * ∫ y, J y ∂frameVolume e := by positivity
  linarith

/-- The distance of a spinor from the vacuum of its direction. -/
private theorem one_add_norm_sub_sq_le {C w μ G S : ℝ} {σ h p : ℍ[ℝ]} (hw0 : 0 < w) (hwC : w ≤ C)
    (hμ : 0 < μ) (h1 : ‖h‖ = 1) (hσ : 1 / 2 < ‖σ‖) (hh : h = ‖σ‖⁻¹ • σ) (hp : p = μ • σ)
    (hG : 1 / w ^ 2 ≤ G) (hS : S ≤ 12 * C * G) : 1 + S + ‖p - μ • h‖ ^ 2 ≤
      μ ^ 2 * ((C ^ 2 + 12 * C + 1) * (G / μ ^ 2 + (1 - ‖σ‖ ^ 2) ^ 2)) := by
  have hC : 0 < C := hw0.trans_le hwC
  have hG0 : 0 ≤ G := le_trans (by positivity) hG
  have h6 : 1 ≤ C ^ 2 * G := by
    have h7 : 1 ≤ C ^ 2 * (1 / w ^ 2) := by
      rw [mul_one_div, one_le_div (by positivity)]
      exact pow_le_pow_left₀ hw0.le hwC 2
    exact h7.trans (mul_le_mul_of_nonneg_left hG (by positivity))
  have h7 : ‖p - μ • h‖ ^ 2 ≤ μ ^ 2 * (1 - ‖σ‖ ^ 2) ^ 2 := by
    have h8 : σ = ‖σ‖ • h := by rw [hh, smul_inv_smul₀ ((lt_of_le_of_lt (by norm_num) hσ).ne')]
    have h9 : p - μ • h = (μ * (‖σ‖ - 1)) • h := by
      rw [hp, mul_smul, sub_smul, one_smul, ← h8, smul_sub]
    rw [h9, norm_smul, h1, mul_one, Real.norm_eq_abs, sq_abs, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [show (1 - ‖σ‖ ^ 2) ^ 2 = (‖σ‖ - 1) ^ 2 * (1 + ‖σ‖) ^ 2 by ring]
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀
        (le_add_of_nonneg_right (norm_nonneg _)))
  have h8 : μ ^ 2 * ((C ^ 2 + 12 * C + 1) * (G / μ ^ 2 + (1 - ‖σ‖ ^ 2) ^ 2)) =
      (C ^ 2 + 12 * C + 1) * G + (C ^ 2 + 12 * C + 1) * (μ ^ 2 * (1 - ‖σ‖ ^ 2) ^ 2) := by
    field_simp
  have h9 : μ ^ 2 * (1 - ‖σ‖ ^ 2) ^ 2 ≤
      (C ^ 2 + 12 * C + 1) * (μ ^ 2 * (1 - ‖σ‖ ^ 2) ^ 2) :=
    le_mul_of_one_le_left (by positivity) (by nlinarith)
  rw [h8]
  linarith

variable [T2Space Y]

/-- The direction of a spinor which is small near curves. -/
private theorem exists_direction (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {n : Y → ℍ[ℝ]} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ n) (hn1 : ∀ y, n y * n y = -1) {K : ℝ}
    (hK : 0 ≤ K) : ∃ A ≥ 1, ∃ C ≥ 1,
      ∀ {e'} (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ),
        IsComparable he he' K → ∀ {t : ℝ} {s : Y → ℝ} {a : Fin 3 → Y → ℝ} {ψ : Y → ℍ[ℝ]}, 1 ≤ t →
          IsSmallNearZeros he' n K t s a ψ → ∃ h ∈ InstantonFloer.Closed.gaugeGroup Y,
            ∃ (w μ : Y → ℝ) (σ : Y → ℍ[ℝ]), ContMDiff (𝓡 3) 𝓘(ℝ) ∞ μ ∧
              ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ ∧ ∀ y, 0 < w y ∧ w y ≤ C ∧
                w y ^ 2 = s y + A ^ 2 / t ^ 8 ∧ t ^ 4 ≤ μ y ∧ μ y ^ 2 = t ^ 12 * w y ∧
                  ψ y * n y = μ y • σ y ∧ ‖σ y‖ ≤ C ∧
                    (1 / 2 < ‖σ y‖ → h y = ‖σ y‖⁻¹ • σ y) ∧ ∀ k,
                      |frameDeriv e' k μ y| ≤ μ y ^ 2 / 6 ∧
                        ‖twistedDeriv e' n a k h y‖ ≤ C * t ^ 6 ∧
                          ‖twistedDeriv e' n a k σ y‖ ≤ C * t ^ 6 ∧
                            ‖twistedDeriv e' n a k σ y‖ ^ 2 ≤ C *
                              ((∑ k, ‖twistedDeriv e' n a k ψ y‖ ^ 2) / μ y ^ 2 + 1 / w y ^ 2) := by
  have hn2 (y : Y) : ‖n y‖ = 1 := norm_eq_one_of_mul_self (hn1 y)
  obtain ⟨N₀, hN₀⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_pi fun k =>
    (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn k)) hn).continuous).continuousOn
  set A := 1 + 2 * K
  set L := 1 + K + A ^ 2
  set S := 1 + 2 * K
  set N := 3 * (K * N₀)
  set B := 2 * (1 + (K * S / 4 + N * S * L) ^ 2)
  set E := B * (3 * K * (L + 1) + 1)
  have hE : 0 ≤ E := by positivity
  obtain ⟨C₇, hC₇⟩ := exists_nearlyParallel_of_isComparable he hn hn1 (K + S + 1 + E)
  have hS0 : 0 ≤ S := by positivity
  have hB : 0 ≤ B := by positivity
  have hL : 0 ≤ L := by positivity
  have hC0 := abs_nonneg C₇
  refine ⟨A, le_add_of_nonneg_right (mul_nonneg zero_le_two hK), K + S + 1 + E + |C₇| + B + L,
      by linarith,
    fun {e'} he' hc {t s a ψ} ht hs => ?_⟩
  obtain ⟨hs, hsK, hsd, -, ha, hcurl, hψ, hψs, hψd⟩ := hs
  have ht0 : 0 < t := one_pos.trans_le ht
  obtain ⟨w, μ, hμ, hwμ⟩ := exists_massFunction hs (fun y => (hsK y).1) hsd
      (le_add_of_nonneg_right (mul_nonneg zero_le_two hK) : 1 ≤ A)
    (by linarith) hK ht
  have hw0 (y : Y) : 0 < w y := (hwμ y).1
  have hw (y : Y) : w y ^ 2 = s y + A ^ 2 / t ^ 8 := (hwμ y).2.1
  have hμt (y : Y) : t ^ 4 ≤ μ y := (hwμ y).2.2.1
  have hμ0 (y : Y) : 0 < μ y := (pow_pos ht0 4).trans_le (hμt y)
  have hμw (y : Y) : μ y ^ 2 = t ^ 12 * w y := (hwμ y).2.2.2.1
  have hμd (k : Fin 3) (y : Y) := (hwμ y).2.2.2.2 k
  have hsw (y : Y) : s y ≤ w y ^ 2 := (hw y).symm ▸ le_add_of_nonneg_right (by positivity)
  have htw (y : Y) : t ^ 8 ≤ t ^ 12 * w y := by
    rw [← hμw, show t ^ 8 = (t ^ 4) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity) (hμt y) 2
  have hwL (y : Y) : w y ≤ L := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h1 : A ^ 2 / t ^ 8 ≤ A ^ 2 := div_le_self (sq_nonneg A) (one_le_pow₀ ht)
    have h2 : 1 ≤ L := le_add_of_le_of_nonneg (le_add_of_nonneg_right hK) (sq_nonneg A)
    rw [hw]
    nlinarith [(hsK y).2]
  have hN (k : Fin 3) (y : Y) : ‖frameDeriv e' k n y‖ ≤ N := by
    rw [frameDeriv_eq_sum_frameMatrix_smul he e']
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (K * N₀) fun j _ => ?_).trans_eq
      (by simp [N]))
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hc.matrix_le y k j) ((norm_le_pi_norm _ j).trans (hN₀ y (mem_univ y)))
      (norm_nonneg _) hK
  have hS (y : Y) : ‖ψ y‖ ≤ S * μ y := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (hμ0 y).le)
    have h1 : √(s y) ≤ w y := Real.sqrt_le_iff.2 ⟨(hw0 y).le, hsw y⟩
    have h2 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1
      (by positivity : 0 ≤ t ^ 12)) (htw y)) hK
    have h3 : 0 ≤ (1 + 4 * K ^ 2) * μ y ^ 2 := by positivity
    have h4 : 0 ≤ K * μ y ^ 2 := by positivity
    rw [← hμw] at h2
    refine (hψs y).trans (h2.trans ?_)
    rw [mul_pow]
    linarith
  set G : Y → ℝ := fun y => (∑ k, ‖twistedDeriv e' n a k ψ y‖ ^ 2) / μ y ^ 2 + 1 / w y ^ 2
  have hG (y : Y) : G y ≤ (3 * K * (L + 1) + 1) * t ^ 12 := by
    have h1 : ∑ k, ‖twistedDeriv e' n a k ψ y‖ ^ 2 ≤ 3 * K * (L + 1) * t ^ 12 * μ y ^ 2 := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => hψd k y).trans ?_
      have h2 : t ^ 24 * s y ≤ t ^ 24 * (L * w y) := by
        refine mul_le_mul_of_nonneg_left ((hsw y).trans ?_) (by positivity)
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hwL y) (hw0 y).le
      have h3 : t ^ 16 ≤ t ^ 24 * w y := by
        have h4 := mul_le_mul_of_nonneg_left (htw y) (by positivity : 0 ≤ t ^ 12)
        have h5 : t ^ 16 ≤ t ^ 12 * t ^ 8 := by
          rw [← pow_add]
          exact pow_le_pow_right₀ ht (by norm_num)
        linarith
      have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hK
      rw [hμw]
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      linarith
    have h2 : 1 / w y ^ 2 ≤ t ^ 12 := by
      have h3 : 1 ≤ t ^ 4 * w y := by
        have h4 : t ^ 8 * 1 ≤ t ^ 8 * (t ^ 4 * w y) := by linarith [htw y]
        exact le_of_mul_le_mul_left h4 (by positivity)
      rw [div_le_iff₀ (by have := hw0 y; positivity)]
      refine (one_le_pow₀ h3 (n := 2)).trans ?_
      rw [mul_pow, ← pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (by norm_num)) (sq_nonneg _)
    rw [add_mul, one_mul]
    exact add_le_add ((div_le_iff₀ (by have := hμ0 y; positivity)).2 h1) h2
  set σ : Y → ℍ[ℝ] := fun y => (μ y)⁻¹ • (ψ y * n y)
  have hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ :=
    (hμ.inv₀ fun y => (hμ0 y).ne').smul (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hψ hn)
  have hσψ (y : Y) : ‖σ y‖ = ‖ψ y‖ / μ y := by
    rw [norm_smul, norm_inv, norm_mul, hn2, mul_one, Real.norm_of_nonneg (hμ0 y).le, div_eq_inv_mul]
  have hσS (y : Y) : ‖σ y‖ ≤ S := by
    rw [hσψ, div_le_iff₀ (hμ0 y)]
    exact hS y
  have hσd (k : Fin 3) (y : Y) : ‖twistedDeriv e' n a k σ y‖ ^ 2 ≤ B * G y := by
    refine (norm_twistedDeriv_inv_smul_mul_sq_le hn hn2 hψ hμ a (hμ0 y) (hw0 y) (hwL y) hK
      (hμd k y).2 (hN k y) (hS y) (by positivity)).trans (mul_le_mul_of_nonneg_left
        (add_le_add_left ?_ _) (by positivity))
    exact div_le_div_of_nonneg_right (Finset.single_le_sum (f := fun k =>
      ‖twistedDeriv e' n a k ψ y‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)) (sq_nonneg _)
  have hσt (k : Fin 3) (y : Y) : ‖twistedDeriv e' n a k σ y‖ ≤ (K + S + 1 + E) * t ^ 6 := by
    refine le_of_sq_le_sq ((hσd k y).trans ((mul_le_mul_of_nonneg_left (hG y)
      (by positivity)).trans ?_)) (by positivity)
    rw [mul_pow, ← pow_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (?_ : E ≤ _) (by positivity)
    nlinarith
  have h1 (k : Fin 3) (y : Y) : |frameCurl he' a k y| ≤ (K + S + 1 + E) * (t ^ 6) ^ 2 := by
    rw [← pow_mul]
    exact (hcurl k y).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  obtain ⟨h, hh, hhd, hhσ⟩ := hC₇ he' ⟨fun y i j => (hc.matrix_le y i j).trans (by linarith),
    fun y i j => (hc.matrix_symm_le y i j).trans (by linarith),
      fun y i j k => (hc.structureFunction_le y i j k).trans (by linarith)⟩ (t ^ 6) (one_le_pow₀ ht)
        a ha h1 σ hσ (fun y => (hσS y).trans (by linarith)) hσt
  refine ⟨h, hh, w, μ, σ, hμ, hσ, fun y => ⟨hw0 y, (hwL y).trans (by linarith), hw y, hμt y, hμw y,
    (smul_inv_smul₀ (hμ0 y).ne' _).symm, (hσS y).trans (by linarith), hhσ y, fun k =>
      ⟨(hμd k y).1, (hhd k y).trans ?_, (hσt k y).trans ?_, (hσd k y).trans ?_⟩⟩⟩
  · exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₇]) (by positivity)
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · exact mul_le_mul_of_nonneg_right (by linarith) (by have := hw0 y; positivity)

/-- **A mass for a spinor which is small near curves.** The unit quaternions `h` are the direction
of the spinor, turned by `n`, and `μ` is the mass. Where the density `f` is less than one, the
distance of the spinor from the vacuum `μ h` and the derivatives of `h` are bounded by the density
`g`. The integrals of the densities are bounded by the deviation of the spinor from the length of
the field. -/
theorem exists_mass_of_isSmallNearZeros
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {n : Y → ℍ[ℝ]}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ n) (hn1 : ∀ y, n y * n y = -1) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C ≥ 1, ∀ {e'} (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ),
      IsComparable he he' K → ∀ {t : ℝ} {s : Y → ℝ} {a : Fin 3 → Y → ℝ} {ψ : Y → ℍ[ℝ]}, 1 ≤ t →
        IsSmallNearZeros he' n K t s a ψ → ∃ h ∈ InstantonFloer.Closed.gaugeGroup Y,
          (∀ k y, ‖twistedDeriv e' n a k h y‖ ≤ C * t ^ 6) ∧ ∃ μ f g : Y → ℝ,
            ContMDiff (𝓡 3) 𝓘(ℝ) ∞ μ ∧ (∀ y, t ^ 4 ≤ μ y ∧ μ y ≤ C * t ^ 6) ∧
            (∀ k y, |frameDeriv e' k μ y| ≤ μ y ^ 2 / 6) ∧ ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f ∧
            (∀ y, 0 ≤ f y) ∧ (∀ k y, |frameDeriv e' k f y| ≤ C * t ^ 6) ∧ Continuous g ∧
            (∀ y, 0 ≤ g y) ∧ (∀ y, f y < 1 → 1 + ∑ k, ‖twistedDeriv e' n a k h y‖ ^ 2 +
              ‖ψ y * n y - μ y • h y‖ ^ 2 ≤ μ y ^ 2 * g y) ∧
            let I := ∫ y, (|t ^ 12 * √(s y) - ‖ψ y‖ ^ 2| + (∑ k, ‖twistedDeriv e' n a k ψ y‖ ^ 2) /
              (t ^ 12 * (s y + 1 / t ^ 8) ^ (3 / 8 : ℝ))) ∂frameVolume e'
            ∫ y, (f y + g y) ∂frameVolume e' ≤ C / t ^ 7 * (1 + I) ∧
              ∫ y, ∑ k, ‖twistedDeriv e' n a k h y‖ ^ 2 ∂frameVolume e' ≤ C * t ^ 5 * (1 + I) := by
  obtain ⟨A, hA, C, hC, hAC⟩ := exists_direction he hn hn1 hK
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  set M := C ^ 2 + 12 * C + 1
  set V := 1 + K * (K + 1) ^ 2 + 7 * K
  set R := (1 + 2 * K) * A ^ 2
  have hR : 0 ≤ R := by positivity
  have hM : 0 ≤ M := by positivity
  have hV : 0 ≤ V := by positivity
  have hC1 : 0 ≤ 8 * C ^ 2 * (1 + C ^ 2) := by positivity
  have hC2 : 0 ≤ ((2 + M) * R + M) * V := by positivity
  have hC3 : 0 ≤ (12 * C ^ 2 + 6 * C ^ 2 * R) * V := by positivity
  refine ⟨C + 8 * C ^ 2 * (1 + C ^ 2) + ((2 + M) * R + M) * V + (12 * C ^ 2 + 6 * C ^ 2 * R) * V,
    by linarith, fun {e'} he' hc {t s a ψ} ht hs => ?_⟩
  obtain ⟨h, hh, w, μ, σ, hμ, hσ, hy⟩ := hAC he' hc ht hs
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hμ0 (y : Y) : 0 < μ y := (pow_pos ht0 4).trans_le (hy y).2.2.2.1
  set G : Y → ℝ := fun y => (∑ k, ‖twistedDeriv e' n a k ψ y‖ ^ 2) / μ y ^ 2 + 1 / w y ^ 2
  set J : Y → ℝ := fun y => |t ^ 12 * √(s y) - ‖ψ y‖ ^ 2| + (∑ k, ‖twistedDeriv e' n a k ψ y‖ ^ 2) /
    (t ^ 12 * (s y + 1 / t ^ 8) ^ (3 / 8 : ℝ))
  set Φ : Y → ℝ := fun y => J y + (s y + 1 / t ^ 8) ^ (-(7 / 8) : ℝ)
  have hσψ (y : Y) : ‖σ y‖ ^ 2 = ‖ψ y‖ ^ 2 / (t ^ 12 * w y) := by
    obtain ⟨hw0, -, -, -, hμw, hψσ, -⟩ := hy y
    have h1 := congrArg norm hψσ
    rw [norm_mul, norm_eq_one_of_mul_self (hn1 y), mul_one, norm_smul,
      Real.norm_of_nonneg (hμ0 y).le] at h1
    rw [h1, mul_pow, hμw, mul_div_cancel_left₀ _ (by positivity)]
  have h1 (y : Y) : (1 - ‖σ y‖ ^ 2) ^ 2 ≤ (1 + 2 * K) * (A ^ 2 / t ^ 7 * Φ y) ∧
      G y / μ y ^ 2 ≤ 1 / t ^ 7 * Φ y := by
    obtain ⟨hw0, -, hw, -, hμw, -⟩ := hy y
    have h1 := density_le (D := ∑ k, ‖twistedDeriv e' n a k ψ y‖ ^ 2) ht hA (hs.sq_mem y).1 hw0 hw
      (sq_nonneg _) (hs.norm_sq_le y) hK (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rwa [← hσψ, ← hμw] at h1
  have hp (y : Y) : 0 < s y + 1 / t ^ 8 :=
    add_pos_of_nonneg_of_pos (hs.sq_mem y).1 (by positivity)
  have hψ := hs.contMDiff_spinor
  have hd (k : Fin 3) : Continuous (twistedDeriv e' n a k ψ) :=
    (contMDiff_frameDeriv (contMDiffOn_univ.1 (he'.contMDiffOn k)) hψ).continuous.sub
      ((hs.contMDiff_form k).continuous.smul (hψ.continuous.mul hn.continuous))
  set f : Y → ℝ := fun y => 2 * (1 - ‖σ y‖ ^ 2) ^ 2
  set g : Y → ℝ := fun y => M * (G y / μ y ^ 2 + (1 - ‖σ y‖ ^ 2) ^ 2)
  have hσ2 : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => ‖σ y‖ ^ 2 := (contDiff_norm_sq ℝ).comp_contMDiff hσ
  have hf12 (y : Y) (hy : f y < 1) : 1 / 2 < ‖σ y‖ := by
    by_contra h2
    have h3 : ‖σ y‖ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (not_lt.1 h2) 2
    have h4 : (3 / 4) ^ 2 ≤ (1 - ‖σ y‖ ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    simp only [f] at hy
    linarith
  have ht6 : 0 < t ^ 6 := by positivity
  have hG0 (y : Y) : 0 ≤ G y := by
    have := (hy y).1
    positivity
  have hI : 0 ≤ ∫ y, J y ∂frameVolume e' := integral_nonneg fun y => by
    have := hp y
    positivity
  have hwc : Continuous w := by
    have h4 : w = fun y => μ y ^ 2 / t ^ 12 := funext fun y => by
      rw [(hy y).2.2.2.2.1, mul_div_cancel_left₀ _ (by positivity)]
    exact h4 ▸ (hμ.continuous.pow 2).div_const _
  have hg : Continuous g := continuous_const.mul ((((continuous_finsetSum _ fun k _ =>
    (hd k).norm.pow 2).div (hμ.continuous.pow 2) fun y => (pow_pos (hμ0 y) 2).ne').add
      (continuous_const.div (hwc.pow 2) fun y => (pow_pos (hy y).1 2).ne')).div
        (hμ.continuous.pow 2) (fun y => (pow_pos (hμ0 y) 2).ne') |>.add
          ((continuous_const.sub hσ2.continuous).pow 2))
  have hf : Continuous f := continuous_const.mul ((continuous_const.sub hσ2.continuous).pow 2)
  have hhG (y : Y) (hy' : 1 / 2 < ‖σ y‖) :
      ∑ k, ‖twistedDeriv e' n a k h y‖ ^ 2 ≤ 12 * C * G y := by
    refine (Finset.sum_le_card_nsmul _ _ (4 * (C * G y)) fun k _ => ?_).trans_eq
      (by simp; ring)
    have h4 := norm_twistedDeriv_le_two_mul (e := e') hn1 hσ hh.1 hh.2
      (fun y => (hy y).2.2.2.2.2.2.2.1) a k hy'
    refine (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans ?_
    rw [mul_pow]
    linarith [((hy y).2.2.2.2.2.2.2.2 k).2.2.2]
  have hdh (k : Fin 3) : Continuous (twistedDeriv e' n a k h) :=
    (contMDiff_frameDeriv (contMDiffOn_univ.1 (he'.contMDiffOn k)) hh.1).continuous.sub
      ((hs.contMDiff_form k).continuous.smul (hh.1.continuous.mul hn.continuous))
  refine ⟨h, hh, fun k y => ?_, μ, f, g, hμ, fun y => ⟨(hy y).2.2.2.1, ?_⟩, fun k y => ?_, ?_,
    fun y => by positivity, fun k y => ?_, hg, fun y => ?_, fun y hfy => ?_, ?_, ?_⟩
  · exact ((hy y).2.2.2.2.2.2.2.2 k).2.1.trans (mul_le_mul_of_nonneg_right (by linarith) ht6.le)
  · obtain ⟨-, hwC, -, -, hμw, -⟩ := hy y
    refine (le_of_sq_le_sq ?_ (by positivity) : μ y ≤ C * t ^ 6).trans
      (mul_le_mul_of_nonneg_right (by linarith) ht6.le)
    rw [hμw, mul_pow, ← pow_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  · exact ((hy y).2.2.2.2.2.2.2.2 k).1
  · exact contMDiff_const.mul ((contMDiff_const.sub hσ2).pow 2)
  · have h4 : HasDerivAt (fun x : ℝ => 2 * (1 - x) ^ 2) (2 * (2 * (1 - ‖σ y‖ ^ 2) * -1))
        (‖σ y‖ ^ 2) := by
      simpa using (((hasDerivAt_id (‖σ y‖ ^ 2)).const_sub 1).pow 2).const_mul 2
    obtain ⟨-, -, -, -, -, -, hσC, -, hk⟩ := hy y
    have h5 : |⟪σ y, twistedDeriv e' n a k σ y⟫| ≤ C * (C * t ^ 6) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hσC (hk k).2.2.1 (norm_nonneg _) hC0)
    have h6 : |1 - ‖σ y‖ ^ 2| ≤ 1 + C ^ 2 := abs_le.2
      ⟨by nlinarith [norm_nonneg (σ y)], by nlinarith [norm_nonneg (σ y)]⟩
    have h7 := mul_le_mul h5 h6 (abs_nonneg _) (by positivity)
    rw [frameDeriv_comp_real k ((hσ2 y).mdifferentiableAt (by simp)) h4,
      frameDeriv_norm_sq hn1 hσ a, smul_eq_mul, show 2 * ⟪σ y, twistedDeriv e' n a k σ y⟫ *
        (2 * (2 * (1 - ‖σ y‖ ^ 2) * -1)) = -8 * (⟪σ y, twistedDeriv e' n a k σ y⟫ *
          (1 - ‖σ y‖ ^ 2)) by ring, abs_mul, abs_mul, show |(-8 : ℝ)| = 8 by norm_num]
    refine le_trans (b := 8 * C ^ 2 * (1 + C ^ 2) * t ^ 6) (by linarith) ?_
    exact mul_le_mul_of_nonneg_right (by linarith) ht6.le
  · exact mul_nonneg hM (add_nonneg (div_nonneg (hG0 y) (sq_nonneg _)) (sq_nonneg _))
  · have h4 := hf12 y hfy
    obtain ⟨hw0, hwC, -, -, -, hψσ, -, hhσ, -⟩ := hy y
    exact one_add_norm_sub_sq_le hw0 hwC (hμ0 y) (hh.2 y) h4 (hhσ h4) hψσ
      (le_add_of_nonneg_left (by positivity)) (hhG y h4)
  · have h4 (y : Y) : f y + g y ≤ ((2 + M) * R + M) / t ^ 7 * Φ y := by
      have h5 := mul_le_mul_of_nonneg_left (h1 y).1 (by positivity : 0 ≤ 2 + M)
      have h6 := mul_le_mul_of_nonneg_left (h1 y).2 hM
      calc f y + g y = (2 + M) * (1 - ‖σ y‖ ^ 2) ^ 2 + M * (G y / μ y ^ 2) := by
            simp only [f, g]; ring
        _ ≤ _ := add_le_add h5 h6
        _ = _ := by simp only [R]; ring
    refine (hs.integral_le hn.continuous hK ht0 (hf.add hg) (by positivity) h4).trans ?_
    rw [div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) (by positivity)) (add_nonneg zero_le_one hI)
  · have h4 (y : Y) : ∑ k, ‖twistedDeriv e' n a k h y‖ ^ 2 ≤
        (12 * C ^ 2 + 6 * C ^ 2 * R) * t ^ 5 * Φ y := by
      have h5 : 0 ≤ Φ y := by
        have := hp y
        positivity
      obtain ⟨hw0, hwC, -, -, hμw, -, -, -, hk⟩ := hy y
      by_cases h6 : 1 / 2 < ‖σ y‖
      · have h7 : G y ≤ C * t ^ 5 * Φ y := by
          have h8 := (h1 y).2
          rw [div_le_iff₀ (pow_pos (hμ0 y) 2), hμw] at h8
          refine h8.trans ?_
          calc 1 / t ^ 7 * Φ y * (t ^ 12 * w y) = w y * (t ^ 5 * Φ y) := by
                field_simp
            _ ≤ C * (t ^ 5 * Φ y) := mul_le_mul_of_nonneg_right hwC (by positivity)
            _ = _ := by ring
        have h8 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 12 * C)
        have h9 : 0 ≤ 6 * C ^ 2 * R * t ^ 5 * Φ y := by positivity
        linarith [hhG y h6]
      · have h7 : 1 ≤ f y := by
          by_contra h8
          exact h6 (hf12 y (not_le.1 h8))
        have h8 : ∑ k, ‖twistedDeriv e' n a k h y‖ ^ 2 ≤ 3 * (C * t ^ 6) ^ 2 := by
          refine (Finset.sum_le_card_nsmul _ _ ((C * t ^ 6) ^ 2) fun k _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hk k).2.1 2).trans_eq ?_
          simp
        have h9 : 3 * (C * t ^ 6) ^ 2 ≤ 3 * (C * t ^ 6) ^ 2 * f y :=
          le_mul_of_one_le_right (by positivity) h7
        have h10 := mul_le_mul_of_nonneg_left (h1 y).1
          (by positivity : 0 ≤ 3 * (C * t ^ 6) ^ 2 * 2)
        have h11 : 3 * (C * t ^ 6) ^ 2 * 2 * ((1 + 2 * K) * (A ^ 2 / t ^ 7 * Φ y)) =
            6 * C ^ 2 * R * t ^ 5 * Φ y := by
          simp only [R]
          field_simp
          ring
        have h12 : 0 ≤ 12 * C ^ 2 * t ^ 5 * Φ y := by positivity
        simp only [f] at h9
        linarith
    refine (hs.integral_le hn.continuous hK ht0
      (continuous_finsetSum _ fun k _ => (hdh k).norm.pow 2) (by positivity) h4).trans ?_
    rw [mul_right_comm _ (t ^ 5)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (add_nonneg zero_le_one hI)

end SeibergWitten.FlowAsymptotics

/-
The slopes of the values of solutions for a large perturbation whose field has zeros.
-/
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.ZerosSolutions
import Canon.Lemmas.Analysis.NormedShortcuts
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The slopes of values for a field with zeros

Consider solutions on a closed three-manifold with the perturbation `r v - b`, where the field `v`
may vanish along curves and the forms are exact.  The value of the functional for the perturbation
`t v - b` at a fixed pair, divided by `π t`, is a function of `t`.  At a solution for `t = r` its
derivative is small if the value is not large.

## Main results

* `SeibergWitten.FlowAsymptotics.exists_curvature_bounds`: the curvature of a solution is bounded by
  its product with a primitive of the field.
* `SeibergWitten.FlowAsymptotics.exists_slope_le`: the slopes.
-/

open scoped ContDiff
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten.LargeField

noncomputable section

namespace SeibergWitten.FlowAsymptotics

/-- The inequality behind the bound of the slopes: `V` is the product of a form with the curvature
of a solution, `E` the integral of its curvature and `w` its level. -/
private theorem exists_abs_div_le (c₀ : ℝ) {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) : ∃ C, ∀ r ≥ C,
    ∀ E V A w : ℝ, 0 ≤ E → E ≤ c * r → |V| ≤ c * (E + 1) →
      |A| ≤ c * (r ^ (23 / 24 : ℝ) * (E + 1)) → E ≤ b * V + c * (Real.log r + 1) →
        w = V / Real.pi + A / (Real.pi * r) + c₀ →
          |w| ≤ C * r ∧ |A / (Real.pi * r ^ 2)| ≤ C * (max w 0 + 1) / r ^ (49 / 48 : ℝ) := by
  have hc := hb.trans hbc
  have hπ := Real.pi_gt_three
  have hπ4 := Real.pi_le_four
  have hπ0 := Real.pi_pos
  set c₁ := c * (106 + 8 * |c₀|) + 2
  set C := (2 * c ^ 2 + 1) ^ 24 + (2 * c * (c + 1) + |c₀|) + c * c₁
  have hC1 : 1 ≤ (2 * c ^ 2 + 1) ^ 24 := one_le_pow₀ (by nlinarith [sq_nonneg c])
  have h1 : 0 ≤ 2 * c * (c + 1) + |c₀| := by positivity
  have h2 : 0 ≤ c * c₁ := by positivity
  refine ⟨C, fun r hr E V A w hE hEr hV hA hEV hw => ?_⟩
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  set q := r ^ (1 / 48 : ℝ)
  have hq1 : 1 ≤ q := Real.one_le_rpow hr1 (by norm_num)
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hq (n : ℕ) : r ^ (n / 48 : ℝ) = q ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    congr 1
    ring
  have hrq : r = q ^ 48 := by
    rw [← hq]
    norm_num
  have hr23 : r ^ (23 / 24 : ℝ) = q ^ 46 := by
    rw [← hq]
    norm_num
  have hr49 : r ^ (49 / 48 : ℝ) = q ^ 49 := by
    rw [← hq]
    norm_num
  have hq2 : 2 * c ^ 2 + 1 ≤ q ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 24) (by norm_num) (by positivity) ?_
    rw [← pow_mul, ← hrq]
    linarith
  have hlog : Real.log r ≤ 48 * q := by
    rw [hrq, Real.log_pow]
    push_cast
    have := Real.log_le_sub_one_of_pos hq0
    linarith
  have hAr : |A / r| ≤ c * (E + 1) / q ^ 2 := by
    rw [abs_div, abs_of_pos hr0, div_le_div_iff₀ hr0 (by positivity), hrq]
    rw [hr23] at hA
    calc _ ≤ c * (q ^ 46 * (E + 1)) * q ^ 2 := by gcongr
      _ = _ := by ring
  set M := max w 0
  have hM : 0 ≤ M := le_max_right _ _
  have hE1 : E + 1 ≤ c₁ * (M + 1) * q := by
    have h3 : V = Real.pi * (w - c₀) - A / r := by
      rw [hw]
      field_simp
      ring
    have h4 : Real.pi * (w - c₀) ≤ 4 * (M + |c₀|) := by
      have h5 : w - c₀ ≤ M + |c₀| := by linarith [le_max_left w 0, neg_abs_le c₀]
      calc _ ≤ Real.pi * (M + |c₀|) := by gcongr
        _ ≤ _ := by gcongr
    have h5 : c * (c * (E + 1) / q ^ 2) ≤ 1 / 2 * (E + 1) := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hq2 (by positivity : 0 ≤ E + 1)
      linarith
    have h6 : b * V ≤ c * (4 * (M + |c₀|)) + 1 / 2 * (E + 1) := by
      rw [h3, mul_sub]
      have h7 := (mul_le_mul_of_nonneg_left h4 hb).trans
        (mul_le_mul_of_nonneg_right hbc (by positivity))
      have h8 := (mul_le_mul_of_nonneg_left (neg_le_of_abs_le hAr) hb)
      have h9 := mul_le_mul_of_nonneg_right hbc (by positivity : 0 ≤ c * (E + 1) / q ^ 2)
      linarith
    have h8 := mul_le_mul_of_nonneg_left hlog hc
    have h9 : E + 1 ≤ c * (8 * M + 8 * |c₀| + 96 * q + 2) + 2 := by linarith
    refine h9.trans ?_
    have h10 : 8 * M + 8 * |c₀| + 96 * q + 2 ≤ (106 + 8 * |c₀|) * ((M + 1) * q) := by
      have h11 : M + 1 ≤ (M + 1) * q := le_mul_of_one_le_right (by positivity) hq1
      have h12 : q ≤ (M + 1) * q := le_mul_of_one_le_left hq0.le (le_add_of_nonneg_left hM)
      have h13 := mul_le_mul_of_nonneg_left (show 1 ≤ (M + 1) * q from
          (le_add_of_nonneg_left hM).trans h11) (abs_nonneg c₀)
      linarith
    have h11 : 1 ≤ (M + 1) * q := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left hM) hq1
    have h12 := mul_le_mul_of_nonneg_left h10 hc
    linarith
  have hA0 : |A / (Real.pi * r)| ≤ |A / r| := by
    rw [mul_comm, ← div_div, abs_div, abs_of_pos hπ0]
    exact div_le_self (abs_nonneg _) (le_trans (by norm_num) hπ.le)
  constructor
  · have h3 : |V / Real.pi| ≤ c * (E + 1) := by
      rw [abs_div, abs_of_pos hπ0]
      exact (div_le_self (abs_nonneg _) (le_trans (by norm_num) hπ.le)).trans hV
    have h4 : c * (E + 1) / q ^ 2 ≤ c * (E + 1) := div_le_self (by positivity) (one_le_pow₀ hq1)
    have h5 := mul_le_mul_of_nonneg_left hEr hc
    have h6 := mul_le_mul_of_nonneg_right (show 2 * c * (c + 1) + |c₀| ≤ C by linarith) hr0.le
    have h7 := le_mul_of_one_le_right (by positivity : 0 ≤ 2 * c + |c₀|) hr1
    rw [hw]
    refine ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans ?_
    linarith
  · have h3 : |A / (Real.pi * r ^ 2)| ≤ |A| / r ^ 2 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < Real.pi * r ^ 2)]
      exact div_le_div_of_nonneg_left (abs_nonneg A) (by positivity)
        (le_mul_of_one_le_left (by positivity) (le_trans (by norm_num) hπ.le))
    refine h3.trans ?_
    rw [hr49, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [hr23] at hA
    calc |A| * q ^ 49 ≤ c * (q ^ 46 * (c₁ * (M + 1) * q)) * q ^ 49 := by
          gcongr
          exact hA.trans (by gcongr)
      _ = c * c₁ * (M + 1) * r ^ 2 := by
          rw [hrq]
          ring
      _ ≤ C * (M + 1) * r ^ 2 := by
          gcongr
          exact le_add_of_nonneg_left (add_nonneg (zero_le_one.trans hC1) h1)

/-- The slopes of the levels `(A + t V) / (π t) + c₀`. -/
private theorem exists_slope_le_of_bounds (c₀ : ℝ) {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) :
    ∃ C₀, ∀ C ≥ C₀, ∀ r ≥ C₀, 1 ≤ r → ∀ E V A : ℝ, 0 ≤ E → E ≤ c * r → |V| ≤ c * (E + 1) →
      |A| ≤ c * (r ^ (23 / 24 : ℝ) * (E + 1)) → E ≤ b * V + c * (Real.log r + 1) →
        let w t := (Real.pi * t)⁻¹ * (A + t * V) + c₀
        |w r| ≤ C * r ∧ |deriv w r| ≤ C * (max (w r) 0 + 1) / r ^ (49 / 48 : ℝ) := by
  obtain ⟨C₀, h⟩ := exists_abs_div_le c₀ hb hbc
  refine ⟨C₀, fun C hC r hr hr1 E V A hE hEr hV hA hEV => ?_⟩
  have hr0 : 0 < r := by linarith
  have hπ := Real.pi_ne_zero
  intro w
  have hw : w r = V / Real.pi + A / (Real.pi * r) + c₀ := by
    simp only [w]
    field_simp
    ring
  have hd : deriv w r = -(A / (Real.pi * r ^ 2)) := by
    have h := ((((hasDerivAt_id r).const_mul Real.pi).inv (mul_ne_zero hπ hr0.ne')).mul
      (((hasDerivAt_id r).mul_const V).const_add A)).add_const c₀
    refine h.deriv.trans ?_
    simp only [id, Pi.inv_apply]
    field_simp
    ring
  obtain ⟨h1, h2⟩ := h r hr E V A (w r) hE hEr hV hA hEV hw
  rw [hd, abs_neg]
  exact ⟨h1.trans (by gcongr), h2.trans (by gcongr)⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : M) → TangentSpace (𝓡 3) x} {v b l ξ : M → Fin 3 → ℝ} [T2Space M] [MeasurableSpace M]
  [BorelSpace M]

/-- The curvature of the solutions and its products with two forms. -/
theorem exists_curvature_bounds
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l) (hξ : Continuous ξ)
    {R c : ℝ} (hc : 0 < c) (hg : ∀ ε > 0, ∃ g : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ ∀ y,
      ‖-l y + fun i => frameDeriv e i g y‖ ≤ R ∧
        c * √(v y ⬝ᵥ v y) - ε ≤ (-l y + fun i => frameDeriv e i g y) ⬝ᵥ v y)
    (hvol : ∃ C, ∀ ε > 0, (frameVolume e).real {y | √(v y ⬝ᵥ v y) ≤ ε} ≤ C * ε ^ 2) :
    ∃ C, 8 / c ≤ C ∧ ∀ r, 1 ≤ r → ∀ x, IsPath he u v b r (fun _ => x) →
      ∀ E, E = ∫ y, r * ‖spinorVector (direction he u y) (x.2 y) - v y‖ ∂frameVolume e →
        E ≤ C * r ∧ |∫ y, l y ⬝ᵥ (starCurvature he u x.1 y - starCurvature he u 0 y)
          ∂frameVolume e| ≤ C * (E + 1) ∧ |∫ y, ξ y ⬝ᵥ (starCurvature he u x.1 y -
            starCurvature he u 0 y) ∂frameVolume e| ≤ C * (E + 1) ∧
              E ≤ 8 / c * ∫ y, l y ⬝ᵥ (starCurvature he u x.1 y - starCurvature he u 0 y)
                ∂frameVolume e + C * (Real.log r + 1) := by
  obtain ⟨κ, hκ, h1⟩ := exists_integral_norm_spinorVector_sub_le hdir hn hv hb hl.neg hc hg hvol
  obtain ⟨K, hK, h2⟩ := exists_norm_spinorVector_sub_le hdir hn hv hb
  obtain ⟨C₁, hC₁, h3⟩ := exists_abs_integral_dotProduct_starCurvature_le hdir hv hb hl.continuous
  obtain ⟨C₂, hC₂, h4⟩ := exists_abs_integral_dotProduct_starCurvature_le hdir hv hb hξ
  set B := ∫ y, l y ⬝ᵥ (b y - starCurvature he u 0 y) ∂frameVolume e with hB
  have := isLocallyFiniteMeasure_frameVolume he
  set m := (frameVolume e).real univ with hm
  have hm0 : 0 ≤ m := measureReal_nonneg
  have hc0 : 0 ≤ 8 / c := by positivity
  have hB0 : 0 ≤ 8 / c * |B| := by positivity
  have hKm : 0 ≤ K * m := by positivity
  refine ⟨8 / c + (8 / c * |B| + κ) + K * m + C₁ + C₂, by linarith, ?_⟩
  rintro r hr x hx E rfl
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  set E := ∫ y, r * ‖spinorVector (direction he u y) (x.2 y) - v y‖ ∂frameVolume e
  have hE : 0 ≤ E := integral_nonneg fun y => by positivity
  refine ⟨?_, (h3 r hr0.le x hx).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),
    (h4 r hr0.le x hx).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)), ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (by linarith : K * m ≤ _) hr0.le)
    refine (integral_mono_of_nonneg (.of_forall fun y => by positivity) (integrable_const (r * K))
      (.of_forall fun y => mul_le_mul_of_nonneg_left (h2 r hr x hx y) hr0.le)).trans_eq ?_
    rw [integral_const, smul_eq_mul, ← hm]
    ring
  · have h5 : ∫ y, r * (-l y ⬝ᵥ (v y - spinorVector (direction he u y) (x.2 y))) ∂frameVolume e =
        ∫ y, l y ⬝ᵥ (starCurvature he u x.1 y - starCurvature he u 0 y) ∂frameVolume e - B := by
      rw [integral_dotProduct_starCurvature_sub hdir hv hb hl.continuous hx, hB,
        add_sub_cancel_right]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [neg_dotProduct, ← dotProduct_neg, neg_sub]
    have h6 := h1 r hr x hx
    rw [h5, mul_sub] at h6
    have h7 := mul_le_mul_of_nonneg_left (neg_abs_le B) hc0
    have h8 := Real.log_nonneg hr
    have h9 := mul_nonneg (by linarith : 0 ≤ 8 / c + 8 / c * |B| + K * m + C₁ + C₂) h8
    have h10 := mul_nonneg hB0 h8
    linarith

/-- **The slopes of the values** at the solutions for large perturbations whose field has zeros. -/
theorem exists_slope_le
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l) (hξ : Continuous ξ)
    {R c : ℝ} (hc : 0 < c) (hg : ∀ ε > 0, ∃ g : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ ∀ y,
      ‖-l y + fun i => frameDeriv e i g y‖ ≤ R ∧
        c * √(v y ⬝ᵥ v y) - ε ≤ (-l y + fun i => frameDeriv e i g y) ⬝ᵥ v y)
    (hvol : ∃ C, ∀ ε > 0, (frameVolume e).real {y | √(v y ⬝ᵥ v y) ≤ ε} ≤ C * ε ^ 2)
    {C₁ N : ℝ} (hC₁ : 0 ≤ C₁) (hN : 0 ≤ N) (c₀ : ℝ) :
    ∃ C₀, ∀ C ≥ C₀, ∀ r ≥ C₀, 1 ≤ r → ∀ x, IsPath he u v b r (fun _ => x) → ∀ p q : ℝ,
      |p| ≤ C₁ * (r ^ (23 / 24 : ℝ) * (∫ y, r * ‖spinorVector (direction he u y) (x.2 y) - v y‖
        ∂frameVolume e + 1)) → |q| ≤ N →
      let J (l : M → Fin 3 → ℝ) :=
        1 / 4 * ∫ y, l y ⬝ᵥ (starCurvature he u x.1 y - starCurvature he u 0 y) ∂frameVolume e
      let w t := (Real.pi * t)⁻¹ * (p - q - J ξ + t * J l) + c₀
      |w r| ≤ C * r ∧ |deriv w r| ≤ C * (max (w r) 0 + 1) / r ^ (49 / 48 : ℝ) := by
  obtain ⟨C₂, hC₂, h2⟩ := exists_curvature_bounds hdir hn hv hb hl hξ hc hg hvol
  have hc0 : 0 < 8 / c := by positivity
  obtain ⟨C, hC⟩ := exists_slope_le_of_bounds c₀ (b := 4 * (8 / c))
    (c := C₁ + 4 * C₂ + N) (mul_nonneg (by norm_num) hc0.le) (by linarith)
  refine ⟨C, fun C' hC' r hr hr1 x hx p q hp hq => ?_⟩
  intro J
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  obtain ⟨h4, h5, h6, h7⟩ := h2 r hr1 x hx _ rfl
  set E := ∫ y, r * ‖spinorVector (direction he u y) (x.2 y) - v y‖ ∂frameVolume e
  have hE : 0 ≤ E := integral_nonneg fun y => by positivity
  refine hC C' hC' r hr hr1 E (J l) _ hE ?_ ?_ ?_ ?_
  · have h8 := mul_nonneg (by linarith : 0 ≤ C₁ + 3 * C₂ + N) hr0.le
    linarith
  · have h8 := mul_nonneg (by linarith : 0 ≤ C₁ + 3 * C₂ + N)
      (add_nonneg hE zero_le_one : 0 ≤ E + 1)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith [abs_nonneg (∫ y, l y ⬝ᵥ (starCurvature he u x.1 y - starCurvature he u 0 y)
      ∂frameVolume e)]
  · have h8 : 1 ≤ r ^ (23 / 24 : ℝ) := Real.one_le_rpow hr1 (by norm_num)
    have h9 : E + 1 ≤ r ^ (23 / 24 : ℝ) * (E + 1) := le_mul_of_one_le_left
        (add_nonneg hE zero_le_one) h8
    have h10 := mul_le_mul_of_nonneg_left h9 (by linarith : 0 ≤ C₂)
    have h11 := mul_le_mul_of_nonneg_left (h9.trans' (le_add_of_nonneg_left hE : 1 ≤ E + 1)) hN
    refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
    rw [abs_mul (1 / 4), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith [abs_nonneg (∫ y, ξ y ⬝ᵥ (starCurvature he u x.1 y - starCurvature he u 0 y)
      ∂frameVolume e)]
  · have h8 := mul_nonneg (by linarith : 0 ≤ C₁ + 3 * C₂ + N)
      (by linarith [Real.log_nonneg hr1] : 0 ≤ Real.log r + 1)
    simp only [J]
    linarith

end SeibergWitten.FlowAsymptotics

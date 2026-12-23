/-
The slowness of the straight rectangle at the four vertices.
-/
import Canon.Lemmas.Published5.StraightRectangle.Slowness

/-!
# The slowness at the vertices

At the two ends of the strip the slowness grows like `exp (π |t| / 2)`; at the two marked points it
vanishes like `exp (π τ / 2)` in the time `τ → -∞` of their own coordinates.

## Main results

* `Published5.StraightRectangle.exists_endLimit_slowness`: the limits at the two ends of the strip.
* `Published5.StraightRectangle.exists_endLimit_slowness_corner`: those at the marked points.
-/

open scoped ContDiff Real Topology
open Set Complex FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FarFloer.ContactIndependence FarFloer.Signs

noncomputable section

namespace Published5.StraightRectangle

variable {h k : ℝ}

/-- Deep in the ends at the marked points their coordinates are those of points of the strip without
the marked points. -/
theorem exists_corner_mem (hh : 0 < h) (hk : k = 0 ∨ k = h) : ∃ T : ℝ, 1 ≤ T ∧ ∀ q ∈ strip,
    T ≤ -q.2 → q.2 < 0 ∧ cornerPoint q + (0, k) ∈ strip \ {(0, 0), (0, h)} := by
  obtain ⟨T, hT⟩ := endLimit_cornerPoint.exists_norm_sub_le (half_pos hh)
  refine ⟨max T 1, le_max_right _ _, fun q hq ht => ?_⟩
  have hq0 : q.2 < 0 := by linarith [le_max_right T 1]
  have hn := hT q hq (by simpa using (le_max_left T 1).trans ht)
  rw [sub_zero] at hn
  have hlt := (norm_snd_le _).trans hn
  rw [Real.norm_eq_abs] at hlt
  obtain ⟨hm, h0⟩ := (cornerPoint_mem hq hq0).1
  refine ⟨hq0, ⟨by simpa using hm.1, mem_univ _⟩, fun e => h0 ?_⟩
  have e1 : (cornerPoint q).1 = 0 := by rcases e with e | e <;> simpa using congrArg Prod.fst e
  have e2 : (cornerPoint q).2 + k = 0 ∨ (cornerPoint q).2 + k = h := by
    rcases e with e | e
    · exact Or.inl (by simpa using congrArg Prod.snd e)
    · exact Or.inr (by simpa using congrArg Prod.snd e)
  have := abs_le.1 hlt
  exact Prod.ext e1 (by rcases hk with rfl | rfl <;> rcases e2 with e2 | e2 <;> simp <;> linarith)

/-- The function `b e^{i λ s}`. -/
theorem contDiff_phase (b : ℂ) (μ : ℝ) :
    ContDiff ℝ ∞ fun s : ℝ => b * cexp (μ * s * I) :=
  contDiff_const.mul ((contDiff_const.mul ofRealCLM.contDiff).mul contDiff_const).cexp

/-- A continuous function whose square tends to `c e^{i μ s}` has a limit without zeros. -/
theorem exists_endLimit_of_sq {K : ℝ × ℝ → ℂ} {σ : ℤˣ} {T₀ : ℝ} {c : ℂ} {μ : ℝ}
    (hK : ContinuousOn K {p | p ∈ strip ∧ T₀ ≤ ((σ : ℤ) : ℝ) * p.2}) (hc : c ≠ 0)
    (h : EndLimit (fun p => K p ^ 2) (fun s => c * cexp (μ * s * I)) σ) :
    ∃ l : ℝ → ℂ, ContDiff ℝ ∞ l ∧ (∀ s, l s ≠ 0) ∧ EndLimit K l σ := by
  obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
  have hb : b ≠ 0 := fun h0 => hc (by simp [h0])
  have h0 : ∀ s : ℝ, b * cexp ((μ / 2 : ℝ) * s * I) ≠ 0 := fun s =>
    mul_ne_zero hb (Complex.exp_ne_zero _)
  rcases endLimit_of_sq hK (contDiff_phase b (μ / 2)) h0 (h.congr_limit fun s _ => by
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast
    ring_nf) with h | h
  · exact ⟨_, contDiff_phase b (μ / 2), h0, h⟩
  · exact ⟨_, (contDiff_phase b (μ / 2)).neg, fun s => neg_ne_zero.2 (h0 s), h⟩

/-- A phase times a smooth function of a quantity that tends to zero. -/
theorem endLimit_phase_mul {u : ℝ × ℝ → ℂ} {σ : ℤˣ} (hu : EndLimit u (fun _ => 0) σ) {R : ℂ → ℂ}
    (hR : ContDiffOn ℝ ∞ R (Metric.ball 0 1)) (μ : ℝ) :
    EndLimit (fun p => cexp (μ * p.1 * I) * R (u p)) (fun s => R 0 * cexp (μ * s * I)) σ := by
  refine (hu.comp (isOpen_univ.prod (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)))
    (Φ := fun a => 1 * cexp (μ * a.1 * I) * R a.2) (((contDiff_phase 1 μ).comp
      contDiff_fst).contDiffOn.mul (hR.comp contDiffOn_snd fun a ha => ha.2.2))
    fun _ _ => ⟨mem_univ _, Metric.mem_ball_self one_pos⟩).congr (T₀ := 0) (fun p _ _ => ?_)
    |>.congr_limit fun s _ => ?_
  · rw [one_mul]
  · simp only [one_mul]
    ring

/-- **The ends of the strip.** -/
theorem exists_endLimit_slowness (h : ℝ) (σ : ℤˣ) : ∃ l : ℝ → ℂ, ContDiff ℝ ∞ l ∧
    (∀ s, l s ≠ 0) ∧
    EndLimit (fun p => (Real.exp (-(π / 2 * (((σ : ℤ) : ℝ) * p.2))) : ℂ) * slowness h (pt p)) l
      σ := by
  set a : ℂ := (Real.exp (π * h / 2) : ℂ) with ha
  have ha0 : a ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have hmem : ∀ p ∈ strip, |h| + 1 ≤ ((σ : ℤ) : ℝ) * p.2 → p ∈ strip \ {(0, 0), (0, h)} := by
    refine fun p hp ht => ⟨hp, fun e => ?_⟩
    rw [mem_insert_iff, mem_singleton_iff] at e
    have := neg_abs_le h
    have := le_abs_self h
    rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases e with e | e <;>
      simp [e] at ht <;> linarith
  have hc : ContinuousOn (fun p => (Real.exp (-(π / 2 * (((σ : ℤ) : ℝ) * p.2))) : ℂ) *
      slowness h (pt p)) {p | p ∈ strip ∧ |h| + 1 ≤ ((σ : ℤ) : ℝ) * p.2} := fun p hp =>
    (Continuous.continuousWithinAt (by fun_prop)).mul
      ((analyticAt_slowness (hmem p hp.1 hp.2)).continuousAt.comp
        equivRealProdCLM.symm.continuous.continuousAt).continuousWithinAt
  have hw0 : ∀ p, halfPlanePoint p ≠ 0 := fun p => Complex.exp_ne_zero _
  rcases Int.units_eq_one_or σ with rfl | rfl
  · refine exists_endLimit_of_sq hc (c := -(a⁻¹ / 4)) (μ := -π)
      (neg_ne_zero.2 (div_ne_zero (inv_ne_zero ha0) (by norm_num))) ?_
    refine ((endLimit_phase_mul endLimit_halfPlanePoint (R := fun x =>
      ((a + a⁻¹) * x - a * x ^ 2 - a⁻¹) / 4) (by fun_prop) (-π)).congr
        (T₀ := |h| + 1) fun p hp ht => ?_).congr_limit fun s _ => by simp; ring
    have e : ((Real.exp (-(π / 2 * ((((1 : ℤˣ) : ℤ) : ℝ) * p.2))) : ℂ)) ^ 2 =
        cexp ((-π : ℝ) * p.1 * I) * halfPlanePoint p := by
      rw [halfPlanePoint, ofReal_exp, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      simp
      linear_combination (-(π * p.2 : ℂ)) * I_sq
    rw [mul_pow, slowness_sq (hmem p hp ht), e, ← ha]
    have := hw0 p
    field_simp
    ring
  · refine exists_endLimit_of_sq hc (c := -(a / 4)) (μ := π)
      (neg_ne_zero.2 (div_ne_zero ha0 (by norm_num))) ?_
    refine ((endLimit_phase_mul endLimit_inv_halfPlanePoint (R := fun x =>
      ((a + a⁻¹) * x - a⁻¹ * x ^ 2 - a) / 4) (by fun_prop) π).congr
        (T₀ := |h| + 1) fun p hp ht => ?_).congr_limit fun s _ => by simp; ring
    have e : ((Real.exp (-(π / 2 * ((((-1 : ℤˣ) : ℤ) : ℝ) * p.2))) : ℂ)) ^ 2 =
        cexp ((π : ℝ) * p.1 * I) * (halfPlanePoint p)⁻¹ := by
      rw [halfPlanePoint, ofReal_exp, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
      congr 1
      push_cast
      simp
      linear_combination (π * p.2 : ℂ) * I_sq
    rw [mul_pow, slowness_sq (hmem p hp ht), e, ← ha]
    have := hw0 p
    field_simp
    ring

/-- In the coordinates of a marked point the square of the slowness is a rational function of the
exponential. -/
theorem exists_slowness_corner_sq (hk : k = 0 ∨ k = h) {a : ℂ}
    (ha : a = Real.exp (π * h / 2)) : ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ q : ℝ × ℝ, q.2 < 0 →
      cornerPoint q + (0, k) ∈ strip \ {(0, 0), (0, h)} →
      slowness h (pt (cornerPoint q + (0, k))) ^ 2 = (halfPlanePoint q)⁻¹ *
        ((ε * (a - a⁻¹) - (a + a⁻¹) * (halfPlanePoint q)⁻¹) *
          (2 * (1 - (halfPlanePoint q)⁻¹ ^ 2))⁻¹) := by
  have ha0 : a ≠ 0 := by rw [ha]; exact ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have hne : ∀ q : ℝ × ℝ, q.2 < 0 → halfPlanePoint q ≠ 0 ∧ halfPlanePoint q - 1 ≠ 0 ∧
      halfPlanePoint q + 1 ≠ 0 ∧ halfPlanePoint q ^ 2 - 1 ≠ 0 := fun q hq =>
    ⟨Complex.exp_ne_zero _, sub_one_ne_zero hq, add_one_ne_zero hq, fun h0 =>
      mul_ne_zero (sub_one_ne_zero hq) (add_one_ne_zero hq) (by linear_combination h0)⟩
  rcases hk with rfl | rfl
  · refine ⟨1, one_pow 2, fun q hq hm => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hne q hq
    rw [slowness_sq hm, ← ha, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, add_zero,
      halfPlanePoint_cornerPoint hq]
    field_simp
    ring
  · refine ⟨-1, by norm_num, fun q hq hm => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hne q hq
    have e : halfPlanePoint (cornerPoint q + (0, k)) =
        halfPlanePoint (cornerPoint q) * (a ^ 2)⁻¹ := by
      rw [ha, ← ofReal_pow, ← Real.exp_nat_mul, ofReal_exp, ← Complex.exp_neg, halfPlanePoint,
        halfPlanePoint, ← Complex.exp_add]
      congr 1
      push_cast [Prod.fst_add, Prod.snd_add]
      linear_combination (π * k : ℂ) * I_sq
    rw [slowness_sq hm, ← ha, e, halfPlanePoint_cornerPoint hq]
    field_simp
    ring

/-- **The marked points.** -/
theorem exists_endLimit_slowness_corner (hh : 0 < h) (hk : k = 0 ∨ k = h) : ∃ l : ℝ → ℂ,
    ContDiff ℝ ∞ l ∧ (∀ s, l s ≠ 0) ∧ EndLimit (fun q => (Real.exp (-(π / 2 * q.2)) : ℂ) *
      slowness h (pt (cornerPoint q + (0, k)))) l (-1) := by
  set a : ℂ := (Real.exp (π * h / 2) : ℂ) with ha
  have ha1 : a - a⁻¹ ≠ 0 := fun h0 => by
    have ha0 : a ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
    have h1 : a ^ 2 = 1 := by
      field_simp at h0
      linear_combination h0
    rw [ha, ← ofReal_pow, ← Real.exp_nat_mul, ofReal_eq_one, Real.exp_eq_one_iff,
      Nat.cast_ofNat, mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h1
    exact (mul_pos Real.pi_pos hh).ne' h1
  obtain ⟨T, hT1, hT⟩ := exists_corner_mem hh hk
  obtain ⟨ε, hε, hsq⟩ := exists_slowness_corner_sq hk ha
  have hc : ContinuousOn (fun q => (Real.exp (-(π / 2 * q.2)) : ℂ) *
      slowness h (pt (cornerPoint q + (0, k)))) {q | q ∈ strip ∧ T ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * q.2} :=
    fun q hq => by
      obtain ⟨h1, h2⟩ := hT q hq.1 (by simpa using hq.2)
      have h3 : ContinuousAt (fun q => cornerPoint q + ((0 : ℝ), k)) q :=
        (contDiffOn_cornerPoint.contDiffAt ((isOpen_Iio.preimage continuous_snd).mem_nhds
          h1)).continuousAt.add continuousAt_const
      have h4 : ContinuousAt (fun p => slowness h (pt p)) (cornerPoint q + (0, k)) :=
        (analyticAt_slowness h2).continuousAt.comp equivRealProdCLM.symm.continuous.continuousAt
      exact (Continuous.continuousWithinAt (by fun_prop)).mul
        (ContinuousAt.comp (f := fun q => cornerPoint q + ((0 : ℝ), k)) h4 h3).continuousWithinAt
  have hR : ContDiffOn ℝ ∞ (fun x : ℂ => (ε * (a - a⁻¹) - (a + a⁻¹) * x) * (2 * (1 - x ^ 2))⁻¹)
      (Metric.ball 0 1) := by
    refine ContDiffOn.mul (by fun_prop) (ContDiffOn.inv (by fun_prop) fun x hx => ?_)
    refine mul_ne_zero two_ne_zero fun h0 => ?_
    have h1 : ‖x ^ 2‖ = 1 := by rw [show x ^ 2 = 1 from (sub_eq_zero.1 h0).symm, norm_one]
    rw [norm_pow] at h1
    rw [mem_ball_zero_iff] at hx
    nlinarith [norm_nonneg x]
  refine exists_endLimit_of_sq hc (c := ε * (a - a⁻¹) / 2) (μ := -π)
    (div_ne_zero (mul_ne_zero (fun h0 => by simp [h0] at hε) ha1) two_ne_zero) ?_
  refine ((endLimit_phase_mul endLimit_inv_halfPlanePoint hR (-π)).congr (T₀ := T)
    fun q hq ht => ?_).congr_limit fun s _ => by simp; ring
  obtain ⟨h1, h2⟩ := hT q hq (by simpa using ht)
  have e : ((Real.exp (-(π / 2 * q.2)) : ℂ)) ^ 2 =
      cexp ((-π : ℝ) * q.1 * I) * halfPlanePoint q := by
    rw [halfPlanePoint, ofReal_exp, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (-(π * q.2 : ℂ)) * I_sq
  have hw0 : halfPlanePoint q ≠ 0 := Complex.exp_ne_zero _
  rw [mul_pow, hsq q h1 h2, e, mul_assoc, mul_inv_cancel_left₀ hw0]

/-- At the ends of the strip the velocity tends to zero. -/
theorem endLimit_velocity (h : ℝ) (σ : ℤˣ) :
    EndLimit (fun p => (slowness h (pt p))⁻¹) (fun _ => 0) σ := by
  obtain ⟨l, -, hl0, hK⟩ := exists_endLimit_slowness h σ
  refine (endLimit_mul_zero (endLimit_inv hK hl0) (endLimit_exp Real.pi_div_two_pos σ)).congr
    (T₀ := 0) fun p _ _ => ?_
  have : (Real.exp (-(π / 2 * (((σ : ℤ) : ℝ) * p.2))) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.exp_pos _).ne'
  rw [mul_inv, mul_assoc, mul_comm, mul_assoc, mul_inv_cancel₀ this, mul_one]

/-- The functions that appear in the coordinates of a marked point. -/
theorem contDiffOn_inv_one_sub_sq :
    ContDiffOn ℝ ∞ (fun x : ℂ => 2 * (1 - x ^ 2)⁻¹) (Metric.ball 0 1) := by
  refine contDiffOn_const.mul (ContDiffOn.inv (by fun_prop) fun x hx h0 => ?_)
  have h1 : ‖x ^ 2‖ = 1 := by rw [show x ^ 2 = 1 from (sub_eq_zero.1 h0).symm, norm_one]
  rw [norm_pow] at h1
  rw [mem_ball_zero_iff] at hx
  nlinarith [norm_nonneg x]

/-- The derivative of the change of coordinates at a marked point vanishes like `exp (π τ)`. -/
theorem endLimit_cornerDerivative : EndLimit (fun q => (Real.exp (-(π * q.2)) : ℂ) *
    cornerDerivative q) (fun s => 2 * cexp (-π * s * I)) (-1) := by
  refine ((endLimit_phase_mul endLimit_inv_halfPlanePoint contDiffOn_inv_one_sub_sq (-π)).congr
    (T₀ := 1) fun q hq ht => ?_).congr_limit fun s _ => by simp
  have hq0 : q.2 < 0 := by simp at ht; linarith
  have hw0 : halfPlanePoint q ≠ 0 := Complex.exp_ne_zero _
  have hw1 : halfPlanePoint q ^ 2 - 1 ≠ 0 := fun h0 =>
    mul_ne_zero (sub_one_ne_zero hq0) (add_one_ne_zero hq0) (by linear_combination h0)
  have e : (Real.exp (-(π * q.2)) : ℂ) = cexp ((-π : ℝ) * q.1 * I) * halfPlanePoint q := by
    rw [halfPlanePoint, ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (-(π * q.2 : ℂ)) * I_sq
  rw [e, cornerDerivative, mul_assoc]
  congr 1
  field_simp

/-- The slowness tends to zero at the marked points. -/
theorem endLimit_slowness_corner {h k : ℝ} (hh : 0 < h) (hk : k = 0 ∨ k = h) :
    EndLimit (fun q => slowness h (pt (cornerPoint q + (0, k)))) (fun _ => 0) (-1) := by
  obtain ⟨l, -, -, hK⟩ := exists_endLimit_slowness_corner hh hk
  refine (endLimit_mul_zero hK (endLimit_exp Real.pi_div_two_pos (-1))).congr (T₀ := 0)
    fun q _ _ => ?_
  have e : (Real.exp (-(π / 2 * q.2)) : ℂ) *
      Real.exp (-(π / 2 * ((((-1 : ℤˣ) : ℤ) : ℝ) * q.2))) = 1 := by
    rw [← ofReal_mul, ← Real.exp_add]
    simp
  linear_combination (-slowness h (pt (cornerPoint q + (0, k)))) * e

/-- At the marked points the velocity in their coordinates tends to zero. -/
theorem endLimit_velocity_corner {h k : ℝ} (hh : 0 < h) (hk : k = 0 ∨ k = h) :
    EndLimit (fun q => (slowness h (pt (cornerPoint q + (0, k))))⁻¹ * cornerDerivative q)
      (fun _ => 0) (-1) := by
  obtain ⟨l, -, hl0, hK⟩ := exists_endLimit_slowness_corner hh hk
  refine (endLimit_mul_zero (endLimit_mul (endLimit_inv hK hl0) endLimit_cornerDerivative)
    (endLimit_exp Real.pi_div_two_pos (-1))).congr (T₀ := 0) fun q _ _ => ?_
  have e : (Real.exp (-(π / 2 * q.2)) : ℂ)⁻¹ * Real.exp (-(π * q.2)) *
      Real.exp (-(π / 2 * ((((-1 : ℤˣ) : ℤ) : ℝ) * q.2))) = 1 := by
    rw [← ofReal_inv, ← ofReal_mul, ← ofReal_mul, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add,
      ofReal_eq_one, Real.exp_eq_one_iff]
    simp
    ring
  rw [mul_inv]
  linear_combination (-((slowness h (pt (cornerPoint q + (0, k))))⁻¹ * cornerDerivative q)) * e

end Published5.StraightRectangle

end

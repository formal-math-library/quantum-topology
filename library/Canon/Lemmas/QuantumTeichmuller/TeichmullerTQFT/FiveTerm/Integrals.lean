/-
The two integrals of quantum dilogarithms behind the local five-term identity.
-/
import Canon.Lemmas.StateIntegral.BetaKappa
import Canon.Lemmas.StateIntegral.PhiProduct

/-!
# The two integrals behind the local five-term identity

The factors of the shaped five-term identity are values `Φ_b(r + ihs)`, `h = (b + b⁻¹) / 2`, with
`r` real and `|s| < 1`.  The beta integral and the balanced integral of three quantum dilogarithms
are written in these coordinates, for every `b > 0`, with their constants in
closed form.

## Main results

* `QuantumTeichmuller.phiAt_mul_neg`: the inversion formula in these coordinates.
* `QuantumTeichmuller.integral_phiAt_pair`: the beta integral.
* `QuantumTeichmuller.integral_phiAt_triple`: the balanced integral.
-/

open MeasureTheory Filter Topology Complex StateIntegral
open scoped Real

noncomputable section

namespace QuantumTeichmuller

variable {b : ℝ}

/-- The value `Φ_b(r + ihs)`. -/
def phiAt (b r s : ℝ) : ℂ :=
  faddeevPhi b (r + phiHalfWidth b * s * I)

/-- The point of `phiAt` is in the strip for `|s| < 1`. -/
theorem abs_im_phiAt_lt (hb : 0 < b) {r s : ℝ} (hs : |s| < 1) :
    |((r : ℂ) + phiHalfWidth b * s * I).im| < phiHalfWidth b := by
  have h := phiHalfWidth_pos hb
  simp only [add_im, ofReal_im, mul_im, mul_re, ofReal_re, I_re, I_im, mul_one, mul_zero,
    zero_mul, add_zero, sub_zero, zero_add]
  rw [abs_mul, abs_of_pos h]
  exact mul_lt_of_lt_one_right h hs

/-- The values in the strip do not vanish. -/
theorem phiAt_ne_zero (hb : 0 < b) {r s : ℝ} (hs : |s| < 1) : phiAt b r s ≠ 0 :=
  faddeevPhi_ne_zero' hb (abs_im_phiAt_lt hb (r := r) hs)

/-- Conjugation inverts and reflects. -/
theorem conj_phiAt (hb : 0 < b) {r s : ℝ} (hs : |s| < 1) :
    starRingEnd ℂ (phiAt b r s) = (phiAt b r (-s))⁻¹ := by
  rw [phiAt, AndersenKashaev.conj_faddeevPhi hb
    (by simpa [phiHalfWidth] using abs_im_phiAt_lt hb (r := r) hs), phiAt]
  simp [map_add, map_mul, conj_ofReal]

/-- The inversion formula. -/
theorem phiAt_mul_neg (hb : 0 < b) {r s : ℝ} (hs : |s| < 1) :
    phiAt b r s * phiAt b (-r) (-s) = faddeevPhi b 0 ^ 2 *
      exp (π * I * r ^ 2 - 2 * π * phiHalfWidth b * r * s -
        π * I * phiHalfWidth b ^ 2 * s ^ 2) := by
  rw [phiAt, phiAt, show ((-r : ℝ) : ℂ) + phiHalfWidth b * (-s : ℝ) * I =
    -((r : ℂ) + phiHalfWidth b * s * I) by push_cast; ring,
    faddeevPhi_mul_neg' hb (by simpa [phiHalfWidth] using abs_im_phiAt_lt hb (r := r) hs)]
  congr 2
  ring_nf
  simp [I_sq, mul_assoc]
  ring

/-- The argument of `κ`. -/
def betaPhase (b : ℝ) : ℝ :=
  -(π * ((2 * phiHalfWidth b) ^ 2 + 1) / 12)

/-- The argument of the constant of the inversion formula. -/
def inversionPhase (b : ℝ) : ℝ :=
  π * ((2 * phiHalfWidth b) ^ 2 - 2) / 12

/-- The constant of the inversion formula. -/
theorem phi_zero_sq (hb : 0 < b) : faddeevPhi b 0 ^ 2 = exp (I * (inversionPhase b : ℝ)) := by
  have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  rw [faddeevPhi_zero hb, ← exp_nat_mul, inversionPhase, phiHalfWidth]
  congr 1
  push_cast
  field_simp
  ring

/-- The constant of the beta integral for `b ≤ 1`. -/
theorem betaKappa_eq_betaPhase (hb : 0 < b) (hb1 : b ≤ 1) :
    betaKappa b = exp (I * (betaPhase b : ℝ)) := by
  have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  rw [betaKappa_eq hb hb1, betaPhase, phiHalfWidth]
  congr 1
  push_cast
  field_simp
  ring

/-- Inverting `b` does not change the values in the strip. -/
theorem phiAt_inv (hb : 0 < b) {r s : ℝ} (hs : |s| < 1) : phiAt b⁻¹ r s = phiAt b r s := by
  have hh : phiHalfWidth b⁻¹ = phiHalfWidth b := by
    simp only [phiHalfWidth, inv_inv, add_comm]
  rw [phiAt, hh, faddeevPhi_inv_strip hb (abs_im_phiAt_lt hb (r := r) hs), phiAt]

/-- The beta integral for `b ≤ 1`, at every admissible difference of the heights. -/
theorem betaIntegral_eq_of_le_one (hb : 0 < b) (hb1 : b ≤ 1) {a c w : ℂ}
    (ha : |a.im| < phiHalfWidth b) (hc : |c.im| < phiHalfWidth b) (hw : w.im < 0)
    (hw' : -(a.im - c.im) < w.im) : betaIntegral b a c w = betaValue b a c w := by
  set h := phiHalfWidth b with hh
  obtain ⟨ha1, ha2⟩ := abs_lt.1 ha
  obtain ⟨hc1, hc2⟩ := abs_lt.1 hc
  by_cases hd : b < a.im - c.im ∨ a.im - c.im < b⁻¹
  · exact betaIntegral_eq hb hd ha hc hw hw'
  push Not at hd
  set e := h + c.im
  have he : 0 < e := by linarith
  set Y := max (max |a.im| |c.im|) (max (|c.im - e / 2|) |c.im|) with hY
  have hYlt : Y < h := max_lt (max_lt ha hc)
    (max_lt (by rw [abs_lt]; constructor <;> linarith) hc)
  obtain ⟨K, hK0, hK⟩ := exists_bound_phiRatio hb hYlt (max |a.re| |c.re|)
  have hcim : ∀ δ : ℝ, (c - δ * I).im = c.im - δ := fun δ => by simp
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ < e / 2 :=
    (eventually_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos he)))
  have hcY : ∀ δ : ℝ, 0 ≤ δ → δ ≤ e / 2 → |(c - δ * I).im| ≤ Y := fun δ h0 h1 => by
    rw [hcim, hY]
    refine (abs_le.2 ⟨?_, ?_⟩).trans (le_max_right _ _) <;>
      [skip; exact (by linarith [le_abs_self c.im] : c.im - δ ≤ |c.im|).trans (le_max_right _ _)]
    linarith [neg_abs_le (c.im - e / 2), le_max_left |c.im - e / 2| |c.im|]
  set m := min (-w.im) (a.im - c.im + w.im)
  have hm : 0 < m := lt_min (neg_pos.2 hw) (by linarith)
  have cΦ : ∀ z : ℂ, |z.im| < h → ContinuousAt (faddeevPhi b) z := fun z hz =>
    (differentiableAt_faddeevPhi' hb hz).continuousAt
  have T1 : Tendsto (fun δ : ℝ => betaIntegral b a (c - δ * I) w) (𝓝[>] 0)
      (𝓝 (betaIntegral b a c w)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ => K * Real.exp (-(2 * π * m) * |t|)) ?_ ?_
      ((integrable_exp_neg_mul_abs (by positivity)).const_mul K) ?_
    · filter_upwards [hev] with δ hδ
      refine (integrable_betaIntegrand hb ha ?_ hw ?_).1
      · exact (hcY δ hδ.1.le hδ.2.le).trans_lt hYlt
      · rw [hcim]; linarith
    · filter_upwards [hev] with δ hδ
      refine Eventually.of_forall fun t => ?_
      have hr := hK t a (c - δ * I) (le_max_of_le_left (le_max_left _ _))
        (hcY δ hδ.1.le hδ.2.le) (le_max_left _ _) (by simp)
      rw [hcim] at hr
      rw [betaIntegrand, norm_mul, norm_exp_two_pi_I_mul]
      refine (mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0.le
      simp only [ofReal_re, ofReal_im, mul_zero, zero_add]
      have hp : 0 ≤ max t 0 * δ := mul_nonneg (le_max_right _ _) hδ.1.le
      rcases le_total t 0 with ht | ht
      · rw [max_eq_right ht, abs_of_nonpos ht]
        nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_right (min_le_left (-w.im)
          (a.im - c.im + w.im)) (neg_nonneg.2 ht)]
      · rw [max_eq_left ht, abs_of_nonneg ht]
        nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_right (min_le_right (-w.im)
          (a.im - c.im + w.im)) ht, mul_nonneg ht hδ.1.le]
    · refine Eventually.of_forall fun t => ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have : ContinuousAt (fun δ : ℝ => betaIntegrand b a (c - δ * I) w t) 0 := by
        refine ContinuousAt.mul (ContinuousAt.div continuousAt_const ?_ ?_) continuousAt_const
        · exact ContinuousAt.comp (g := faddeevPhi b) (cΦ _ (by simpa using hc)) (by fun_prop)
        · exact faddeevPhi_ne_zero' hb (by simpa using hc)
      simpa using this.tendsto
  have T2 : Tendsto (fun δ : ℝ => betaValue b a (c - δ * I) w) (𝓝[>] 0)
      (𝓝 (betaValue b a c w)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have : ContinuousAt (fun δ : ℝ => betaValue b a (c - δ * I) w) 0 := by
      refine ContinuousAt.div (continuousAt_const.mul
        (ContinuousAt.comp (g := faddeevPhi b) (cΦ _ ?_) (by fun_prop)))
        ((ContinuousAt.comp (g := faddeevPhi b) (cΦ _ ?_) (by fun_prop)).mul continuousAt_const)
        (mul_ne_zero (faddeevPhi_ne_zero' hb ?_) (faddeevPhi_ne_zero' hb ?_)) <;>
        (simp [← hh]; rw [abs_lt]; constructor <;> linarith)
    simpa using this.tendsto
  refine tendsto_nhds_unique (T1.congr' ?_) T2
  filter_upwards [hev] with δ hδ
  exact betaIntegral_eq hb (Or.inl (by rw [hcim]; linarith [(one_le_inv₀ hb).2 hb1])) ha
    ((hcY δ hδ.1.le hδ.2.le).trans_lt hYlt) hw (by rw [hcim]; linarith)

/-- The beta integral in the coordinates of `phiAt` for `b ≤ 1`. -/
theorem integral_phiAt_pair_of_le_one (hb : 0 < b) (hb1 : b ≤ 1) {A A' C x y ν : ℝ}
    (hA : 0 < A) (hA1 : A < 1) (hA' : 0 < A') (hA1' : A' < 1) (hC : 0 < C) (hC' : C < A + A') :
    let h : ℝ := phiHalfWidth b
    ∫ t : ℝ, phiAt b (t + x) A / phiAt b (t + y) (-A') *
        exp ((2 * π * I * ν + 2 * π * h * C) * t) =
      betaKappa b * exp (2 * π * I * h ^ 2 * C * (1 - A) - 2 * π * I * ν * x -
          2 * π * h * (ν * (1 - A) + C * x)) * phiAt b (y - x - ν) (1 - A - A' + C) /
        (phiAt b (y - x) (1 - A - A') * phiAt b (-ν) (C - 1)) := by
  intro h
  have hh : 0 < h := phiHalfWidth_pos hb
  set a : ℂ := x + h * A * I with ha
  set c : ℂ := y + h * (-A' : ℝ) * I with hc
  set w : ℂ := ν - h * C * I with hw
  have e : ∀ t : ℝ, phiAt b (t + x) A / phiAt b (t + y) (-A') *
      exp ((2 * π * I * ν + 2 * π * h * C) * t) = betaIntegrand b a c w t := fun t => by
    simp only [phiAt, betaIntegrand, ha, hc, hw, h]
    push_cast
    simp only [add_assoc]
    congr 2
    linear_combination (2 * π * phiHalfWidth b * C * t) * I_sq
  rw [integral_congr_ae (Eventually.of_forall e), ← betaIntegral,
    betaIntegral_eq_of_le_one hb hb1
      (by rw [ha]; exact abs_im_phiAt_lt hb (by rw [abs_lt]; constructor <;> linarith))
      (by rw [hc]; exact abs_im_phiAt_lt hb (by rw [abs_lt]; constructor <;> linarith))
      (by simp [hw]; positivity)
      (by simp [hw, ha, hc]; nlinarith)]
  have e1 : c - a + (h : ℂ) * I - w =
      ((y - x - ν : ℝ) : ℂ) + h * ((1 - A - A' + C : ℝ) : ℂ) * I := by
    simp only [ha, hc, hw]; push_cast; ring
  have e2 : c - a + (h : ℂ) * I = ((y - x : ℝ) : ℂ) + h * ((1 - A - A' : ℝ) : ℂ) * I := by
    simp only [ha, hc]; push_cast; ring
  have e3 : -w - (h : ℂ) * I = ((-ν : ℝ) : ℂ) + h * ((C - 1 : ℝ) : ℂ) * I := by
    simp only [hw]; push_cast; ring
  simp only [betaValue, phiAt, ← show h = phiHalfWidth b from rfl]
  rw [e1, e2, e3]
  congr 4
  simp only [ha, hw]
  linear_combination (2 * π * h ^ 2 * C * (A - 1) * I -
    2 * π * h * (ν * (A - 1) - C * x)) * I_sq

/-- **The beta integral** in the coordinates of `phiAt`. -/
theorem integral_phiAt_pair (hb : 0 < b) {A A' C x y ν : ℝ}
    (h1 : 0 < A) (h2 : A < 1) (h3 : 0 < A') (h4 : A' < 1) (h5 : 0 < C) (h6 : C < A + A') :
    let h : ℝ := phiHalfWidth b
    ∫ t : ℝ, phiAt b (t + x) A / phiAt b (t + y) (-A') *
        exp ((2 * π * I * ν + 2 * π * h * C) * t) =
      exp (I * (betaPhase b : ℝ)) * exp (2 * π * I * h ^ 2 * C * (1 - A) - 2 * π * I * ν * x -
          2 * π * h * (ν * (1 - A) + C * x)) * phiAt b (y - x - ν) (1 - A - A' + C) /
        (phiAt b (y - x) (1 - A - A') * phiAt b (-ν) (C - 1)) := by
  rcases le_total b 1 with hb1 | hb1
  · rw [← betaKappa_eq_betaPhase hb hb1]
    exact integral_phiAt_pair_of_le_one hb hb1 h1 h2 h3 h4 h5 h6
  have hb' : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb1
  have hh : phiHalfWidth b⁻¹ = phiHalfWidth b := by
    simp only [phiHalfWidth, inv_inv, add_comm]
  have k := integral_phiAt_pair_of_le_one (inv_pos.2 hb) hb' h1 h2 h3 h4 h5 h6
    (x := x) (y := y) (ν := ν)
  rw [betaKappa_eq_betaPhase (inv_pos.2 hb) hb', betaPhase, hh, ← betaPhase] at k
  simp only at k
  have i1 : |A| < 1 := by rw [abs_lt]; constructor <;> linarith
  have i2 : |-A'| < 1 := by rw [abs_lt]; constructor <;> linarith
  have i3 : |1 - A - A' + C| < 1 := by rw [abs_lt]; constructor <;> linarith
  have i4 : |1 - A - A'| < 1 := by rw [abs_lt]; constructor <;> linarith
  have i5 : |C - 1| < 1 := by rw [abs_lt]; constructor <;> linarith
  simpa only [phiAt_inv hb i1, phiAt_inv hb i2, phiAt_inv hb i3, phiAt_inv hb i4,
    phiAt_inv hb i5] using k

/-- The balanced integral in the coordinates of `phiAt` for `b ≤ 1`. -/
theorem integral_phiAt_triple_of_le_one (hb : 0 < b) (hb1 : b ≤ 1) {A₁ A₂ A₃ x₁ x₂ y : ℝ}
    (hA₁ : A₁ < 1) (hA₂ : A₂ < 1) (hA₃ : A₃ < 1) (hsum : 2 < A₁ + A₂ + A₃) :
    let h : ℝ := phiHalfWidth b
    ∫ s : ℝ, phiAt b (s + x₁) A₁ * phiAt b (s + x₂) A₂ / phiAt b (s + y) (-A₃) *
        exp (4 * π * h * s) =
      betaKappa b ^ 2 * starRingEnd ℂ (betaKappa b) * faddeevPhi b 0 ^ 2 *
        exp (π * I * (x₂ - x₁) ^ 2 - 2 * π * h * (x₂ - x₁) * (A₂ - A₁) -
          2 * π * h * (x₁ + x₂) +
          π * I * h ^ 2 * (3 - 2 * A₁ - 2 * A₂ - (A₂ - A₁) ^ 2)) /
        (phiAt b (y - x₁) (1 - A₃ - A₁) * phiAt b (y - x₂) (1 - A₃ - A₂)) := by
  intro h
  have hh : 0 < h := phiHalfWidth_pos hb
  set a₁ : ℂ := x₁ + h * A₁ * I with ha₁
  set a₂ : ℂ := x₂ + h * A₂ * I with ha₂
  set c : ℂ := y + h * (-A₃ : ℝ) * I with hc
  have e : ∀ s : ℝ, phiAt b (s + x₁) A₁ * phiAt b (s + x₂) A₂ / phiAt b (s + y) (-A₃) *
      exp (4 * π * h * s) = faddeevPhi b (s + a₁) * faddeevPhi b (s + a₂) /
        faddeevPhi b (s + c) * exp (4 * π * h * s) := fun s => by
    simp only [phiAt, ha₁, ha₂, hc, h]
    push_cast
    simp only [add_assoc]
  rw [integral_congr_ae (Eventually.of_forall e), integral_balanced hb hb1
      (by rw [ha₁]; exact abs_im_phiAt_lt hb (by rw [abs_lt]; constructor <;> linarith))
      (by rw [ha₂]; exact abs_im_phiAt_lt hb (by rw [abs_lt]; constructor <;> linarith))
      (by rw [hc]; exact abs_im_phiAt_lt hb (by rw [abs_lt]; constructor <;> linarith))
      (by simp [ha₁, ha₂, hc]; nlinarith)]
  have e1 : c - a₁ + (h : ℂ) * I =
      ((y - x₁ : ℝ) : ℂ) + h * ((1 - A₃ - A₁ : ℝ) : ℂ) * I := by
    simp only [ha₁, hc]; push_cast; ring
  have e2 : c - a₂ + (h : ℂ) * I =
      ((y - x₂ : ℝ) : ℂ) + h * ((1 - A₃ - A₂ : ℝ) : ℂ) * I := by
    simp only [ha₂, hc]; push_cast; ring
  simp only [phiAt, ← show h = phiHalfWidth b from rfl]
  rw [e1, e2]
  congr 3
  simp only [hc]
  push_cast
  linear_combination (π * h ^ 2 * (A₂ - A₁) ^ 2 * I +
    2 * π * h * ((x₂ : ℂ) - x₁) * (A₂ - A₁) + π * h ^ 2 * I * (-4 + 2 * A₁ + 2 * A₂) +
    2 * π * h * (x₁ + x₂)) * I_sq

/-- **The balanced integral** in the coordinates of `phiAt`. -/
theorem integral_phiAt_triple (hb : 0 < b) {A₁ A₂ A₃ x₁ x₂ y : ℝ}
    (h1 : A₁ < 1) (h2 : A₂ < 1) (h3 : A₃ < 1) (h4 : 2 < A₁ + A₂ + A₃) :
    let h : ℝ := phiHalfWidth b
    ∫ s : ℝ, phiAt b (s + x₁) A₁ * phiAt b (s + x₂) A₂ / phiAt b (s + y) (-A₃) *
        exp (4 * π * h * s) =
      exp (I * (-(π / 4) : ℝ)) * exp (π * I * (x₂ - x₁) ^ 2 -
          2 * π * h * (x₂ - x₁) * (A₂ - A₁) - 2 * π * h * (x₁ + x₂) +
          π * I * h ^ 2 * (3 - 2 * A₁ - 2 * A₂ - (A₂ - A₁) ^ 2)) /
        (phiAt b (y - x₁) (1 - A₃ - A₁) * phiAt b (y - x₂) (1 - A₃ - A₂)) := by
  have unit : ∀ {d : ℝ}, 0 < d → d ≤ 1 →
      betaKappa d ^ 2 * starRingEnd ℂ (betaKappa d) * faddeevPhi d 0 ^ 2 =
        exp (I * (-(π / 4) : ℝ)) := fun h h' => by
    rw [betaKappa_eq_betaPhase h h', phi_zero_sq h, ← exp_conj, ← exp_nat_mul]
    simp only [map_mul, conj_I, conj_ofReal, ← exp_add, betaPhase, inversionPhase]
    congr 1
    push_cast
    ring
  rcases le_total b 1 with hb1 | hb1
  · rw [← unit hb hb1]
    exact integral_phiAt_triple_of_le_one hb hb1 h1 h2 h3 h4
  have hb' : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb1
  have hh : phiHalfWidth b⁻¹ = phiHalfWidth b := by
    simp only [phiHalfWidth, inv_inv, add_comm]
  have k := integral_phiAt_triple_of_le_one (inv_pos.2 hb) hb' h1 h2 h3 h4
    (x₁ := x₁) (x₂ := x₂) (y := y)
  rw [unit (inv_pos.2 hb) hb'] at k
  simp only [hh] at k
  have i1 : |A₁| < 1 := by rw [abs_lt]; constructor <;> linarith
  have i2 : |A₂| < 1 := by rw [abs_lt]; constructor <;> linarith
  have i3 : |-A₃| < 1 := by rw [abs_lt]; constructor <;> linarith
  have i4 : |1 - A₃ - A₁| < 1 := by rw [abs_lt]; constructor <;> linarith
  have i5 : |1 - A₃ - A₂| < 1 := by rw [abs_lt]; constructor <;> linarith
  simpa only [phiAt_inv hb i1, phiAt_inv hb i2, phiAt_inv hb i3, phiAt_inv hb i4,
    phiAt_inv hb i5] using k

end QuantumTeichmuller

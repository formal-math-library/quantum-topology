/-
The Gauss integral of two straight segments.
-/
import Canon.Lemmas.Analysis.GaussLinking
import Canon.Lemmas.Analysis.GaussLinking.KernelBound
import Canon.Lemmas.Analysis.GaussLinking.Symmetry

/-!
# The Gauss integral of two segments

Two segments are seen from one another under a solid angle of at most half the sphere: their Gauss
integral is at most `2π` in absolute value.  For bounded velocities and points kept apart the
integrand is bounded.

## Main results

* `LowDimensionalTopology.Tower.abs_integral_gaussIntegrand_segments_le`: the bound `2π`.
* `LowDimensionalTopology.Tower.abs_gaussIntegrand_le`: the crude bound.
* `LowDimensionalTopology.Tower.abs_gaussLinking_le`: curves straight off short intervals round the points
  of two grids link at most half as often as the product of the numbers of their edges, up to an
  error.
-/

open MeasureTheory Set GaussLinking

namespace LowDimensionalTopology.Tower

/-- Bounded velocities and points kept apart give a bounded integrand. -/
theorem abs_gaussIntegrand_le {a b d : ℝ × ℝ × ℝ} {A B ρ : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B)
    (hρ : 0 < ρ) (hd : ρ ≤ ‖d‖) : |gaussIntegrand a b d| ≤ 6 * A * B / ρ ^ 2 := by
  have hn : 0 < ‖d‖ := hρ.trans_le hd
  have hs := hn.trans_le (norm_le_sqrt_dot3 d)
  have hA := (norm_nonneg a).trans ha
  have hB := (norm_nonneg b).trans hb
  rw [gaussIntegrand, abs_div, abs_pow, abs_of_pos hs]
  calc |det3 a b d| / Real.sqrt (dot3 d d) ^ 3
      ≤ 6 * A * B * ‖d‖ / ‖d‖ ^ 3 := div_le_div₀ (by positivity)
        ((abs_det3_le a b d).trans (by gcongr)) (by positivity)
        (pow_le_pow_left₀ hn.le (norm_le_sqrt_dot3 d) 3)
    _ = 6 * A * B / ‖d‖ ^ 2 := by field_simp
    _ ≤ 6 * A * B / ρ ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hρ.le hd 2)

/-- The derivative of the primitive of the inverse cube of a square root of a quadratic. -/
theorem hasDerivAt_primitive_inv_cube {A B C t : ℝ} (hΔ : A * C - B ^ 2 ≠ 0)
    (hq : 0 < A * t ^ 2 + 2 * B * t + C) :
    HasDerivAt (fun x => (A * x + B) / ((A * C - B ^ 2) * Real.sqrt (A * x ^ 2 + 2 * B * x + C)))
      (1 / Real.sqrt (A * t ^ 2 + 2 * B * t + C) ^ 3) t := by
  have hd : HasDerivAt (fun x => A * x ^ 2 + 2 * B * x + C) (2 * A * t + 2 * B) t := by
    have := (((hasDerivAt_pow 2 t).const_mul A).add
      ((hasDerivAt_id t).const_mul (2 * B))).add_const C
    refine this.congr_deriv ?_
    push_cast
    ring
  have hs : 0 < Real.sqrt (A * t ^ 2 + 2 * B * t + C) := Real.sqrt_pos.2 hq
  have h := (((hasDerivAt_id t).const_mul A).add_const B).fun_div
    ((hd.sqrt hq.ne').const_mul (A * C - B ^ 2)) (mul_ne_zero hΔ hs.ne')
  refine h.congr_deriv ?_
  have e := Real.sq_sqrt hq.le
  simp only [id]
  generalize Real.sqrt (A * t ^ 2 + 2 * B * t + C) = s at hs e ⊢
  field_simp
  linear_combination A * e

/-- The Gauss integrand along a segment, integrated: at most twice the length factor. -/
theorem abs_integral_gaussIntegrand_le {d e w : ℝ × ℝ × ℝ} (hD : det3 d e w ≠ 0) (a b : ℝ) :
    |∫ t in a..b, gaussIntegrand d e (w - t • e)| ≤
      |det3 d e w| * (2 * Real.sqrt (dot3 e e) / (dot3 e e * dot3 w w - dot3 e w ^ 2)) := by
  obtain ⟨d₁, d₂, d₃⟩ := d
  obtain ⟨e₁, e₂, e₃⟩ := e
  obtain ⟨w₁, w₂, w₃⟩ := w
  set D := det3 (d₁, d₂, d₃) (e₁, e₂, e₃) (w₁, w₂, w₃) with hDdef
  set A := dot3 (e₁, e₂, e₃) (e₁, e₂, e₃) with hAdef
  set B := -dot3 (e₁, e₂, e₃) (w₁, w₂, w₃) with hBdef
  set C := dot3 (w₁, w₂, w₃) (w₁, w₂, w₃) with hCdef
  rw [show dot3 (e₁, e₂, e₃) (w₁, w₂, w₃) ^ 2 = B ^ 2 by rw [hBdef]; ring]
  have hΔ : 0 < A * C - B ^ 2 := by
    have hsum : A * C - B ^ 2 = (e₂ * w₃ - e₃ * w₂) ^ 2 + (e₁ * w₃ - e₃ * w₁) ^ 2 +
        (e₁ * w₂ - e₂ * w₁) ^ 2 := by simp only [A, B, C, dot3]; ring
    rw [hsum]
    by_contra hc
    have h₁ : e₂ * w₃ - e₃ * w₂ = 0 := by nlinarith
    have h₂ : e₁ * w₃ - e₃ * w₁ = 0 := by nlinarith
    have h₃ : e₁ * w₂ - e₂ * w₁ = 0 := by nlinarith
    exact hD (by simp only [D, det3, h₁, h₂, h₃]; ring)
  have hA : 0 < A := by
    have hA0 : 0 ≤ A := by simp only [A, dot3]; nlinarith
    rcases hA0.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hΔ; nlinarith
  have hq : ∀ t, 0 < A * t ^ 2 + 2 * B * t + C := fun t => by
    nlinarith [sq_nonneg (A * t + B)]
  have hint : ∀ t, gaussIntegrand (d₁, d₂, d₃) (e₁, e₂, e₃) ((w₁, w₂, w₃) - t • (e₁, e₂, e₃)) =
      D * (1 / Real.sqrt (A * t ^ 2 + 2 * B * t + C) ^ 3) := fun t => by
    rw [gaussIntegrand, mul_one_div]
    congr 1
    · simp only [D, det3, Prod.smul_mk, Prod.mk_sub_mk, smul_eq_mul]; ring
    · congr 2
      simp only [A, B, C, dot3, Prod.smul_mk, Prod.mk_sub_mk, smul_eq_mul]; ring
  have hcont : Continuous fun t => 1 / Real.sqrt (A * t ^ 2 + 2 * B * t + C) ^ 3 :=
    continuous_const.div (by fun_prop) fun t => (pow_pos (Real.sqrt_pos.2 (hq t)) 3).ne'
  simp only [hint]
  rw [intervalIntegral.integral_const_mul, abs_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_primitive_inv_cube hΔ.ne' (hq t)) (hcont.intervalIntegrable a b)]
  have hF : ∀ t, |(A * t + B) / ((A * C - B ^ 2) * Real.sqrt (A * t ^ 2 + 2 * B * t + C))| ≤
      Real.sqrt A / (A * C - B ^ 2) := fun t => by
    have hs := Real.sqrt_pos.2 (hq t)
    rw [abs_div, abs_of_pos (mul_pos hΔ hs), div_le_div_iff₀ (mul_pos hΔ hs) hΔ]
    have : |A * t + B| ≤ Real.sqrt A * Real.sqrt (A * t ^ 2 + 2 * B * t + C) := by
      rw [← Real.sqrt_mul hA.le]
      refine Real.abs_le_sqrt ?_
      nlinarith
    nlinarith
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
  rw [mul_div_assoc]
  exact (add_le_add (hF b) (hF a)).trans_eq (two_mul _).symm

/-- The integral of the inverse of a quadratic without zeros is at most `π` by the root of its
discriminant. -/
theorem integral_inv_quadratic_le {α β γ : ℝ} (hc : 0 < α * γ - β ^ 2) (hα : 0 < α) (a b : ℝ) :
    ∫ u in a..b, 1 / (α * u ^ 2 + 2 * β * u + γ) ≤ Real.pi / Real.sqrt (α * γ - β ^ 2) := by
  set c := Real.sqrt (α * γ - β ^ 2)
  have hc0 : 0 < c := Real.sqrt_pos.2 hc
  have hc2 : c ^ 2 = α * γ - β ^ 2 := Real.sq_sqrt hc.le
  have hden : ∀ u : ℝ, 0 < α * u ^ 2 + 2 * β * u + γ := fun u => by
    nlinarith [sq_nonneg (α * u + β)]
  have hG : ∀ u : ℝ, HasDerivAt (fun x => Real.arctan ((α * x + β) / c) / c)
      (1 / (α * u ^ 2 + 2 * β * u + γ)) u := fun u => by
    refine ((((((hasDerivAt_id u).const_mul α).add_const β).div_const c).arctan).div_const c
      ).congr_deriv ?_
    have hq : α * u ^ 2 + 2 * β * u + γ = (c ^ 2 + (α * u + β) ^ 2) / α := by
      rw [hc2, eq_div_iff hα.ne']
      ring
    simp only [id]
    rw [hq]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hG u)
    ((continuous_const.div (by fun_prop) fun u => (hden u).ne').intervalIntegrable a b), ← sub_div]
  exact div_le_div_of_nonneg_right
    (by linarith [Real.neg_pi_div_two_lt_arctan ((α * a + β) / c),
      Real.arctan_lt_pi_div_two ((α * b + β) / c)]) hc0.le

/-- Along a moved second segment the squared triple product, times the squared velocity, is the
discriminant of the squared cross product. -/
theorem exists_quadratic (d e p : ℝ × ℝ × ℝ) :
    ∃ α β γ : ℝ, 0 ≤ α ∧ α * γ - β ^ 2 = dot3 e e * det3 d e p ^ 2 ∧
      ∀ u : ℝ, dot3 e e * dot3 (p + u • d) (p + u • d) - dot3 e (p + u • d) ^ 2 =
        α * u ^ 2 + 2 * β * u + γ := by
  obtain ⟨d₁, d₂, d₃⟩ := d
  obtain ⟨e₁, e₂, e₃⟩ := e
  obtain ⟨p₁, p₂, p₃⟩ := p
  refine ⟨(e₂ * d₃ - e₃ * d₂) ^ 2 + (e₁ * d₃ - e₃ * d₁) ^ 2 + (e₁ * d₂ - e₂ * d₁) ^ 2,
    (e₂ * d₃ - e₃ * d₂) * (e₂ * p₃ - e₃ * p₂) + (e₁ * d₃ - e₃ * d₁) * (e₁ * p₃ - e₃ * p₁) +
      (e₁ * d₂ - e₂ * d₁) * (e₁ * p₂ - e₂ * p₁),
    (e₂ * p₃ - e₃ * p₂) ^ 2 + (e₁ * p₃ - e₃ * p₁) ^ 2 + (e₁ * p₂ - e₂ * p₁) ^ 2,
    by positivity, ?_, fun u => ?_⟩
  · simp only [dot3, det3]; ring
  · simp only [dot3, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; ring

/-- **Two segments have Gauss integral at most `2π`.** -/
theorem abs_integral_gaussIntegrand_segments_le {d e p : ℝ × ℝ × ℝ} {a b : ℝ} (hab : a ≤ b)
    (a' b' : ℝ) :
    |∫ u in a..b, ∫ t in a'..b', gaussIntegrand d e (p + u • d - t • e)| ≤ 2 * Real.pi := by
  have hdet : ∀ u : ℝ, det3 d e (p + u • d) = det3 d e p := fun u => by
    simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  by_cases hD : det3 d e p = 0
  · have hz : ∀ u t : ℝ, gaussIntegrand d e (p + u • d - t • e) = 0 := fun u t => by
      have : det3 d e (p + u • d - t • e) = 0 := by
        rw [← hD]
        simp only [det3, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul]
        ring
      rw [gaussIntegrand, this, zero_div]
    simp only [hz, intervalIntegral.integral_zero, abs_zero]
    positivity
  obtain ⟨α, β, γ, hα0, hgram, hquad⟩ := exists_quadratic d e p
  have hE : 0 < dot3 e e := dot3_self_pos fun h => hD (by simp [h, det3])
  have hc : 0 < α * γ - β ^ 2 := hgram ▸ mul_pos hE (by positivity)
  have hα : 0 < α := hα0.lt_of_ne fun h => by rw [← h] at hc; nlinarith
  have hden : ∀ u : ℝ, 0 < α * u ^ 2 + 2 * β * u + γ := fun u => by
    nlinarith [sq_nonneg (α * u + β)]
  set D := |det3 d e p| * (2 * Real.sqrt (dot3 e e))
  have hgc : Continuous fun u => D * (1 / (α * u ^ 2 + 2 * β * u + γ)) :=
    continuous_const.mul (continuous_const.div (by fun_prop) fun u => (hden u).ne')
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le hab (g := fun u =>
    D * (1 / (α * u ^ 2 + 2 * β * u + γ))) ?_ (hgc.intervalIntegrable a b)).trans ?_
  · filter_upwards with u _
    rw [Real.norm_eq_abs, ← hquad u, mul_one_div]
    refine (abs_integral_gaussIntegrand_le (by rw [hdet]; exact hD) a' b').trans (le_of_eq ?_)
    rw [hdet, ← mul_div_assoc]
  · rw [intervalIntegral.integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (integral_inv_quadratic_le hc hα a b) (by positivity)).trans
      (le_of_eq ?_)
    rw [hgram, Real.sqrt_mul hE.le, Real.sqrt_sq_eq_abs]
    have := Real.sqrt_pos.2 hE
    have := abs_pos.2 hD
    simp only [D]
    field_simp

/-- An integral over a grid is bounded by its middle parts and the lengths of the rest. -/
theorem abs_integral_grid_le {F : ℝ → ℝ} (hF : Continuous F) {p : ℕ} {h η X C : ℝ} (hη : 0 ≤ η)
    (hC : ∀ x, |F x| ≤ C)
    (hmid : ∀ j < p, |∫ x in (j * h + η)..((j + 1) * h - η), F x| ≤ X) :
    |∫ x in (0 : ℝ)..(p * h), F x| ≤ p * (X + 2 * η * C) := by
  have hi : ∀ a b, IntervalIntegrable F volume a b := fun a b => hF.intervalIntegrable a b
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := F) (μ := volume)
    (a := fun j : ℕ => (j : ℝ) * h) (n := p) fun j _ => hi _ _
  rw [Nat.cast_zero, zero_mul] at hsum
  rw [← hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (X + 2 * η * C)
    fun j hj => ?_).trans (by simp [mul_add]))
  push_cast
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ ((j : ℝ) * h + η)) (hi _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hi ((j : ℝ) * h + η)
      ((j + 1) * h - η)) (hi _ _)]
  have hend : ∀ a, |∫ x in a..(a + η), F x| ≤ η * C := fun a => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (f := F) (a := a) (b := a + η)
      (C := C) fun x _ => (Real.norm_eq_abs _).trans_le (hC x)
    rwa [add_sub_cancel_left, abs_of_nonneg hη, mul_comm C, Real.norm_eq_abs] at this
  have h1 := hend (j * h)
  have h3 := hend ((j + 1) * h - η)
  rw [sub_add_cancel] at h3
  rw [← add_assoc]
  refine (abs_add_three _ _ _).trans ?_
  linarith [hmid j (Finset.mem_range.1 hj)]

/-- **Curves straight off short intervals.**  Two curves that are straight off the intervals of
half-length `η` round the points of their grids link, up to an error vanishing with `η`, at most
half as often as the product of the numbers of their edges. -/
theorem abs_gaussLinking_le {A B : ℝ → ℝ × ℝ × ℝ} (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    {p q : ℕ} {T h g η M N ρ : ℝ} (hp : (p : ℝ) * h = T) (hq : (q : ℝ) * g = T) (hT : 0 ≤ T)
    (hη : 0 ≤ η) (hh : 2 * η ≤ h) (hg : 2 * η ≤ g) (hρ : 0 < ρ) (hsep : ∀ s t, ρ ≤ ‖A s - B t‖)
    (hM : ∀ s, ‖deriv A s‖ ≤ M) (hN : ∀ t, ‖deriv B t‖ ≤ N)
    (hAs : ∀ j < p, ∃ P d, ∀ s ∈ Icc ((j : ℝ) * h + η) ((j + 1) * h - η),
      A s = P + s • d ∧ deriv A s = d)
    (hBs : ∀ l < q, ∃ Q e, ∀ t ∈ Icc ((l : ℝ) * g + η) ((l + 1) * g - η),
      B t = Q + t • e ∧ deriv B t = e) :
    |gaussLinking T A B| ≤ 2 * Real.pi * p * q + 6 * M * N / ρ ^ 2 * T * (2 * η) * (p + q) := by
  set f := fun s t => gaussIntegrand (deriv A s) (deriv B t) (A s - B t)
  set C := 6 * M * N / ρ ^ 2
  have hne : ∀ s t, A s ≠ B t := fun s t h => by
    have := hsep s t
    rw [h, sub_self, norm_zero] at this
    linarith
  have hf : Continuous fun x : ℝ × ℝ => f x.1 x.2 := continuous_gaussIntegrand_of_contDiff hA hB hne
  have hC : ∀ s t, |f s t| ≤ C := fun s t => abs_gaussIntegrand_le (hM s) (hN t) hρ (hsep s t)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  have hin : ∀ a b, Continuous fun s => ∫ t in a..b, f s t := fun a b =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf a b
  have hin' : ∀ a b, Continuous fun t => ∫ s in a..b, f s t := fun a b =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t s => f s t) (hf.comp continuous_swap) a b
  have hswap : ∀ a b c d, ∫ t in c..d, ∫ s in a..b, f s t = ∫ s in a..b, ∫ t in c..d, f s t :=
    fun a b c d => (intervalIntegral_intervalIntegral_swap (F := f)
      ((hf.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))).symm
  have hbd : ∀ a b s, |∫ t in a..b, f s t| ≤ C * |b - a| := fun a b s =>
    (Real.norm_eq_abs _).symm.trans_le (intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => f s t) (C := C) fun t _ => (Real.norm_eq_abs _).trans_le (hC s t))
  have hmid : ∀ j < p, |∫ s in (j * h + η)..((j + 1) * h - η), ∫ t in (0 : ℝ)..T, f s t| ≤
      q * (2 * Real.pi + 2 * η * (C * h)) := fun j hj => by
    obtain ⟨P, d, hP⟩ := hAs j hj
    have hlen : |((j : ℝ) + 1) * h - η - (j * h + η)| ≤ h := by
      rw [abs_of_nonneg (by linarith)]; linarith
    rw [← hswap, ← hq]
    refine abs_integral_grid_le (hin' _ _) hη (fun t => ?_) fun l hl => ?_
    · exact ((Real.norm_eq_abs _).symm.trans_le
        (intervalIntegral.norm_integral_le_of_norm_le_const (f := fun s => f s t) (C := C)
          fun s _ => (Real.norm_eq_abs _).trans_le (hC s t))).trans
        (mul_le_mul_of_nonneg_left hlen hC0)
    · obtain ⟨Q, e, hQ⟩ := hBs l hl
      have hab : (j : ℝ) * h + η ≤ (j + 1) * h - η := by linarith
      have hab' : (l : ℝ) * g + η ≤ (l + 1) * g - η := by linarith
      rw [hswap, intervalIntegral.integral_congr
        (g := fun s => ∫ t in (l * g + η)..((l + 1) * g - η),
        gaussIntegrand d e (P - Q + s • d - t • e))]
      · exact abs_integral_gaussIntegrand_segments_le hab _ _
      · intro s hs
        rw [uIcc_of_le hab] at hs
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hab'] at ht
        simp only [f, hP s hs, hQ t ht]
        congr 1
        abel
  rw [show gaussLinking T A B = ∫ s in (0 : ℝ)..(p * h), ∫ t in (0 : ℝ)..T, f s t by rw [hp]; rfl]
  refine (abs_integral_grid_le (hin _ _) hη (fun s => (hbd 0 T s).trans_eq (by
    rw [sub_zero, abs_of_nonneg hT])) hmid).trans (le_of_eq ?_)
  rw [← hp]
  ring

end LowDimensionalTopology.Tower

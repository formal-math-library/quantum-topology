/-
Radial profiles which flatten the ends of the pants of Seifert blocks.
-/
import Canon.Lemmas.Manifold3.SeifertBlocks.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Profiles at the ends of the pants

The circles of the pants of Seifert blocks shrink towards a puncture like `e^u`, where `e^u` is the
distance from the core of the solid torus. For a complex coordinate on the base they have to
shrink like `e^(k u)`, `k` the multiplicity. The profiles here do so for `u ≤ 0` and agree with the
radii of the blocks for `u ≥ 1/(4k)`; they are strictly monotone. The inner profile has the same
range as the inner radii. The outer end, at the circle of radius `4` in the pants, is moved to
infinity, where the coordinate is the inverse of that of the plane: the outer profile takes every
radius above `4/√7`.

## Main results

* `Manifold3.SeifertBlocks.innerProfile`, `Manifold3.SeifertBlocks.outerProfile`: the profiles.
* `Manifold3.SeifertBlocks.hasDerivAt_innerProfile`, `exists_innerProfile_eq`: derivative, range.
* `Manifold3.SeifertBlocks.innerLog`, `Manifold3.SeifertBlocks.outerLog`: the inverse radii.
-/

open Set Real
open scoped ContDiff Topology

noncomputable section

namespace Manifold3.SeifertBlocks

/-- The parameter of the inner circle of radius `r`. -/
def innerLog (r : ℝ) : ℝ :=
  log (8 * r ^ 2 / (1 - 8 * r ^ 2)) / 2

/-- The parameter of the outer circle of radius `R`. -/
def outerLog (R : ℝ) : ℝ :=
  log ((16 - R ^ 2) / (7 * R ^ 2 - 16)) / 2

/-- The cut-off between the flattened end and the circles of the blocks. -/
def endCut (k u : ℝ) : ℝ :=
  smoothTransition (4 * k * u)

/-- The flattened radius at an inner end. -/
def innerProfile (k u : ℝ) : ℝ :=
  (1 - endCut k u) * (3 / 16 * exp (k * u)) + endCut k u * innerRadius u

/-- The flattened radius at the outer end, for a multiplicity `k > 0`. For `u ≤ 0` it is
`3 e^(-k u)`, which is not bounded by the radius `4` of the pants: the flattened outer end lies at
infinity. -/
def outerProfile (k u : ℝ) : ℝ :=
  (1 - endCut k u) * (3 * exp (-(k * u))) + endCut k u * outerRadius u

/-- The square of the inner radius. -/
theorem eight_mul_innerRadius_sq (u : ℝ) :
    8 * innerRadius u ^ 2 = exp u ^ 2 / (1 + exp u ^ 2) := by
  have h : 0 ≤ 2 * (1 + exp u ^ 2) := by positivity
  rw [innerRadius, div_pow, mul_pow, sq_sqrt h]
  field_simp
  ring

/-- The square of the outer radius. -/
theorem outerRadius_sq (u : ℝ) :
    outerRadius u ^ 2 = 16 * ((1 + exp u ^ 2) / (1 + 7 * exp u ^ 2)) := by
  rw [outerRadius, mul_pow, sq_sqrt (by positivity)]
  norm_num

/-- The inner circles fill the punctured disc of radius `1/(2√2)`. -/
theorem eight_mul_innerRadius_sq_lt (u : ℝ) : 8 * innerRadius u ^ 2 < 1 := by
  rw [eight_mul_innerRadius_sq, div_lt_one (by positivity)]
  linarith

/-- The outer circles lie outside the disc of radius `4/√7`. -/
theorem lt_seven_mul_outerRadius_sq (u : ℝ) : 16 < 7 * outerRadius u ^ 2 := by
  rw [outerRadius_sq, ← mul_div_assoc, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
  nlinarith [exp_pos u]

/-- The parameter of an inner circle. -/
theorem innerLog_innerRadius (u : ℝ) : innerLog (innerRadius u) = u := by
  rw [innerLog, eight_mul_innerRadius_sq]
  have h : exp u ^ 2 / (1 + exp u ^ 2) / (1 - exp u ^ 2 / (1 + exp u ^ 2)) = exp u ^ 2 := by
    field_simp
    ring
  rw [h, log_pow, log_exp]
  push_cast
  ring

/-- The parameter of an outer circle. -/
theorem outerLog_outerRadius (u : ℝ) : outerLog (outerRadius u) = u := by
  rw [outerLog, outerRadius_sq]
  have h : (16 - 16 * ((1 + exp u ^ 2) / (1 + 7 * exp u ^ 2))) /
      (7 * (16 * ((1 + exp u ^ 2) / (1 + 7 * exp u ^ 2))) - 16) = exp u ^ 2 := by
    field_simp
    ring
  rw [h, log_pow, log_exp]
  push_cast
  ring

/-- The inner circle through a point at distance `r` from the puncture. -/
theorem innerRadius_innerLog {r : ℝ} (h0 : 0 < r) (h1 : 8 * r ^ 2 < 1) :
    innerRadius (innerLog r) = r := by
  have hq : 0 < 8 * r ^ 2 / (1 - 8 * r ^ 2) := div_pos (by positivity) (by linarith)
  have he : exp (innerLog r) ^ 2 = 8 * r ^ 2 / (1 - 8 * r ^ 2) := by
    rw [← exp_nat_mul, innerLog]
    push_cast
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), exp_log hq]
  have h := eight_mul_innerRadius_sq (innerLog r)
  rw [he] at h
  have hd : (1 - 8 * r ^ 2) ≠ 0 := by linarith
  have h' : 8 * r ^ 2 / (1 - 8 * r ^ 2) / (1 + 8 * r ^ 2 / (1 - 8 * r ^ 2)) = 8 * r ^ 2 := by
    field_simp
    ring
  rw [h'] at h
  exact (pow_left_inj₀ (innerRadius_mem _).1.le h0.le two_ne_zero).1 (by linarith)

/-- The outer circle through a point at distance `R` from the origin. -/
theorem outerRadius_outerLog {R : ℝ} (h0 : 0 < R) (h1 : R < 4) (h7 : 16 < 7 * R ^ 2) :
    outerRadius (outerLog R) = R := by
  have hR : R ^ 2 < 16 := by nlinarith
  have hq : 0 < (16 - R ^ 2) / (7 * R ^ 2 - 16) := div_pos (by linarith) (by linarith)
  have he : exp (outerLog R) ^ 2 = (16 - R ^ 2) / (7 * R ^ 2 - 16) := by
    rw [← exp_nat_mul, outerLog]
    push_cast
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), exp_log hq]
  have h := outerRadius_sq (outerLog R)
  rw [he] at h
  have hd : 7 * R ^ 2 - 16 ≠ 0 := by linarith
  have h' : 16 * ((1 + (16 - R ^ 2) / (7 * R ^ 2 - 16)) /
      (1 + 7 * ((16 - R ^ 2) / (7 * R ^ 2 - 16)))) = R ^ 2 := by
    have e1 : 1 + (16 - R ^ 2) / (7 * R ^ 2 - 16) = 6 * R ^ 2 / (7 * R ^ 2 - 16) := by
      rw [one_add_div hd]
      ring
    have e2 : 1 + 7 * ((16 - R ^ 2) / (7 * R ^ 2 - 16)) = 96 / (7 * R ^ 2 - 16) := by
      rw [← mul_div_assoc, one_add_div hd]
      ring
    rw [e1, e2, div_div_div_cancel_right₀ hd]
    ring
  rw [h'] at h
  exact (pow_left_inj₀ (le_trans (by norm_num) (outerRadius_mem _).1.le) h0.le two_ne_zero).1 h

/-- The derivative of the inner radius. -/
theorem hasDerivAt_innerRadius (u : ℝ) :
    HasDerivAt innerRadius (innerRadius u / (1 + exp u ^ 2)) u := by
  have h0 : (0 : ℝ) < 2 * (1 + exp u ^ 2) := by positivity
  have h1 : HasDerivAt (fun v => 2 * (1 + exp v ^ 2)) (2 * (2 * exp u * exp u)) u := by
    simpa using ((((Real.hasDerivAt_exp u).fun_pow 2).const_add 1).const_mul 2)
  have h2 : HasDerivAt innerRadius _ u :=
    (Real.hasDerivAt_exp u).fun_div ((h1.sqrt h0.ne').const_mul 2) (by positivity)
  refine h2.congr_deriv ?_
  have hs : √(2 * (1 + exp u ^ 2)) ^ 2 = 2 * (1 + exp u ^ 2) := sq_sqrt h0.le
  have hs0 : √(2 * (1 + exp u ^ 2)) ≠ 0 := by positivity
  rw [innerRadius]
  field_simp
  rw [hs]
  ring

/-- The outer radius decreases. -/
theorem exists_hasDerivAt_outerRadius (u : ℝ) :
    ∃ d < 0, HasDerivAt outerRadius d u := by
  have hD : (1 + 7 * exp u ^ 2) ≠ 0 := by positivity
  have h0 : (1 + exp u ^ 2) / (1 + 7 * exp u ^ 2) ≠ 0 := by positivity
  have h1 := ((Real.hasDerivAt_exp u).fun_pow 2).const_add 1
  have h2 := (((Real.hasDerivAt_exp u).fun_pow 2).const_mul 7).const_add 1
  have h3 : HasDerivAt outerRadius _ u := ((h1.fun_div h2 hD).sqrt h0).const_mul 4
  refine ⟨_, ?_, h3⟩
  refine mul_neg_of_pos_of_neg (by norm_num) (div_neg_of_neg_of_pos ?_ (by positivity))
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  have h : 0 < exp u := exp_pos u
  push_cast
  nlinarith [mul_pos h h]

/-- The inner radius is monotone. -/
theorem strictMono_innerRadius : StrictMono innerRadius :=
  strictMono_of_hasDerivAt_pos (fun u => hasDerivAt_innerRadius u) fun u => by
    have := (innerRadius_mem u).1
    positivity

/-- The outer radius is antitone. -/
theorem strictAnti_outerRadius : StrictAnti outerRadius :=
  strictAnti_of_deriv_neg fun u => by
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_outerRadius u
    rwa [h.deriv]

variable {k : ℝ}

/-- The cut-off vanishes for nonpositive parameters. -/
theorem endCut_of_nonpos (hk : 0 < k) {u : ℝ} (hu : u ≤ 0) : endCut k u = 0 :=
  smoothTransition.zero_of_nonpos (by nlinarith)

/-- The cut-off is one from `1/(4k)` on. -/
theorem endCut_of_le (hk : 0 < k) {u : ℝ} (hu : 1 / (4 * k) ≤ u) : endCut k u = 1 :=
  smoothTransition.one_of_one_le (by rw [div_le_iff₀ (by positivity)] at hu; linarith)

/-- For nonpositive parameters the inner profile is `3/16 e^(k u)`. -/
theorem innerProfile_of_nonpos (hk : 0 < k) {u : ℝ} (hu : u ≤ 0) :
    innerProfile k u = 3 / 16 * exp (k * u) := by
  simp [innerProfile, endCut_of_nonpos hk hu]

/-- From `1/(4k)` on the inner profile is the inner radius. -/
theorem innerProfile_of_le (hk : 0 < k) {u : ℝ} (hu : 1 / (4 * k) ≤ u) :
    innerProfile k u = innerRadius u := by
  simp [innerProfile, endCut_of_le hk hu]

/-- For nonpositive parameters the outer profile is `3 e^(-k u)`. -/
theorem outerProfile_of_nonpos (hk : 0 < k) {u : ℝ} (hu : u ≤ 0) :
    outerProfile k u = 3 * exp (-(k * u)) := by
  simp [outerProfile, endCut_of_nonpos hk hu]

/-- From `1/(4k)` on the outer profile is the outer radius. -/
theorem outerProfile_of_le (hk : 0 < k) {u : ℝ} (hu : 1 / (4 * k) ≤ u) :
    outerProfile k u = outerRadius u := by
  simp [outerProfile, endCut_of_le hk hu]

/-- The cut-off is smooth. -/
theorem contDiff_endCut (k : ℝ) : ContDiff ℝ ∞ (endCut k) :=
  smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

/-- The derivative of the cut-off is nonnegative and lives on `[0, 1/(4k)]`. -/
theorem exists_hasDerivAt_endCut (hk : 0 < k) (u : ℝ) :
    ∃ c, 0 ≤ c ∧ (c ≠ 0 → 0 ≤ u ∧ u ≤ 1 / (4 * k)) ∧ HasDerivAt (endCut k) c u := by
  refine ⟨deriv (endCut k) u, ?_, fun hc => ?_,
    ((contDiff_endCut k).differentiable (by simp) u).hasDerivAt⟩
  · exact (smoothTransition.monotone.comp fun x y hxy => by
      change 4 * k * x ≤ 4 * k * y
      gcongr).deriv_nonneg
  · by_contra hu
    rw [not_and_or, not_le, not_le] at hu
    refine hc ?_
    rcases hu with hu | hu
    · have h : endCut k =ᶠ[𝓝 u] fun _ => 0 :=
        Filter.eventually_of_mem (Iio_mem_nhds hu) fun x hx => endCut_of_nonpos hk (le_of_lt hx)
      simp [h.deriv_eq]
    · have h : endCut k =ᶠ[𝓝 u] fun _ => 1 :=
        Filter.eventually_of_mem (Ioi_mem_nhds hu) fun x hx => endCut_of_le hk (le_of_lt hx)
      simp [h.deriv_eq]

/-- The cut-off takes values in the unit interval. -/
theorem endCut_mem (k u : ℝ) : endCut k u ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- Up to the parameter `1/(4k)` the exponential is at most `4/3`. -/
theorem exp_mul_le (hk : 0 < k) {u : ℝ} (hu : u ≤ 1 / (4 * k)) : exp (k * u) ≤ 4 / 3 := by
  have h1 : k * u ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity)] at hu
    linarith
  have h2 := add_one_le_exp (-(k * u))
  have h3 : exp (k * u) * exp (-(k * u)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  nlinarith [exp_pos (k * u)]

/-- The inner profile increases. -/
theorem hasDerivAt_innerProfile (hk : 0 < k) (u : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (innerProfile k) d u := by
  obtain ⟨c, hc, hsupp, hcut⟩ := exists_hasDerivAt_endCut hk u
  have hp : HasDerivAt (fun v => 3 / 16 * exp (k * v)) (3 / 16 * (k * exp (k * u))) u := by
    simpa [mul_comm] using (((hasDerivAt_id u).const_mul k).exp).const_mul (3 / 16 : ℝ)
  refine ⟨_, ?_, ((hcut.const_sub 1).fun_mul hp).fun_add (hcut.fun_mul (hasDerivAt_innerRadius u))⟩
  obtain ⟨ha, hb⟩ := endCut_mem k u
  have hr := (innerRadius_mem u).1
  have hA : 0 < innerRadius u / (1 + exp u ^ 2) := by positivity
  have hB : 0 < 3 / 16 * (k * exp (k * u)) := by positivity
  have hkey : 0 ≤ c * (innerRadius u - 3 / 16 * exp (k * u)) := by
    rcases eq_or_ne c 0 with rfl | h
    · simp
    · obtain ⟨hu0, hu1⟩ := hsupp h
      have h4 := strictMono_innerRadius.monotone hu0
      rw [innerRadius_zero] at h4
      exact mul_nonneg hc (by linarith [exp_mul_le hk hu1])
  rcases eq_or_lt_of_le hb with h | h
  · rw [h]
    linarith
  · have h5 := mul_nonneg ha hA.le
    have h6 : 0 < (1 - endCut k u) * (3 / 16 * (k * exp (k * u))) := mul_pos (by linarith) hB
    linarith

/-- The outer profile decreases. -/
theorem hasDerivAt_outerProfile (hk : 0 < k) (u : ℝ) :
    ∃ d, d < 0 ∧ HasDerivAt (outerProfile k) d u := by
  obtain ⟨c, hc, hsupp, hcut⟩ := exists_hasDerivAt_endCut hk u
  obtain ⟨e, he, hR⟩ := exists_hasDerivAt_outerRadius u
  have hp : HasDerivAt (fun v => 3 * exp (-(k * v))) (-(3 * (k * exp (-(k * u))))) u := by
    simpa [mul_comm] using ((((hasDerivAt_id u).const_mul k).fun_neg).exp).const_mul (3 : ℝ)
  refine ⟨_, ?_, ((hcut.const_sub 1).fun_mul hp).fun_add (hcut.fun_mul hR)⟩
  obtain ⟨ha, hb⟩ := endCut_mem k u
  have hB : 0 < 3 * (k * exp (-(k * u))) := by positivity
  have hkey : c * (outerRadius u - 3 * exp (-(k * u))) ≤ 0 := by
    rcases eq_or_ne c 0 with rfl | h
    · simp
    · obtain ⟨hu0, hu1⟩ := hsupp h
      have h4 := strictAnti_outerRadius.antitone hu0
      rw [outerRadius_zero] at h4
      have h5 := exp_mul_le hk hu1
      have h6 : exp (k * u) * exp (-(k * u)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hc (by nlinarith [exp_pos (-(k * u))])
  rcases eq_or_lt_of_le hb with h | h
  · rw [h]
    linarith
  · have h5 := mul_nonpos_of_nonneg_of_nonpos ha he.le
    have h6 : 0 < (1 - endCut k u) * (3 * (k * exp (-(k * u)))) := mul_pos (by linarith) hB
    linarith

/-- The inner profile is strictly monotone. -/
theorem strictMono_innerProfile (hk : 0 < k) : StrictMono (innerProfile k) :=
  strictMono_of_deriv_pos fun u => by
    obtain ⟨d, hd, h⟩ := hasDerivAt_innerProfile hk u
    rwa [h.deriv]

/-- The outer profile is strictly antitone. -/
theorem strictAnti_outerProfile (hk : 0 < k) : StrictAnti (outerProfile k) :=
  strictAnti_of_deriv_neg fun u => by
    obtain ⟨d, hd, h⟩ := hasDerivAt_outerProfile hk u
    rwa [h.deriv]

/-- The inner profile stays in the disc of the inner circles. -/
theorem innerProfile_mem (hk : 0 < k) (u : ℝ) :
    0 < innerProfile k u ∧ 8 * innerProfile k u ^ 2 < 1 := by
  obtain ⟨ha, hb⟩ := endCut_mem k u
  have hr := (innerRadius_mem u).1
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hb with h | h
    · simpa [innerProfile, h] using hr
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by positivity))
        (mul_nonneg ha hr.le)
  · have hle : innerProfile k u ≤ innerRadius (max u (1 / (4 * k))) :=
      ((strictMono_innerProfile hk).monotone (le_max_left u _)).trans_eq
        (innerProfile_of_le hk (le_max_right _ _))
    have h0 : 0 ≤ innerProfile k u :=
      add_nonneg (mul_nonneg (by linarith) (by positivity)) (mul_nonneg ha hr.le)
    nlinarith [eight_mul_innerRadius_sq_lt (max u (1 / (4 * k)))]

/-- The outer profile stays outside the disc of radius `4/√7`. -/
theorem outerProfile_mem (hk : 0 < k) (u : ℝ) :
    0 < outerProfile k u ∧ 16 < 7 * outerProfile k u ^ 2 := by
  have hR := (outerRadius_mem (max u (1 / (4 * k)))).1
  have hle : outerRadius (max u (1 / (4 * k))) ≤ outerProfile k u :=
    (outerProfile_of_le hk (le_max_right _ _)).symm.trans_le
      ((strictAnti_outerProfile hk).antitone (le_max_left u _))
  refine ⟨by linarith, ?_⟩
  nlinarith [lt_seven_mul_outerRadius_sq (max u (1 / (4 * k)))]

/-- The inner profile takes every radius of the disc of the inner circles. -/
theorem exists_innerProfile_eq (hk : 0 < k) {r : ℝ} (h0 : 0 < r) (h1 : 8 * r ^ 2 < 1) :
    ∃ u, innerProfile k u = r := by
  set u₁ := min 0 (log (16 * r / 3) / k)
  set u₂ := max (1 / (4 * k)) (innerLog r)
  have hl : innerProfile k u₁ ≤ r := by
    have h : exp (k * u₁) ≤ 16 * r / 3 := by
      rw [← exp_log (show 0 < 16 * r / 3 by positivity), exp_le_exp, mul_comm,
        ← le_div_iff₀ hk]
      exact min_le_right _ _
    rw [innerProfile_of_nonpos hk (min_le_left _ _)]
    linarith
  have hu : r ≤ innerProfile k u₂ := by
    rw [innerProfile_of_le hk (le_max_left _ _), ← innerRadius_innerLog h0 h1]
    exact strictMono_innerRadius.monotone (by
      rw [innerRadius_innerLog h0 h1]
      exact le_max_right _ _)
  exact intermediate_value_univ u₁ u₂
    (Differentiable.continuous fun u => by
      obtain ⟨d, -, h⟩ := hasDerivAt_innerProfile hk u
      exact h.differentiableAt) ⟨hl, hu⟩

/-- The outer profile takes every radius above `4/√7`. -/
theorem exists_outerProfile_eq (hk : 0 < k) {R : ℝ} (h0 : 0 < R) (h7 : 16 < 7 * R ^ 2) :
    ∃ u, outerProfile k u = R := by
  set u₁ := min 0 (-log (R / 3) / k)
  have hl : R ≤ outerProfile k u₁ := by
    have h : R / 3 ≤ exp (-(k * u₁)) := by
      rw [← exp_log (show 0 < R / 3 by positivity), exp_le_exp]
      have h' : u₁ ≤ -log (R / 3) / k := min_le_right _ _
      rw [le_div_iff₀ hk] at h'
      linarith
    rw [outerProfile_of_nonpos hk (min_le_left _ _)]
    linarith
  obtain ⟨u₂, hu⟩ : ∃ u₂, outerProfile k u₂ ≤ R := by
    rcases lt_or_ge R 4 with h | h
    · refine ⟨max (1 / (4 * k)) (outerLog R), ?_⟩
      rw [outerProfile_of_le hk (le_max_left _ _)]
      exact (strictAnti_outerRadius.antitone (le_max_right _ _)).trans_eq
        (outerRadius_outerLog h0 h h7)
    · refine ⟨1 / (4 * k), ?_⟩
      rw [outerProfile_of_le hk le_rfl]
      linarith [(outerRadius_mem (1 / (4 * k))).2]
  exact intermediate_value_univ u₂ u₁
    (Differentiable.continuous fun u => by
      obtain ⟨d, -, h⟩ := hasDerivAt_outerProfile hk u
      exact h.differentiableAt) ⟨hu, hl⟩

/-- The inner profile is smooth. -/
theorem contDiff_innerProfile (k : ℝ) : ContDiff ℝ ∞ (innerProfile k) := by
  have h : ContDiff ℝ ∞ innerRadius :=
    contDiff_exp.div (contDiff_const.mul ((contDiff_const.mul (contDiff_const.add
      (contDiff_exp.pow 2))).sqrt fun u => by positivity)) fun u => by positivity
  exact ((contDiff_const.sub (contDiff_endCut k)).mul
    (contDiff_const.mul (contDiff_exp.comp (contDiff_const.mul contDiff_id)))).add
    ((contDiff_endCut k).mul h)

/-- The outer profile is smooth. -/
theorem contDiff_outerProfile (k : ℝ) : ContDiff ℝ ∞ (outerProfile k) := by
  have h : ContDiff ℝ ∞ outerRadius :=
    contDiff_const.mul ((((contDiff_const (c := (1 : ℝ))).add (contDiff_exp.pow 2)).div
      ((contDiff_const (c := (1 : ℝ))).add ((contDiff_const (c := (7 : ℝ))).mul
        (contDiff_exp.pow 2))) fun u => by positivity).sqrt
          fun u => (show 0 < (1 + exp u ^ 2) / (1 + 7 * exp u ^ 2) by positivity).ne')
  exact ((contDiff_const.sub (contDiff_endCut k)).mul
    (contDiff_const.mul (contDiff_exp.comp (contDiff_const.mul contDiff_id).neg))).add
    ((contDiff_endCut k).mul h)

end Manifold3.SeifertBlocks

import Canon.Lemmas.Hyperbolic.FigureEightClosedForm
import Canon.Lemmas.VolumeConjecture.FigureEightValue.Sum
import Canon.Lemmas.VolumeConjecture.SumBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The shape of Habiro's sum for the figure-eight knot near a root of unity

For a real number `a` with `|a - 1| ≤ 1/10` put `y = π|a - 1|`, `θ = arccos (cos 2y - 1/2) / 2`
and `η = πa / N`.  The factor number `i` of Habiro's sum at `q = exp (2πi a / N)` is
`G(iη)` with `G(t) = 2 cos 2y - 2 cos 2t = 4 sin (t + y) sin (t - y)`.  On `0 ≤ t ≤ y` and on
`π - y ≤ t ≤ π + y` one has `|G| ≤ 1/2`; on `y ≤ t ≤ π - y` one has `G ≥ 0`, with `G ≥ 1` exactly
on `θ ≤ t ≤ π - θ`.  So the partial products have one sign in the middle block, the largest one is
the product of the factors with `iη ≤ π - θ`, and the sum is comparable to it.

## Main definitions and results

* `VolumeConjecture.figureEightAngle a`: the angle `θ`.
* `VolumeConjecture.figureEightIndex a N`: the number of indices `i ≥ 1` with `iη ≤ π - θ`.
* `VolumeConjecture.figureEightSum_bounds`: for `N ≥ 27`,
  `|P| - 2 ≤ |figureEightSum a N| ≤ N max (1, |P|)`, where `P` is the product of the first
  `figureEightIndex a N` factors.
-/

open Real

namespace VolumeConjecture

/-- For `|t| ≤ α ≤ π/2`: `cos 2α ≤ cos 2t`. -/
theorem cos_two_mul_le_of_abs_le {α t : ℝ} (hα : α ≤ π / 2) (ht : |t| ≤ α) :
    cos (2 * α) ≤ cos (2 * t) := by
  rw [← Real.cos_abs (2 * t), abs_mul, abs_two]
  exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)

/-- For `0 ≤ α ≤ t ≤ π - α`: `cos 2t ≤ cos 2α`. -/
theorem cos_two_mul_le_of_le_of_le {α t : ℝ} (hα : 0 ≤ α) (h1 : α ≤ t) (h2 : t ≤ π - α) :
    cos (2 * t) ≤ cos (2 * α) := by
  rcases le_total (2 * t) π with h | h
  · exact cos_le_cos_of_nonneg_of_le_pi (by linarith) h (by linarith)
  · rw [← Real.cos_two_pi_sub (2 * t)]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)

/-- For `|t - π| ≤ α ≤ π/2`: `cos 2α ≤ cos 2t`. -/
theorem cos_two_mul_le_of_abs_sub_pi_le {α t : ℝ} (hα : α ≤ π / 2) (ht : |t - π| ≤ α) :
    cos (2 * α) ≤ cos (2 * t) := by
  have e : cos (2 * t) = cos (2 * (t - π)) := by
    rw [mul_sub, Real.cos_sub_two_pi]
  rw [e]
  exact cos_two_mul_le_of_abs_le hα ht

/-- For `0 ≤ y ≤ π/10`: `cos 2y ≥ 3/4`. -/
theorem three_quarters_le_cos_two_mul {y : ℝ} (h0 : 0 ≤ y) (hy : y ≤ π / 10) :
    3 / 4 ≤ cos (2 * y) := by
  have h := Real.one_sub_sq_div_two_le_cos (x := 2 * y)
  have hpi := Real.pi_lt_d2
  have hy' : y ≤ 0.315 := by linarith
  nlinarith

/-- The angle `θ = arccos (cos 2y - 1/2) / 2`, `y = π|a - 1|`: the factors of Habiro's sum for the
figure-eight knot at `q = exp (2πi a / N)` are at least `1` exactly for the indices `i` with
`θ ≤ i πa/N ≤ π - θ`. -/
noncomputable def figureEightAngle (a : ℝ) : ℝ :=
  arccos (cos (2 * (π * |a - 1|)) - 1 / 2) / 2

/-- The number of indices `i ≥ 1` with `i πa/N ≤ π - θ`, `θ = figureEightAngle a`: the number of
factors of the largest partial product of Habiro's sum for the figure-eight knot at
`q = exp (2πi a / N)`. -/
noncomputable def figureEightIndex (a : ℝ) (N : ℕ) : ℕ :=
  ⌊(π - figureEightAngle a) / (π * a / N)⌋₊

/-- For `|a - 1| ≤ 1/10`: `0 ≤ π|a - 1| ≤ π/10`. -/
theorem pi_mul_abs_sub_one_mem {a : ℝ} (ha : |a - 1| ≤ 1 / 10) :
    0 ≤ π * |a - 1| ∧ π * |a - 1| ≤ π / 10 := by
  have hpi := Real.pi_pos
  refine ⟨by positivity, ?_⟩
  have := mul_le_mul_of_nonneg_left ha hpi.le
  linarith

/-- For `|a - 1| ≤ 1/10` the angle `θ` lies in `[π/6, π/2]`. -/
theorem figureEightAngle_mem {a : ℝ} (ha : |a - 1| ≤ 1 / 10) :
    π / 6 ≤ figureEightAngle a ∧ figureEightAngle a ≤ π / 2 := by
  obtain ⟨h0, h1⟩ := pi_mul_abs_sub_one_mem ha
  have hpi := Real.pi_pos
  exact Hyperbolic.FigureEightLongitude.angle_mem (y := π * |a - 1|)
    (by rw [abs_of_nonneg h0]; linarith)

/-- For `|a - 1| ≤ 1/10`: `cos 2θ = cos 2y - 1/2`, `y = π|a - 1|`. -/
theorem cos_two_mul_figureEightAngle {a : ℝ} (ha : |a - 1| ≤ 1 / 10) :
    cos (2 * figureEightAngle a) = cos (2 * (π * |a - 1|)) - 1 / 2 := by
  obtain ⟨h0, h1⟩ := pi_mul_abs_sub_one_mem ha
  have hpi := Real.pi_pos
  exact Hyperbolic.FigureEightLongitude.cos_two_mul_angle (y := π * |a - 1|)
    (by rw [abs_of_nonneg h0]; linarith)

/-- The factor number `i` of Habiro's sum in the angle variable:
`2 cos 2y - 2 cos (2 i η)`, with `y = π|a - 1|` and `η = πa / N`. -/
theorem figureEightFactor_eq (a : ℝ) (N i : ℕ) :
    figureEightFactor a N i =
      2 * cos (2 * (π * |a - 1|)) - 2 * cos (2 * (i * (π * a / N))) := by
  have e1 : cos (2 * (π * |a - 1|)) = cos (2 * π * a) := by
    rw [show 2 * (π * |a - 1|) = |2 * π * (a - 1)| by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]; ring, Real.cos_abs,
      show 2 * π * (a - 1) = 2 * π * a - 2 * π by ring, Real.cos_sub_two_pi]
  rw [figureEightFactor, e1]
  congr 3
  ring

/-- **The sum is comparable to its largest term.**  For `|a - 1| ≤ 1/10` and `N ≥ 27`,
`|P| - 2 ≤ |figureEightSum a N| ≤ N max (1, |P|)`, where `P` is the partial product with
`figureEightIndex a N` factors. -/
theorem figureEightSum_bounds {a : ℝ} (ha : |a - 1| ≤ 1 / 10) {N : ℕ} (hN : 27 ≤ N) :
    |figureEightProd a N (figureEightIndex a N)| - 2 ≤ |figureEightSum a N| ∧
      |figureEightSum a N| ≤ N * max 1 |figureEightProd a N (figureEightIndex a N)| := by
  have hpi := Real.pi_pos
  obtain ⟨hy0, hy1⟩ := pi_mul_abs_sub_one_mem ha
  obtain ⟨hθ1, hθ2⟩ := figureEightAngle_mem ha
  have hcosθ := cos_two_mul_figureEightAngle ha
  have hcosy := three_quarters_le_cos_two_mul hy0 hy1
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  have ha0 : 0 < a := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNr : (27 : ℝ) ≤ N := by exact_mod_cast hN
  set y := π * |a - 1| with hy
  set θ := figureEightAngle a with hθ
  set η := π * a / N with hη
  have hη0 : 0 < η := by positivity
  have hηN : η * N = π * a := by
    rw [hη]
    field_simp
  -- the step is small
  have hη1 : η ≤ π / 15 - π / 100 := by
    rw [hη, div_le_iff₀ hN0]
    nlinarith
  -- translation between indices and angles
  have hle : ∀ (x : ℝ) (i : ℕ), 0 ≤ x → (i + 1 ≤ ⌊x / η⌋₊ ↔ ((i : ℝ) + 1) * η ≤ x) := by
    intro x i hx
    rw [Nat.le_floor_iff (div_nonneg hx hη0.le), le_div_iff₀ hη0]
    push_cast
    rfl
  have hfac : ∀ i : ℕ, figureEightFactor a N (i + 1) =
      2 * cos (2 * y) - 2 * cos (2 * (((i : ℝ) + 1) * η)) := by
    intro i
    rw [figureEightFactor_eq]
    push_cast
    rfl
  have hpos : ∀ i : ℕ, 0 < ((i : ℝ) + 1) * η := fun i => by positivity
  have key := abs_sum_prod_bounds (fun i => figureEightFactor a N (i + 1)) N ⌊y / η⌋₊ ⌊θ / η⌋₊
    ⌊(π - θ) / η⌋₊ (min ⌊(π - y) / η⌋₊ (N - 1))
    (Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hη0.le))
    (Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hη0.le))
    (by
      rw [lt_min_iff]
      constructor
      · rw [Nat.lt_iff_add_one_le, Nat.le_floor_iff (div_nonneg (by linarith) hη0.le)]
        push_cast
        have h1 := Nat.floor_le (div_nonneg (by linarith : 0 ≤ π - θ) hη0.le)
        have h2 : (π - θ) / η + 1 ≤ (π - y) / η := by
          rw [← sub_nonneg]
          have : (π - y) / η - ((π - θ) / η + 1) = (θ - y - η) / η := by
            field_simp
            ring
          rw [this]
          exact div_nonneg (by linarith) hη0.le
        linarith
      · have h1 := Nat.floor_le (div_nonneg (by linarith : 0 ≤ π - θ) hη0.le)
        have h2 : (π - θ) / η + 2 ≤ N := by
          have e : (π - θ) / η = (π - θ) * N / (π * a) := by
            rw [hη]
            field_simp
          rw [e, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
          have h5 : (π - θ) * N ≤ 5 * π / 6 * N :=
            mul_le_mul_of_nonneg_right (by linarith) hN0.le
          have h6 : ((N : ℝ) - 2) * (π * (9 / 10)) ≤ ((N : ℝ) - 2) * (π * a) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hpi.le)
              (by linarith)
          have h7 : 0 ≤ π * ((N : ℝ) - 27) := mul_nonneg hpi.le (by linarith)
          nlinarith
        have h3 : (⌊(π - θ) / η⌋₊ : ℝ) + 2 ≤ N := by linarith
        have h4 : ⌊(π - θ) / η⌋₊ + 2 ≤ N := by exact_mod_cast h3
        omega)
    (by
      have := min_le_right ⌊(π - y) / η⌋₊ (N - 1)
      omega)
    (by
      -- first block
      intro i hi
      rw [Nat.lt_iff_add_one_le, hle y i hy0] at hi
      have h1 := cos_two_mul_le_of_abs_le (α := y) (t := ((i : ℝ) + 1) * η) (by linarith)
        (by rw [abs_of_pos (hpos i)]; exact hi)
      have h2 := Real.cos_le_one (2 * (((i : ℝ) + 1) * η))
      rw [hfac, abs_le]
      constructor <;> linarith)
    (by
      -- middle block
      intro i hi1 hi2
      rw [← not_lt, Nat.lt_iff_add_one_le, hle y i hy0, not_le] at hi1
      have hi3 : i + 1 ≤ ⌊(π - y) / η⌋₊ :=
        Nat.lt_iff_add_one_le.1 (lt_of_lt_of_le hi2 (min_le_left _ _))
      rw [hle (π - y) i (by linarith)] at hi3
      have h1 := cos_two_mul_le_of_le_of_le (α := y) (t := ((i : ℝ) + 1) * η) hy0 hi1.le hi3
      rw [hfac]
      linarith)
    (by
      intro i _ hi2
      rw [Nat.lt_iff_add_one_le, hle θ i (by linarith)] at hi2
      have h1 := cos_two_mul_le_of_abs_le (α := θ) (t := ((i : ℝ) + 1) * η) hθ2
        (by rw [abs_of_pos (hpos i)]; exact hi2)
      rw [hfac]
      linarith)
    (by
      intro i hi1 hi2
      rw [← not_lt, Nat.lt_iff_add_one_le, hle θ i (by linarith), not_le] at hi1
      rw [Nat.lt_iff_add_one_le, hle (π - θ) i (by linarith)] at hi2
      have h1 := cos_two_mul_le_of_le_of_le (α := θ) (t := ((i : ℝ) + 1) * η) (by linarith)
        hi1.le hi2
      rw [hfac]
      linarith)
    (by
      intro i hi1 hi2
      rw [← not_lt, Nat.lt_iff_add_one_le, hle (π - θ) i (by linarith), not_le] at hi1
      have hi3 : i + 1 ≤ ⌊(π - y) / η⌋₊ :=
        Nat.lt_iff_add_one_le.1 (lt_of_lt_of_le hi2 (min_le_left _ _))
      rw [hle (π - y) i (by linarith)] at hi3
      have h1 := cos_two_mul_le_of_abs_sub_pi_le (α := θ) (t := ((i : ℝ) + 1) * η) hθ2
        (by rw [abs_le]; constructor <;> linarith)
      rw [hfac]
      linarith)
    (by
      -- last block
      intro i hi1 hi2
      rw [min_le_iff] at hi1
      rcases hi1 with hi1 | hi1
      · rw [← not_lt, Nat.lt_iff_add_one_le, hle (π - y) i (by linarith), not_le] at hi1
        have hi3 : ((i : ℝ) + 1) * η < π + y := by
          have h3 : ((i : ℝ) + 1) < N := by exact_mod_cast hi2
          have h4 : ((i : ℝ) + 1) * η < N * η := mul_lt_mul_of_pos_right h3 hη0
          have h5 : a ≤ 1 + |a - 1| := by
            have := le_abs_self (a - 1)
            linarith
          have h6 : π * a ≤ π + y := by
            rw [hy]
            nlinarith
          linarith [mul_comm η (N : ℝ)]
        have h1 := cos_two_mul_le_of_abs_le (α := y) (t := ((i : ℝ) + 1) * η - π)
          (by linarith) (by rw [abs_le]; constructor <;> linarith)
        have e : cos (2 * (((i : ℝ) + 1) * η - π)) = cos (2 * (((i : ℝ) + 1) * η)) := by
          rw [mul_sub, Real.cos_sub_two_pi]
        rw [e] at h1
        have h2 := Real.cos_le_one (2 * (((i : ℝ) + 1) * η))
        rw [hfac, abs_le]
        constructor <;> linarith
      · omega)
  exact key

end VolumeConjecture

/-
The least displacement of a Möbius transformation of the upper half-plane.
-/
import Canon.Lemmas.Teichmuller.Moebius
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# The least displacement

For a matrix `M` of `SL(2, ℝ)` with entries `a b c d` and a point `z = x + i y`, with
`P = c (x² + y²) + (d - a) x - b`, the distance from `z` to `M z` satisfies
`4 cosh² (dist / 2) = (a + d)² + (P / y)²`. So its infimum is `2 arcosh (max 1 (|a + d| / 2))`.

* `Teichmuller.four_mul_cosh_half_dist_smul_sq`: the identity.
* `Teichmuller.sInf_range_dist_smul`: the infimum.
-/

open UpperHalfPlane
open scoped MatrixGroups

namespace Teichmuller

/-- The height above the invariant curve of `M`, divided by the height of the point. -/
noncomputable def axisDefect (M : SL(2, ℝ)) (z : ℍ) : ℝ :=
  (M 1 0 * (z.re ^ 2 + z.im ^ 2) + (M 1 1 - M 0 0) * z.re - M 0 1) / z.im

/-- The displacement of a point in terms of the trace. -/
theorem four_mul_cosh_half_dist_smul_sq (M : SL(2, ℝ)) (z : ℍ) :
    4 * Real.cosh (dist z (M • z) / 2) ^ 2 = (M 0 0 + M 1 1) ^ 2 + axisDefect M z ^ 2 := by
  have h2 : 4 * Real.cosh (dist z (M • z) / 2) ^ 2 = 2 * Real.cosh (dist z (M • z)) + 2 := by
    have h3 := Real.cosh_two_mul (dist z (M • z) / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h3
    have := Real.cosh_sq (dist z (M • z) / 2)
    linarith
  set D : ℂ := (M 1 0 : ℂ) * z + (M 1 1 : ℂ) with hD
  have hD0 : D ≠ 0 := sl2_denom_ne_zero M z
  have hN : 0 < Complex.normSq D := Complex.normSq_pos.2 hD0
  have him : (M • z).im = z.im / Complex.normSq D := by
    rw [← coe_im, sl2_smul_coe, ← hD, Complex.div_im, ← sub_div]
    congr 1
    have := sl2_det M
    simp [D]
    linear_combination z.im * this
  have hdiff : dist (z : ℂ) (M • z : ℍ) ^ 2 = Complex.normSq
      ((z : ℂ) * D - ((M 0 0 : ℂ) * z + (M 0 1 : ℂ))) / Complex.normSq D := by
    rw [Complex.dist_eq, Complex.sq_norm, sl2_smul_coe, ← hD, ← Complex.normSq_div]
    congr 1
    rw [eq_div_iff hD0, sub_mul, div_mul_cancel₀ _ hD0]
  have hnum : Complex.normSq ((z : ℂ) * D - ((M 0 0 : ℂ) * z + (M 0 1 : ℂ))) =
      (M 1 0 * (z.re ^ 2 + z.im ^ 2) + (M 1 1 - M 0 0) * z.re - M 0 1) ^ 2 +
        z.im ^ 2 * ((M 0 0 + M 1 1) ^ 2 - 4) := by
    have := sl2_det M
    simp [Complex.normSq_apply, D]
    linear_combination (-4) * z.im ^ 2 * this
  rw [h2, cosh_dist, hdiff, hnum, him, axisDefect]
  have := z.im_pos
  field_simp
  ring

/-- The hyperbolic cosine of half the displacement is at least one and at least half the trace. -/
theorem max_le_cosh_half_dist_smul (M : SL(2, ℝ)) (z : ℍ) :
    max 1 (|M 0 0 + M 1 1| / 2) ≤ Real.cosh (dist z (M • z) / 2) := by
  refine max_le (Real.one_le_cosh _) ?_
  have h := four_mul_cosh_half_dist_smul_sq M z
  rw [div_le_iff₀ two_pos]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  nlinarith [sq_nonneg (axisDefect M z)]

/-- Some points are moved by nearly the least amount. -/
theorem exists_cosh_half_dist_smul_le (M : SL(2, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : ℍ, Real.cosh (dist z (M • z) / 2) ≤ max 1 (|M 0 0 + M 1 1| / 2) + ε := by
  have hdet := sl2_det M
  set a := M 0 0
  set b := M 0 1
  set c := M 1 0
  set d := M 1 1
  -- a point where the defect is small enough
  have key : ∀ z : ℍ, (a + d) ^ 2 + axisDefect M z ^ 2 ≤ (2 * (max 1 (|a + d| / 2) + ε)) ^ 2 →
      Real.cosh (dist z (M • z) / 2) ≤ max 1 (|a + d| / 2) + ε := fun z hz => by
    have h := four_mul_cosh_half_dist_smul_sq M z
    have h1 : Real.cosh (dist z (M • z) / 2) ^ 2 ≤ (max 1 (|a + d| / 2) + ε) ^ 2 := by
      rw [mul_pow] at hz
      linarith
    exact (pow_le_pow_iff_left₀ (Real.cosh_pos _).le
      (add_nonneg (zero_le_one.trans (le_max_left _ _)) hε.le) two_ne_zero).1 h1
  have h1 : (1 : ℝ) ≤ max 1 (|a + d| / 2) := le_max_left _ _
  have ht : |a + d| ≤ 2 * max 1 (|a + d| / 2) := by linarith [le_max_right 1 (|a + d| / 2)]
  have ht2 : (a + d) ^ 2 + 4 * ε ^ 2 ≤ (2 * (max 1 (|a + d| / 2) + ε)) ^ 2 := by
    nlinarith [sq_abs (a + d), abs_nonneg (a + d)]
  have hval : ∀ (x y : ℝ) (hy : 0 < y), axisDefect M ⟨⟨x, y⟩, hy⟩ =
      (c * (x ^ 2 + y ^ 2) + (d - a) * x - b) / y := fun _ _ _ => rfl
  rcases eq_or_ne c 0 with hc | hc
  · rw [hc, mul_zero, sub_zero] at hdet
    rcases eq_or_ne d a with hda | hda
    · have hy : (0 : ℝ) < |b| / ε + 1 := by positivity
      refine ⟨⟨⟨0, |b| / ε + 1⟩, hy⟩, key _ ?_⟩
      rw [hval, hc, hda]
      have h3 : |b| ≤ ε * (|b| / ε + 1) := by
        rw [mul_add, mul_div_cancel₀ _ hε.ne', mul_one]
        linarith
      have h4 : ((0 * ((0 : ℝ) ^ 2 + (|b| / ε + 1) ^ 2) + (a - a) * 0 - b) / (|b| / ε + 1)) ^ 2 ≤
          ε ^ 2 := by
        rw [div_pow, div_le_iff₀ (by positivity), ← mul_pow]
        refine sq_le_sq.2 ?_
        rw [zero_mul, mul_zero, zero_add, zero_sub, abs_neg, abs_of_pos (mul_pos hε hy)]
        exact h3
      rw [hda] at ht2
      nlinarith
    · refine ⟨⟨⟨b / (d - a), 1⟩, one_pos⟩, key _ ?_⟩
      rw [hval, hc, zero_mul, zero_add, mul_div_cancel₀ _ (sub_ne_zero.2 hda), sub_self, zero_div]
      nlinarith
  · set x := (a - d) / (2 * c) with hx
    set e := ((a + d) ^ 2 - 4) / (4 * c ^ 2) with he
    have hP : ∀ y : ℝ, c * (x ^ 2 + y ^ 2) + (d - a) * x - b = c * (y ^ 2 - e) := fun y => by
      rw [hx, he]
      field_simp
      linear_combination 16 * hdet
    rcases lt_trichotomy e 0 with hneg | hzero | hpos
    · refine ⟨⟨⟨x, √(-e)⟩, Real.sqrt_pos.2 (by linarith)⟩, key _ ?_⟩
      have h0 : axisDefect M ⟨⟨x, √(-e)⟩, Real.sqrt_pos.2 (by linarith)⟩ =
          c * (-e - e) / √(-e) := by
        show (c * (x ^ 2 + √(-e) ^ 2) + (d - a) * x - b) / √(-e) = _
        rw [hP, Real.sq_sqrt (by linarith)]
      have h2 : (c * (-e - e) / √(-e)) ^ 2 = 4 * c ^ 2 * -e := by
        have he0 : -e ≠ 0 := by linarith
        rw [div_pow, Real.sq_sqrt (by linarith)]
        field_simp
        ring
      rw [h0, h2, he]
      field_simp
      nlinarith
    · set y := ε / |c|
      have hy : 0 < y := div_pos hε (abs_pos.2 hc)
      refine ⟨⟨⟨x, y⟩, hy⟩, key _ ?_⟩
      have h0 : axisDefect M ⟨⟨x, y⟩, hy⟩ = c * y := by
        show (c * (x ^ 2 + y ^ 2) + (d - a) * x - b) / y = _
        rw [hP, hzero, sub_zero]
        field_simp
      have h2 : (c * y) ^ 2 = ε ^ 2 := by
        rw [mul_pow, div_pow, sq_abs]
        field_simp
      rw [h0, h2]
      nlinarith
    · refine ⟨⟨⟨x, √e⟩, Real.sqrt_pos.2 hpos⟩, key _ ?_⟩
      have h0 : axisDefect M ⟨⟨x, √e⟩, Real.sqrt_pos.2 hpos⟩ = 0 := by
        show (c * (x ^ 2 + √e ^ 2) + (d - a) * x - b) / √e = _
        rw [hP, Real.sq_sqrt hpos.le, sub_self, mul_zero, zero_div]
      rw [h0]
      nlinarith

/-- **The least displacement** of a Möbius transformation. -/
theorem sInf_range_dist_smul (M : SL(2, ℝ)) :
    sInf (Set.range fun z : ℍ => dist z (M • z)) =
      2 * Real.arcosh (max 1 (|M 0 0 + M 1 1| / 2)) := by
  set m := max 1 (|M 0 0 + M 1 1| / 2)
  have hm : 1 ≤ m := le_max_left _ _
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt (Set.range_nonempty _) ?_ fun w hw => ?_
  · rintro _ ⟨z, rfl⟩
    have h := max_le_cosh_half_dist_smul M z
    have h2 := (Real.arcosh_le_arcosh (zero_lt_one.trans_le hm) (Real.cosh_pos _)).2 h
    rw [Real.arcosh_cosh (by positivity)] at h2
    linarith
  · have hw0 : 0 ≤ w / 2 := by linarith [Real.arcosh_nonneg hm]
    have hlt : m < Real.cosh (w / 2) := by
      rw [← Real.cosh_arcosh hm]
      exact Real.cosh_strictMonoOn (Real.arcosh_nonneg hm) hw0 (by linarith)
    obtain ⟨z, hz⟩ := exists_cosh_half_dist_smul_le M (half_pos (sub_pos.2 hlt))
    refine ⟨_, ⟨z, rfl⟩, ?_⟩
    by_contra hge
    have h3 : Real.cosh (w / 2) ≤ Real.cosh (dist z (M • z) / 2) :=
      Real.cosh_strictMonoOn.monotoneOn hw0 (show (0 : ℝ) ≤ _ by positivity)
        (by linarith [not_lt.1 hge])
    linarith [hz.trans' h3]

end Teichmuller

/-
Alternating sums as contour integrals, and moving a horizontal path of integration to a graph.
-/
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Alternating sums as contour integrals

The alternating sum of the values of a holomorphic `F` at the integers of an interval is
`(2πi)⁻¹` times the integral of `π F(z) / sin (π z)` round a rectangle.  A horizontal path of
integration can be moved to a nearby chain of segments along any continuous graph above the axis.
-/

noncomputable section

open Complex MeasureTheory Set Filter Topology intervalIntegral
open scoped Real

namespace SixJ

/-- The integral round the rectangle `[x₁, x₂] × [-Y, Y]`, anticlockwise. -/
def rectBoundary (f : ℂ → ℂ) (x₁ x₂ Y : ℝ) : ℂ :=
  (∫ x in x₁..x₂, f (x + (-Y : ℝ) * I)) - (∫ x in x₁..x₂, f (x + Y * I)) +
    I * (∫ y in -Y..Y, f (x₂ + y * I)) - I * ∫ y in -Y..Y, f (x₁ + y * I)

theorem rectBoundary_inv {Y : ℝ} (hY : 0 < Y) (n : ℝ) :
    rectBoundary (fun z => (z - n)⁻¹) (n - 1 / 2) (n + 1 / 2) Y = 2 * π * I := by
  have hne : ∀ x : ℝ, (x : ℂ) + (Y : ℂ) * I ≠ 0 := fun x h => by
    simpa [hY.ne'] using congrArg im h
  have hne' : ∀ x : ℝ, (x : ℂ) - (Y : ℂ) * I ≠ 0 := fun x h => by
    simpa [hY.ne'] using congrArg im h
  have hv : ∀ y : ℝ, ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I ≠ 0 := fun y h => by
    simpa using congrArg re h
  have hv' : ∀ y : ℝ, ((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I ≠ 0 := fun y h => by
    simpa using congrArg re h
  have hatan : ∀ c u : ℝ, 0 < c →
      ∫ x in -u..u, c / (x ^ 2 + c ^ 2) = 2 * Real.arctan (u / c) := fun c u hc => by
    have h := intervalIntegral.integral_comp_div (a := -u) (b := u)
      (fun t : ℝ => (1 + t ^ 2)⁻¹) hc.ne'
    rw [integral_inv_one_add_sq, neg_div, Real.arctan_neg, smul_eq_mul] at h
    have e : ∀ x : ℝ, c / (x ^ 2 + c ^ 2) = c⁻¹ * (1 + (x / c) ^ 2)⁻¹ := fun x => by
      field_simp
      ring
    simp only [e, intervalIntegral.integral_const_mul, h]
    field_simp
    ring
  have cont : ∀ g : ℝ → ℂ, (∀ x, g x ≠ 0) → Continuous g →
      ∀ a b : ℝ, IntervalIntegrable (fun x => (g x)⁻¹) volume a b :=
    fun g hg hc a b => (hc.inv₀ hg).intervalIntegrable a b
  rw [rectBoundary, add_sub_assoc, ← mul_sub]
  have eh : ((∫ x in (n - 1 / 2)..(n + 1 / 2), ((x : ℂ) + (-Y : ℝ) * I - n)⁻¹) -
      ∫ x in (n - 1 / 2)..(n + 1 / 2), ((x : ℂ) + Y * I - n)⁻¹) =
      ((4 * Real.arctan (1 / (2 * Y)) : ℝ) : ℂ) * I := by
    have s1 : ∀ Z : ℂ, (∫ x in (n - 1 / 2)..(n + 1 / 2), ((x : ℂ) + Z - n)⁻¹) =
        ∫ x in (-1 / 2 : ℝ)..(1 / 2), ((x : ℂ) + Z)⁻¹ := fun Z => by
      have h := intervalIntegral.integral_comp_sub_right (a := n - 1 / 2) (b := n + 1 / 2)
        (fun x : ℝ => ((x : ℂ) + Z)⁻¹) n
      convert h using 3 with x <;> push_cast <;> ring
    rw [s1, s1, ← intervalIntegral.integral_sub
      (cont _ (fun x => by simpa [sub_eq_add_neg] using hne' x)
      (by fun_prop) _ _) (cont _ hne (by fun_prop) _ _)]
    have e : ∀ x : ℝ, ((x : ℂ) + (-Y : ℝ) * I)⁻¹ - ((x : ℂ) + Y * I)⁻¹ =
        (2 * I) * ((Y / (x ^ 2 + Y ^ 2) : ℝ) : ℂ) := fun x => by
      have h2 : ((x : ℂ) ^ 2 + (Y : ℂ) ^ 2) ≠ 0 := by
        norm_cast
        positivity
      have := hne x
      have := hne' x
      push_cast
      rw [neg_mul, ← sub_eq_add_neg]
      field_simp
      linear_combination (2 * (Y : ℂ) ^ 3 * I) * I_sq
    simp only [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, hatan Y (1 / 2) hY, div_div]
    push_cast
    ring
  have ev : ((∫ y in -Y..Y, (((n + 1 / 2 : ℝ) : ℂ) + y * I - n)⁻¹) -
      ∫ y in -Y..Y, (((n - 1 / 2 : ℝ) : ℂ) + y * I - n)⁻¹) =
      ((4 * Real.arctan (2 * Y) : ℝ) : ℂ) := by
    have a1 : ∀ y : ℝ, ((n + 1 / 2 : ℝ) : ℂ) + y * I - n = ((1 / 2 : ℝ) : ℂ) + y * I := fun y => by
      push_cast; ring
    have a2 : ∀ y : ℝ, ((n - 1 / 2 : ℝ) : ℂ) + y * I - n = ((-1 / 2 : ℝ) : ℂ) + y * I := fun y => by
      push_cast; ring
    simp only [a1, a2]
    rw [← intervalIntegral.integral_sub (cont _ hv (by fun_prop) _ _) (cont _ hv'
        (by fun_prop) _ _)]
    have e : ∀ y : ℝ, (((1 / 2 : ℝ) : ℂ) + y * I)⁻¹ - (((-1 / 2 : ℝ) : ℂ) + y * I)⁻¹ =
        2 * (((1 / 2) / (y ^ 2 + (1 / 2) ^ 2) : ℝ) : ℂ) := fun y => by
      have hab : (((1 / 2 : ℝ) : ℂ) + y * I) * (((-1 / 2 : ℝ) : ℂ) + y * I) =
          -((y ^ 2 + (1 / 2) ^ 2 : ℝ) : ℂ) := by
        push_cast
        linear_combination (y : ℂ) ^ 2 * I_sq
      have h2 : (0 : ℝ) < y ^ 2 + (1 / 2) ^ 2 := by positivity
      have h2' : ((y ^ 2 + (1 / 2) ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h2.ne'
      rw [inv_sub_inv (hv y) (hv' y), hab, ofReal_div]
      push_cast at h2' ⊢
      field_simp
      ring
    simp only [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    rw [hatan (1 / 2) Y (by norm_num), show Y / (1 / 2) = 2 * Y by ring]
    push_cast
    ring
  rw [eh, ev]
  have h := Real.arctan_inv_of_pos (by positivity : 0 < 2 * Y)
  rw [← one_div] at h
  rw [h]
  push_cast
  ring

theorem continuous_pi_mul_sin : Continuous fun w : ℂ => Complex.sin (π * w) :=
  Complex.continuous_sin.comp (continuous_const.mul continuous_id)

theorem sin_pi_mul_ne_zero_of_im_ne_zero {z : ℂ} (h : z.im ≠ 0) :
    Complex.sin (π * z) ≠ 0 := fun hs => by
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 hs
  apply h
  have h2 := congrArg im hk
  simp [Complex.mul_im] at h2
  exact h2

/-- The integral of `π F(z) / sin (π z)` round the unit rectangle about the integer `n`. -/
theorem rectBoundary_unit {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    {n : ℤ} {Y : ℝ} (hY : 0 < Y)
    (hsub : (Icc ((n : ℝ) - 1 / 2) (n + 1 / 2)) ×ℂ (Icc (-Y) Y) ⊆ U) :
    rectBoundary (fun z => π * F z / Complex.sin (π * z)) (n - 1 / 2) (n + 1 / 2) Y =
      2 * π * I * ((-1) ^ n * F n) := by
  set R := (Icc ((n : ℝ) - 1 / 2) (n + 1 / 2)) ×ℂ (Icc (-Y) Y)
  have hnR : (n : ℂ) ∈ R := ⟨⟨by simp, by simp⟩, ⟨by simp [hY.le], by simp [hY.le]⟩⟩
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  set s : ℂ → ℂ := fun w => Complex.sin (π * w) / π
  have hsn : s n = 0 := by simp [s, mul_comm (π : ℂ), Complex.sin_int_mul_pi]
  have hs : Differentiable ℂ s :=
    (Complex.differentiable_sin.comp (differentiable_id.const_mul (π : ℂ))).div_const _
  have hzero : ∀ z ∈ R, Complex.sin (π * z) = 0 → z = n := fun z hz h => by
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h
    have hzk : z = k := mul_left_cancel₀ hπ (by rw [hk]; ring)
    subst hzk
    obtain ⟨⟨h1, h2⟩, -⟩ := hz
    simp at h1 h2
    have : |((k - n : ℤ) : ℝ)| < 1 := by
      push_cast
      rw [abs_lt]
      constructor <;> linarith
    rw [← Int.cast_abs] at this
    have h0 : |k - n| < 1 := by exact_mod_cast this
    rw [abs_lt] at h0
    rw [show k = n by omega]
  have hd0 : dslope s n (n : ℂ) = (-1) ^ n := by
    rw [dslope_same]
    have := ((Complex.hasDerivAt_sin ((π : ℂ) * n)).comp (n : ℂ)
      ((hasDerivAt_id (n : ℂ)).const_mul (π : ℂ))).div_const (π : ℂ)
    rw [show deriv s n = _ from this.deriv, mul_one, mul_div_cancel_right₀ _ hπ]
    rw [show (π : ℂ) * n = ((n * π : ℝ) : ℂ) by push_cast; ring, ← ofReal_cos,
      Real.cos_int_mul_pi]
    push_cast
    rfl
  have hdne : ∀ z ∈ R, dslope s n z ≠ 0 := fun z hz => by
    rcases eq_or_ne z n with rfl | hzn
    · rw [hd0]
      exact zpow_ne_zero _ (by norm_num)
    · rw [dslope_of_ne _ hzn, slope_def_field, hsn, sub_zero]
      exact div_ne_zero (div_ne_zero (fun h => hzn (hzero z hz h)) hπ) (sub_ne_zero.2 hzn)
  set V := U ∩ {z | dslope s n z ≠ 0}
  have hds : Differentiable ℂ (dslope s n) := fun z =>
    ((Complex.differentiableOn_dslope (s := univ) univ_mem).2 hs.differentiableOn).differentiableAt
      univ_mem
  have hV : IsOpen V := hU.inter (isOpen_ne_fun hds.continuous continuous_const)
  have hRV : R ⊆ V := fun z hz => ⟨hsub hz, hdne z hz⟩
  set H : ℂ → ℂ := fun z => F z / dslope s n z
  have hH : DifferentiableOn ℂ H V :=
    (hF.mono inter_subset_left).div hds.differentiableOn fun z hz => hz.2
  have hK : DifferentiableOn ℂ (dslope H n) V :=
    (Complex.differentiableOn_dslope (hV.mem_nhds (hRV hnR))).2 hH
  have hzero' := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (dslope H n)
    ⟨(n : ℝ) - 1 / 2, -Y⟩ ⟨n + 1 / 2, Y⟩ (hK.mono fun z hz => hRV (by
      rw [uIcc_of_le (by linarith : (n : ℝ) - 1 / 2 ≤ n + 1 / 2),
        uIcc_of_le (by linarith : -Y ≤ Y)] at hz
      exact hz))
  simp only [smul_eq_mul] at hzero'
  have key : ∀ z ∈ R, z ≠ n →
      π * F z / Complex.sin (π * z) = dslope H n z + H n * (z - n)⁻¹ := fun z hz hzn => by
    have hsz : Complex.sin (π * z) ≠ 0 := fun h => hzn (hzero z hz h)
    rw [dslope_of_ne _ hzn, slope_def_field]
    have e : H z = F z * (z - n) * π / Complex.sin (π * z) := by
      simp only [H]
      rw [dslope_of_ne _ hzn, slope_def_field, hsn, sub_zero]
      simp only [s]
      field_simp
    have := sub_ne_zero.2 hzn
    rw [e]
    field_simp
    ring
  have hint : ∀ (γ : ℝ → ℂ) (a b : ℝ), Continuous γ → a ≤ b →
      (∀ t ∈ Icc a b, γ t ∈ R ∧ γ t ≠ n) →
      ∫ t in a..b, π * F (γ t) / Complex.sin (π * γ t) =
        (∫ t in a..b, dslope H n (γ t)) + H n * ∫ t in a..b, (γ t - n)⁻¹ :=
            fun γ a b hγ hab hm => by
    have i1 : IntervalIntegrable (fun t => dslope H n (γ t)) volume a b :=
      (hK.continuousOn.comp hγ.continuousOn fun t ht =>
        hRV (hm t (uIcc_of_le hab ▸ ht)).1).intervalIntegrable
    have i2 : IntervalIntegrable (fun t => (γ t - n)⁻¹) volume a b :=
      ((hγ.sub continuous_const).continuousOn.inv₀ fun t ht =>
        sub_ne_zero.2 (hm t (uIcc_of_le hab ▸ ht)).2).intervalIntegrable
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add i1 (i2.const_mul _)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    exact key _ (hm t ht).1 (hm t ht).2
  have hY' : -Y ≤ Y := by linarith
  have hx' : (n : ℝ) - 1 / 2 ≤ n + 1 / 2 := by linarith
  have hmem : ∀ x y : ℝ, x ∈ Icc ((n : ℝ) - 1 / 2) (n + 1 / 2) → y ∈ Icc (-Y) Y →
      (x : ℂ) + y * I ∈ R := fun x y hx hy => ⟨by simpa using hx, by simpa using hy⟩
  have hne : ∀ x y : ℝ, y ≠ 0 ∨ x ≠ n → (x : ℂ) + y * I ≠ n := fun x y h e => by
    rcases h with h | h
    · exact h (by simpa using congrArg im e)
    · exact h (by simpa using congrArg re e)
  have hr := rectBoundary_inv hY (n : ℝ)
  rw [rectBoundary] at hr
  push_cast at hr
  rw [rectBoundary, hint (fun x : ℝ => (x : ℂ) + (-Y : ℝ) * I) _ _ (by fun_prop) hx'
      fun x hx => ⟨hmem x (-Y) hx (left_mem_Icc.2 hY'), hne x (-Y) (Or.inl (by linarith))⟩,
    hint (fun x : ℝ => (x : ℂ) + (Y : ℝ) * I) _ _ (by fun_prop) hx'
      fun x hx => ⟨hmem x Y hx (right_mem_Icc.2 hY'), hne x Y (Or.inl hY.ne')⟩,
    hint (fun y : ℝ => (((n : ℝ) + 1 / 2 : ℝ) : ℂ) + y * I) _ _ (by fun_prop) hY'
      fun y hy => ⟨hmem _ y (right_mem_Icc.2 hx') hy, hne _ y (Or.inr (by linarith))⟩,
    hint (fun y : ℝ => (((n : ℝ) - 1 / 2 : ℝ) : ℂ) + y * I) _ _ (by fun_prop) hY'
      fun y hy => ⟨hmem _ y (left_mem_Icc.2 hx') hy, hne _ y (Or.inr (by linarith))⟩]
  have hHn : H n = (-1) ^ n * F n := by
    simp only [H, hd0]
    rw [div_eq_iff (zpow_ne_zero _ (by norm_num)), mul_comm, ← mul_assoc, ← zpow_add₀ (by norm_num),
      ← two_mul, zpow_mul]
    simp
  rw [← hHn]
  simp only [ofReal_intCast, ofReal_sub, ofReal_add, ofReal_neg, ofReal_div, ofReal_one,
    ofReal_ofNat] at *
  linear_combination hzero' + (H n) * hr

/-- **The alternating sum as a contour integral.** -/
theorem sum_neg_one_zpow_mul_eq {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) {a : ℤ} {Y : ℝ} (hY : 0 < Y) (m : ℕ)
    (hsub : (Icc ((a : ℝ) - 1 / 2) (a + m - 1 / 2)) ×ℂ (Icc (-Y) Y) ⊆ U) :
    2 * π * I * ∑ i ∈ Finset.range m, (-1) ^ (a + i) * F (a + i : ℤ) =
      rectBoundary (fun z => π * F z / Complex.sin (π * z)) (a - 1 / 2) (a + m - 1 / 2) Y := by
  induction m with
  | zero => simp [rectBoundary]
  | succ m ih =>
    have hm : (a : ℝ) + m - 1 / 2 ≤ a + (m + 1 : ℕ) - 1 / 2 := by push_cast; linarith
    have h0 : (a : ℝ) - 1 / 2 ≤ a + m - 1 / 2 := by linarith [m.cast_nonneg (α := ℝ)]
    rw [Finset.sum_range_succ, mul_add, ih ((reProdIm_subset_iff'.2
      (Or.inl ⟨Icc_subset_Icc_right hm, subset_rfl⟩)).trans hsub)]
    have hu := rectBoundary_unit hU hF (n := a + m) hY ((reProdIm_subset_iff'.2
      (Or.inl ⟨Icc_subset_Icc (by push_cast; linarith) (by push_cast; linarith), subset_rfl⟩)).trans
      hsub)
    rw [← hu]
    set G : ℂ → ℂ := fun z => π * F z / Complex.sin (π * z)
    have hi : ∀ (Z : ℝ), Z ≠ 0 → Z ∈ Icc (-Y) Y → ∀ x₁ x₂ : ℝ, (a : ℝ) - 1 / 2 ≤ x₁ → x₁ ≤ x₂ →
        x₂ ≤ a + (m + 1 : ℕ) - 1 / 2 →
        IntervalIntegrable (fun x : ℝ => G (x + Z * I)) volume x₁ x₂ :=
      fun Z hZ hZY x₁ x₂ h₁ h₁₂ h₂ => by
        refine ContinuousOn.intervalIntegrable fun x hx => ?_
        rw [uIcc_of_le h₁₂] at hx
        have hz : (x : ℂ) + Z * I ∈ U := by
          refine hsub ⟨?_, by simpa using hZY⟩
          show ((x : ℂ) + Z * I).re ∈ Icc ((a : ℝ) - 1 / 2) (a + (m + 1 : ℕ) - 1 / 2)
          rw [show ((x : ℂ) + Z * I).re = x by simp]
          exact ⟨h₁.trans hx.1, hx.2.trans h₂⟩
        have hs : Complex.sin (π * ((x : ℂ) + Z * I)) ≠ 0 :=
          sin_pi_mul_ne_zero_of_im_ne_zero (by simpa using hZ)
        have hF' := ((hF.differentiableAt (hU.mem_nhds hz)).continuousAt.comp
          (f := fun x : ℝ => (x : ℂ) + Z * I) (by fun_prop) : ContinuousAt _ x)
        exact ((continuousAt_const.mul hF').div
          (continuous_pi_mul_sin.continuousAt.comp (f := fun x : ℝ => (x : ℂ) + Z * I)
            (by fun_prop)) hs).continuousWithinAt
    have e1 : ((a + m : ℤ) : ℝ) - 1 / 2 = a + m - 1 / 2 := by push_cast; ring
    have e2 : ((a + m : ℤ) : ℝ) + 1 / 2 = a + (m + 1 : ℕ) - 1 / 2 := by push_cast; ring
    rw [e1, e2]
    simp only [rectBoundary]
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hi (-Y) (by linarith) (left_mem_Icc.2 (by linarith)) _ _ le_rfl h0 hm)
        (hi (-Y) (by linarith) (left_mem_Icc.2 (by linarith)) _ _ h0 hm le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hi Y hY.ne' (right_mem_Icc.2 (by linarith)) _ _ le_rfl h0 hm)
        (hi Y hY.ne' (right_mem_Icc.2 (by linarith)) _ _ h0 hm le_rfl)]
    simp only [G]
    ring

/-- Moving a horizontal path at height `η` to the graph of a continuous positive function: the
difference is bounded by a constant times the bound of the integrand near the graph. -/
theorem exists_norm_horizontal_le {a b η : ℝ} (hab : a ≤ b) (hη : 0 < η) {c : ℝ → ℝ}
    (hc : ContinuousOn c (Icc a b)) (hpos : ∀ x ∈ Icc a b, 0 < c x) {U : Set ℂ} (hU : IsOpen U)
    (hgraph : ∀ x ∈ Icc a b, (x : ℂ) + c x * I ∈ U) :
    ∃ C, 0 ≤ C ∧ ∀ G : ℂ → ℂ, DifferentiableOn ℂ G (Icc a b ×ℂ Ioi 0) →
      ∀ M, (∀ z ∈ U ∩ (Icc a b ×ℂ Ioi 0), ‖G z‖ ≤ M) →
        ‖(∫ x in a..b, G (x + η * I)) + I * (∫ y in η..c b, G (b + y * I)) -
          I * ∫ y in η..c a, G (a + y * I)‖ ≤ C * M := by
  set K := (fun x : ℝ => (x : ℂ) + c x * I) '' Icc a b
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn
    ((continuous_ofReal.continuousOn).add ((continuous_ofReal.comp_continuousOn hc).mul
      continuousOn_const))
  obtain ⟨r, hr, hrU⟩ := hK.exists_thickening_subset_open hU (by
    rintro _ ⟨x, hx, rfl⟩
    exact hgraph x hx)
  obtain ⟨δ, hδ, hδc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) (r / 2) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / min δ (r / 2))
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (by linarith) (by positivity)) hN
  set x : ℕ → ℝ := fun i => a + (b - a) * (i / N)
  have hxI : ∀ i ≤ N, x i ∈ Icc a b := fun i hi => by
    have h1 : (i : ℝ) / N ≤ 1 := (div_le_one hN0).2 (by exact_mod_cast hi)
    have h2 : 0 ≤ (i : ℝ) / N := by positivity
    constructor <;> simp only [x] <;> nlinarith
  have hstep : ∀ i, x i ≤ x (i + 1) ∧ x (i + 1) - x i < min δ (r / 2) := fun i => by
    have e : x (i + 1) - x i = (b - a) / N := by simp only [x]; push_cast; ring
    refine ⟨by linarith [div_nonneg (by linarith : 0 ≤ b - a) hN0.le], e ▸ ?_⟩
    rw [div_lt_iff₀ (by positivity)] at hN
    rw [div_lt_iff₀ hN0]
    linarith
  refine ⟨∑ i ∈ Finset.range N, ((x (i + 1) - x i) + |c (x (i + 1)) - c (x i)|),
    Finset.sum_nonneg fun i _ => add_nonneg (by linarith [(hstep i).1]) (abs_nonneg _),
    fun G hG M hM => ?_⟩
  set E : ℝ → ℂ := fun t => (∫ s in a..t, G (s + η * I)) + I * ∫ y in η..c t, G (t + y * I)
  have hcontH : ∀ {y : ℝ}, 0 < y → ∀ {s t : ℝ}, s ∈ Icc a b → t ∈ Icc a b →
      IntervalIntegrable (fun u : ℝ => G (u + y * I)) volume s t := fun {y} hy {s t} hs ht =>
    (hG.continuousOn.comp (by fun_prop) fun u hu =>
      ⟨by simpa using uIcc_subset_Icc hs ht hu, by simpa using hy⟩).intervalIntegrable
  have hcontV : ∀ {t : ℝ}, t ∈ Icc a b → ∀ {y z : ℝ}, 0 < y → 0 < z →
      IntervalIntegrable (fun u : ℝ => G (t + u * I)) volume y z := fun {t} ht {y z} hy hz =>
    (hG.continuousOn.comp (by fun_prop) fun u hu =>
      ⟨by simpa using ht, by simpa using (lt_min hy hz).trans_le hu.1⟩).intervalIntegrable
  have hdiff : ∀ i, i < N →
      ‖E (x (i + 1)) - E (x i)‖ ≤ ((x (i + 1) - x i) + |c (x (i + 1)) - c (x i)|) * M := by
    intro i hi
    have hp := hxI i hi.le
    have hq := hxI (i + 1) hi
    obtain ⟨hpq, hlt⟩ := hstep i
    set p := x i
    set q := x (i + 1)
    have hcq : |c q - c p| < r / 2 := hδc q hq p hp (by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      exact hlt.trans_le (min_le_left _ _))
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
      ⟨p, η⟩ ⟨q, c p⟩ (hG.mono fun z hz => ⟨uIcc_subset_Icc hp hq hz.1,
        (lt_min hη (hpos p hp)).trans_le hz.2.1⟩)
    simp only [smul_eq_mul] at hrect
    have e : E q - E p = (∫ s in p..q, G (s + c p * I)) + I * ∫ y in (c p)..(c q), G (q + y * I) :=
        by
      simp only [E]
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcontH hη (left_mem_Icc.2 hab) hp) (hcontH hη hp hq),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hcontV hq hη (hpos p hp)) (hcontV hq (hpos p hp) (hpos q hq))]
      linear_combination hrect
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, one_mul, add_mul, mul_comm (q - p), mul_comm |c q - c p|]
    refine add_le_add ((intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_).trans_eq
      (by rw [abs_of_nonneg (by linarith)])) ?_
    · rw [uIoc_of_le hpq] at hs
      refine hM _ ⟨hrU (Metric.mem_thickening_iff.2 ⟨(p : ℂ) + c p * I, ⟨p, hp, rfl⟩, ?_⟩),
        ⟨by simpa using Icc_subset_Icc hp.1 hq.2 ⟨hs.1.le, hs.2⟩, by simpa using hpos p hp⟩⟩
      rw [dist_add_right, Complex.dist_eq, ← ofReal_sub, norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hs.1])]
      linarith [hs.2, min_le_right δ (r / 2)]
    · refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
      have hy' := uIoc_subset_uIcc hy
      refine hM _ ⟨hrU (Metric.mem_thickening_iff.2 ⟨(p : ℂ) + c p * I, ⟨p, hp, rfl⟩, ?_⟩),
        ⟨by simpa using hq, by simpa using (lt_min (hpos p hp) (hpos q hq)).trans_le hy'.1⟩⟩
      refine lt_of_le_of_lt (dist_triangle _ ((q : ℂ) + c p * I) _) ?_
      have h1 : dist ((q : ℂ) + y * I) ((q : ℂ) + c p * I) ≤ |c q - c p| := by
        rw [dist_add_left, Complex.dist_eq, ← sub_mul, ← ofReal_sub, norm_mul, norm_I, mul_one,
          norm_real, Real.norm_eq_abs]
        exact abs_sub_left_of_mem_uIcc hy'
      have h2 : dist ((q : ℂ) + c p * I) ((p : ℂ) + c p * I) = q - p := by
        rw [dist_add_right, Complex.dist_eq, ← ofReal_sub, norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith)]
      linarith [min_le_right δ (r / 2)]
  have hx0 : x 0 = a := by simp [x]
  have hxN : x N = b := by simp [x, hN0.ne']
  have := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => hdiff i (Finset.mem_range.1 hi))
  rw [Finset.sum_range_sub (fun i => E (x i)), ← Finset.sum_mul, hx0, hxN] at this
  refine le_of_eq_of_le (congrArg norm ?_) this
  simp [E]

end SixJ

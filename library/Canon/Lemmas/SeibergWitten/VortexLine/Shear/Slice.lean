/-
Slices of solutions in a tube whose flow has a shear.
-/
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Plane
import Canon.Lemmas.SeibergWitten.PlaneVortex.DiscIntegral
import Canon.Lemmas.SeibergWitten.VortexLine.Shear.Identity

/-!
# Slices of solutions in a tube with a shear

The fields of a solution in a tube at one time, with bounds in which `θ` is small, and the error
terms of the energy identity.

## Main definition

* `SeibergWitten.VortexLine.IsShearSlice`: the slices.

## Main results

* `SeibergWitten.VortexLine.IsShearSlice.norm_error_le`: the small terms of the identity.
* `SeibergWitten.VortexLine.IsShearSlice.norm_integral_electricField_le`,
  `SeibergWitten.VortexLine.IsShearSlice.norm_integral_timeDerivative_le`: the boundary terms.
-/

open Complex Set Metric MeasureTheory SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexLine

/-- The fields `S, q, α, b` of a solution in a tube with the shear `c`, with their derivatives
`q', α', b'` along the line, at one time: the equations on a disc, and bounds. -/
structure IsShearSlice (κ c ρ R B θ : ℝ) (S : ℂ → ℝ) (q α b q' α' b' : ℂ → ℂ) : Prop where
  contDiff_line : ContDiff ℝ ∞ S
  contDiff_connection : ContDiff ℝ ∞ q
  contDiff_first : ContDiff ℝ ∞ α
  contDiff_second : ContDiff ℝ ∞ b
  contDiff_connection' : ContDiff ℝ ∞ q'
  contDiff_first' : ContDiff ℝ ∞ α'
  contDiff_second' : ContDiff ℝ ∞ b'
  electricField_eq (z : ℂ) (hz : ‖z‖ < 2 * R) : electricField S q' z =
    -(2 * κ * conj (α z) * b z) - I * c * conj z * (2 * (wirtinger q z).im : ℝ)
  curvature_eq (z : ℂ) (hz : ‖z‖ < 2 * R) :
    2 * (wirtinger q z).im = κ * (1 - ‖α z‖ ^ 2 + ‖b z‖ ^ 2 / ρ ^ 2)
  timeDerivative_first (z : ℂ) (hz : ‖z‖ < 2 * R) : timeDerivative S α α' z =
    -(I * del q b z) - along q α (c * conj z) z
  timeDerivative_second (z : ℂ) (hz : ‖z‖ < 2 * R) : timeDerivative S b b' z =
    -(I * ρ ^ 2 * dbar q α z) - along q b (c * conj z) z
  norm_first_le (z : ℂ) (hz : ‖z‖ < 2 * R) : ‖α z‖ ≤ B ∧ ‖del q α z‖ ≤ B
  norm_second_le (z : ℂ) (hz : ‖z‖ < 2 * R) : ‖b z‖ ≤ B ∧ ‖del q b z‖ ≤ B ∧ ‖dbar q b z‖ ≤ B
  abs_curvature_le (z : ℂ) (hz : ‖z‖ < 2 * R) : |2 * (wirtinger q z).im| ≤ B
  norm_dbar_le (z : ℂ) (hz : ‖z‖ < 2 * R) : ‖dbar q α z‖ ≤ θ
  norm_sq_div_le (z : ℂ) (hz : ‖z‖ < 2 * R) : ‖b z‖ ^ 2 / ρ ^ 2 ≤ θ
  norm_far_le (z : ℂ) (hz : R ≤ ‖z‖) (hz' : ‖z‖ < 2 * R) :
    ‖b z‖ ≤ θ ∧ ‖del q α z‖ ≤ θ ∧ |2 * (wirtinger q z).im| ≤ θ

variable {κ c ρ B R θ : ℝ} {S : ℂ → ℝ} {q α b q' α' b' : ℂ → ℂ} {z : ℂ}

namespace IsShearSlice

/-- The bound of the small terms is not negative. -/
theorem nonneg (h : IsShearSlice κ c ρ R B θ S q α b q' α' b') (hR : 1 ≤ R) : 0 ≤ θ :=
  (norm_nonneg _).trans (h.norm_dbar_le 0 (by rw [norm_zero]; linarith))

/-- The covariant derivative along the flow. -/
private theorem norm_along_shear_le (hc : 0 ≤ c) {η : ℂ → ℂ} {x y : ℝ} (hz : ‖z‖ < 2 * R)
    (hx : ‖del q η z‖ ≤ x) (hy : ‖dbar q η z‖ ≤ y) :
    ‖along q η (c * conj z) z‖ ≤ 2 * c * R * (x + y) := by
  refine (norm_along_le q η _ z).trans (mul_le_mul ?_ (add_le_add hx hy) (by positivity) ?_)
  · rw [norm_mul, norm_real, Real.norm_of_nonneg hc, norm_conj]
    nlinarith
  · have := (norm_nonneg z).trans_lt hz
    nlinarith [mul_nonneg hc this.le]

/-- The electric field of a slice. -/
theorem norm_electricField_le (h : IsShearSlice κ c ρ R B θ S q α b q' α' b') (hκ : 0 ≤ κ)
    (hc : 0 ≤ c) (hR : 1 ≤ R) (hB : 1 ≤ B) (hz : ‖z‖ < 2 * R) :
    ‖electricField S q' z‖ ≤ 2 * (κ + c) * B ^ 2 * R ∧
      (R ≤ ‖z‖ → ‖electricField S q' z‖ ≤ 2 * (κ + c) * B * R * θ) := by
  have hθ0 := h.nonneg hR
  have h1 : ‖electricField S q' z‖ ≤
      2 * κ * (‖α z‖ * ‖b z‖) + 2 * (c * R) * |2 * (wirtinger q z).im| := by
    rw [h.electricField_eq z hz]
    refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_conj, norm_real, Real.norm_of_nonneg hκ,
        norm_ofNat]
      ring
    · rw [norm_mul, norm_mul, norm_mul, norm_I, norm_conj, norm_real, Real.norm_of_nonneg hc,
        norm_real, Real.norm_eq_abs, one_mul]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
  have hα := (h.norm_first_le z hz).1
  have hcR : 0 ≤ 2 * (c * R) := by positivity
  constructor
  · refine h1.trans ?_
    have h2 := mul_le_mul hα (h.norm_second_le z hz).1 (norm_nonneg _) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left (h.abs_curvature_le z hz) hcR
    have h4 : κ * (B * B) ≤ κ * (B * B) * R := le_mul_of_one_le_right (by positivity) hR
    have h5 : c * R * B ≤ c * R * B * B := le_mul_of_one_le_right (by positivity) hB
    nlinarith
  · intro hz'
    refine h1.trans ?_
    obtain ⟨h2, -, h3⟩ := h.norm_far_le z hz' hz
    have h4 := mul_le_mul hα h2 (norm_nonneg _) (by linarith)
    have h5 := mul_le_mul_of_nonneg_left h3 hcR
    have h6 : κ * (B * θ) ≤ κ * (B * θ) * R := le_mul_of_one_le_right (by positivity) hR
    have h7 : c * R * θ ≤ c * R * θ * B := le_mul_of_one_le_right (by positivity) hB
    nlinarith

/-- The covariant derivative of the section along the line. -/
theorem norm_timeDerivative_le (h : IsShearSlice κ c ρ R B θ S q α b q' α' b') (hc : 0 ≤ c)
    (hR : 1 ≤ R) (hB : 1 ≤ B) (hθ : θ ≤ 1) (hz : ‖z‖ < 2 * R) :
    ‖timeDerivative S α α' z‖ ≤ (1 + 4 * c) * B * R := by
  have h1 := norm_along_shear_le hc hz (h.norm_first_le z hz).2 (h.norm_dbar_le z hz)
  have h2 := (h.norm_second_le z hz).2.1
  rw [h.timeDerivative_first z hz]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, norm_mul, norm_I, one_mul]
  have h3 : c * R * θ ≤ c * R * B := by gcongr; linarith
  nlinarith

/-- The small terms of the identity. -/
theorem norm_error_le (h : IsShearSlice κ c ρ R B θ S q α b q' α' b') (hκ : 0 ≤ κ) (hc : 0 ≤ c)
    (hR : 1 ≤ R) (hB : 1 ≤ B) (hθ : θ ≤ 1) (hz : ‖z‖ < 2 * R) :
    ‖-(I * conj (along q b (c * conj z) z) * dbar q α z) -
        c * z / 2 * conj (timeDerivative S α α' z) * dbar q α z -
        c * conj z / 2 * conj (dbar q α z) * timeDerivative S α α' z +
        I * c * z / 2 * (‖b z‖ ^ 2 / ρ ^ 2 : ℝ) * electricField S q' z‖ ≤
      (4 * c * B + 2 * c * ((1 + 4 * c) * B) + 2 * c * (κ + c) * B ^ 2) * (R ^ 2 * θ) := by
  have hθ0 := h.nonneg hR
  have hT := h.norm_dbar_le z hz
  have hE := h.norm_timeDerivative_le hc hR hB hθ hz
  have hcz : ‖(c * z / 2 : ℂ)‖ ≤ c * R := by
    rw [norm_div, norm_mul, norm_real, Real.norm_of_nonneg hc, norm_ofNat]
    nlinarith
  have h1 : ‖I * conj (along q b (c * conj z) z) * dbar q α z‖ ≤ 4 * c * B * (R ^ 2 * θ) := by
    have h2 := norm_along_shear_le hc hz (h.norm_second_le z hz).2.1 (h.norm_second_le z hz).2.2
    rw [norm_mul, norm_mul, norm_I, norm_conj, one_mul]
    refine (mul_le_mul h2 hT (norm_nonneg _) (by positivity)).trans ?_
    have h3 : R * (4 * c * B * θ) ≤ R ^ 2 * (4 * c * B * θ) := by
      gcongr
      exact le_self_pow₀ hR two_ne_zero
    linarith
  have h2 : ‖c * z / 2 * conj (timeDerivative S α α' z) * dbar q α z‖ ≤
      c * ((1 + 4 * c) * B) * (R ^ 2 * θ) := by
    rw [norm_mul, norm_mul, norm_conj]
    refine (mul_le_mul (mul_le_mul hcz hE (norm_nonneg _) (by positivity)) hT (norm_nonneg _)
      (by positivity)).trans_eq ?_
    ring
  have h3 : ‖c * conj z / 2 * conj (dbar q α z) * timeDerivative S α α' z‖ ≤
      c * ((1 + 4 * c) * B) * (R ^ 2 * θ) := by
    rw [← norm_conj] at h2
    refine (congrArg norm ?_).trans_le h2
    simp only [map_mul, map_div₀, conj_conj, conj_ofReal, map_ofNat]
    ring
  have h4 : ‖I * c * z / 2 * (‖b z‖ ^ 2 / ρ ^ 2 : ℝ) * electricField S q' z‖ ≤
      2 * c * (κ + c) * B ^ 2 * (R ^ 2 * θ) := by
    have h5 := (h.norm_electricField_le hκ hc hR hB hz).1
    rw [show I * c * z / 2 = I * (c * z / 2) by ring, norm_mul, norm_mul, norm_mul, norm_I, one_mul,
      norm_real, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul (mul_le_mul hcz (h.norm_sq_div_le z hz) (by positivity) (by positivity)) h5
      (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  refine (norm_add_le _ _).trans ((add_le_add_left ((norm_sub_le _ _).trans
    (add_le_add_left (norm_sub_le _ _) _)) _).trans ?_)
  rw [norm_neg]
  linarith

/-- The first boundary term. -/
theorem norm_integral_electricField_le (h : IsShearSlice κ c ρ R B θ S q α b q' α' b')
    (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hR : 1 ≤ R) (hB : 1 ≤ B) {C : ℝ}
    (hC : ∀ R, 0 < R → ∀ z, ‖wirtinger (fun w => (discCutoff R w : ℂ)) z‖ ≤ C / R) :
    ‖∫ z, wirtinger (fun w => ((w ^ 2).re : ℂ) * electricField S q' w) z * discCutoff R z‖ ≤
      32 * Real.pi * C * (κ + c) * B * (R ^ 4 * θ) := by
  have hR0 : 0 < R := one_pos.trans_le hR
  have hθ0 := h.nonneg hR
  set X : ℂ → ℂ := fun z => (discCutoff R z : ℂ) with hX
  have hXs : ContDiff ℝ ∞ X := ofRealCLM.contDiff.comp (contDiff_discCutoff R)
  have hE : ContDiff ℝ ∞ (electricField S q') := h.contDiff_connection'.sub
    (contDiff_const.mul (contDiff_wirtinger (ofRealCLM.contDiff.comp h.contDiff_line)).2)
  have hV : ContDiff ℝ ∞ fun w => ((w ^ 2).re : ℂ) * electricField S q' w :=
    ((ofRealCLM.comp reCLM).contDiff.comp (contDiff_id.pow 2)).mul hE
  have h1 := (integral_mul_wirtinger isOpen_univ hV.contDiffOn hXs
    (hasCompactSupport_discCutoff hR0) (subset_univ _)).1
  rw [← norm_neg, ← h1]
  have hs := tsupport_wirtinger_discCutoff_subset hR0
  refine (norm_integral_mul_le (r := 2 * R) (C := 8 * ((κ + c) * B) * (R ^ 3 * θ)) (by positivity)
    (fun z hz => mem_closedBall_zero_iff.2 (by linarith [(hs hz).2])) (by positivity) (hC R hR0)
    fun z hz => ?_).trans_eq ?_
  · have h2 := (h.norm_electricField_le hκ hc hR hB (by linarith [(hs hz).2])).2
      (by linarith [(hs hz).1])
    have h3 : ‖((z ^ 2).re : ℂ)‖ ≤ 4 * R ^ 2 := by
      rw [norm_real]
      refine (abs_re_le_norm _).trans ?_
      rw [norm_pow]
      have h4 : ‖z‖ ≤ 2 * R := by linarith [(hs hz).2]
      nlinarith [norm_nonneg z]
    rw [norm_mul]
    refine (mul_le_mul h3 h2 (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  · field_simp
    ring

/-- The second boundary term. -/
theorem norm_integral_timeDerivative_le (h : IsShearSlice κ c ρ R B θ S q α b q' α' b')
    (hc : 0 ≤ c) (hR : 1 ≤ R) (hB : 1 ≤ B) (hθ : θ ≤ 1) {C : ℝ}
    (hC : ∀ R, 0 < R → ∀ z, ‖wirtinger (fun w => (discCutoff R w : ℂ)) z‖ ≤ C / R ∧
      ‖wirtingerBar (wirtinger fun w => (discCutoff R w : ℂ)) z‖ ≤ C / R ^ 2) :
    ‖∫ z, wirtingerBar (fun w => (2 * I * conj (b w) - c * w * conj (α w)) *
        timeDerivative S α α' w) z * discCutoff R z‖ ≤
      4 * Real.pi * C * (2 * ((1 + 4 * c) * B) + 8 * c ^ 2 * B + 8 * c * B) * (R ^ 4 * θ) := by
  have hR0 : 0 < R := one_pos.trans_le hR
  have hθ0 := h.nonneg hR
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 1 one_pos 0).1
  set X : ℂ → ℂ := fun z => (discCutoff R z : ℂ) with hX
  have hXs : ContDiff ℝ ∞ X := ofRealCLM.contDiff.comp (contDiff_discCutoff R)
  have hXc : HasCompactSupport X := hasCompactSupport_discCutoff hR0
  have hYs := (contDiff_wirtinger hXs).2
  set E : ℂ → ℂ := timeDerivative S α α' with hE
  have hEs : ContDiff ℝ ∞ E := h.contDiff_first'.sub
    ((contDiff_const.mul (ofRealCLM.contDiff.comp h.contDiff_line)).mul h.contDiff_first)
  have hb : ContDiff ℝ ∞ fun w => conj (b w) := conjCLE.contDiff.comp h.contDiff_second
  have hα : ContDiff ℝ ∞ fun w => conj (α w) := conjCLE.contDiff.comp h.contDiff_first
  have hW : ContDiff ℝ ∞ fun w => (2 * I * conj (b w) - c * w * conj (α w)) * E w :=
    ((contDiff_const.mul hb).sub ((contDiff_const.mul contDiff_id).mul hα)).mul hEs
  have hP : ContDiff ℝ ∞ fun w => conj (α w) * b w := hα.mul h.contDiff_second
  -- the derivatives of the cut-off function
  have hYX : wirtingerBar X = fun z => conj (wirtinger X z) := funext fun z => by
    have h1 := (wirtinger_conj (hXs.differentiable (by simp) z)).2
    simpa only [hX, conj_ofReal] using h1
  have hY (z : ℂ) : ‖wirtingerBar X z‖ ≤ C / R := by
    rw [hYX, norm_conj]
    exact (hC R hR0 z).1
  have hsX : tsupport (wirtingerBar X) ⊆ {z | 5 / 4 * R ≤ ‖z‖ ∧ ‖z‖ ≤ 7 / 4 * R} := by
    rw [hYX]
    exact (tsupport_comp_subset (map_zero conj) _).trans (tsupport_wirtinger_discCutoff_subset hR0)
  set Y : ℂ → ℂ := fun z => z * wirtingerBar X z with hYdef
  have hYs' : ContDiff ℝ ∞ Y := contDiff_id.mul hYs
  have hsY : tsupport Y ⊆ tsupport (wirtingerBar X) := tsupport_mul_subset_right
  have hYc : HasCompactSupport Y := (hasCompactSupport_wirtinger hXc).2.mul_left
  have hY' (z : ℂ) : ‖wirtinger Y z‖ ≤ 3 * C / R := by
    by_cases hz : z ∈ tsupport Y
    · have h1 : ‖z‖ ≤ 2 * R := by linarith [(hsX (hsY hz)).2]
      have h2 := wirtinger_of_differentiableAt (f := fun w : ℂ => w) (z := z) differentiableAt_id
      have hid : DifferentiableAt ℝ (fun w : ℂ => w) z := differentiableAt_id
      rw [hYdef, (wirtinger_mul hid (hYs.differentiable (by simp) z)).1, h2.1,
        (hasDerivAt_id' z).deriv, one_mul,
        LowDimensionalTopology.TwistedHodge.wirtinger_wirtingerBar_comm (contDiff_infty.1 hXs 2)]
      refine (norm_add_le _ _).trans ((add_le_add (hY z) ?_).trans_eq
        (by field_simp; ring : C / R + 2 * R * (C / R ^ 2) = _))
      rw [norm_mul]
      exact mul_le_mul h1 (hC R hR0 z).2 (norm_nonneg _) (by positivity)
    · rw [(wirtinger_of_notMem_tsupport hz).1, norm_zero]
      positivity
  -- the decomposition
  have h1 := (integral_mul_wirtinger isOpen_univ hW.contDiffOn hXs hXc (subset_univ _)).2
  have h2 := (integral_mul_wirtinger isOpen_univ hP.contDiffOn hYs' hYc (subset_univ _)).1
  have h3 : ∫ z, (2 * I * conj (b z) - c * z * conj (α z)) * E z * wirtingerBar X z =
      (∫ z, ((2 * I * conj (b z) - c * z * conj (α z)) * E z -
        2 * I * c * z * wirtinger (fun w => conj (α w) * b w) z) * wirtingerBar X z) -
        2 * I * c * ∫ z, conj (α z) * b z * wirtinger Y z := by
    have hc' := (hasCompactSupport_wirtinger hXc).2
    have h4 : Integrable fun z => (2 * I * conj (b z) - c * z * conj (α z)) * E z *
        wirtingerBar X z :=
      (hW.mul hYs).continuous.integrable_of_hasCompactSupport hc'.mul_left
    have h5 : Integrable fun z => wirtinger (fun w => conj (α w) * b w) z * Y z :=
      ((contDiff_wirtinger hP).1.mul hYs').continuous.integrable_of_hasCompactSupport hYc.mul_left
    rw [h2, mul_neg, sub_neg_eq_add, ← integral_const_mul, ← sub_eq_iff_eq_add, ← integral_sub h4
      (h5.const_mul _)]
    exact integral_congr_ae (.of_forall fun z => by rw [hYdef]; ring)
  have h4 : ‖∫ z, ((2 * I * conj (b z) - c * z * conj (α z)) * E z -
      2 * I * c * z * wirtinger (fun w => conj (α w) * b w) z) * wirtingerBar X z‖ ≤
      (2 * ((1 + 4 * c) * B) + 8 * c ^ 2 * B + 2 * c * B) * (R ^ 2 * θ) * (C / R) *
        (Real.pi * (2 * R) ^ 2) := by
    refine norm_integral_mul_le (by positivity) (fun z hz => mem_closedBall_zero_iff.2
      (by linarith [(hsX hz).2])) (by positivity) hY fun z hz => ?_
    have hz1 : ‖z‖ < 2 * R := by linarith [(hsX hz).2]
    obtain ⟨h5, h6, -⟩ := h.norm_far_le z (by linarith [(hsX hz).1]) hz1
    have hT := h.norm_dbar_le z hz1
    have h7 : (2 * I * conj (b z) - c * z * conj (α z)) * E z -
        2 * I * c * z * wirtinger (fun w => conj (α w) * b w) z =
        2 * I * conj (b z) * E z + c * z * conj (α z) * along q α (c * conj z) z -
          I * c * z * conj (dbar q α z) * b z := by
      have hαd := h.contDiff_first.differentiable (by simp) z
      rw [(wirtinger_mul (hα.differentiable (by simp) z) (h.contDiff_second.differentiable
        (by simp) z)).1, (wirtinger_conj hαd).1, hE, h.timeDerivative_first z hz1, del, dbar]
      simp only [map_sub, map_mul, conj_I, map_ofNat]
      ring
    have hcz : ‖(c * z : ℂ)‖ ≤ 2 * c * R := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hc]
      nlinarith
    have hRR : R ≤ R ^ 2 := le_self_pow₀ hR two_ne_zero
    have h8 : ‖2 * I * conj (b z) * E z‖ ≤ 2 * ((1 + 4 * c) * B) * (R ^ 2 * θ) := by
      rw [norm_mul, norm_mul, norm_mul, norm_ofNat, norm_I, norm_conj, mul_one]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left h5 zero_le_two)
        (h.norm_timeDerivative_le hc hR hB hθ hz1) (norm_nonneg _) (by positivity)).trans ?_
      calc _ = 2 * ((1 + 4 * c) * B) * (R * θ) := by ring
        _ ≤ _ := by gcongr
    have h9 : ‖c * z * conj (α z) * along q α (c * conj z) z‖ ≤ 8 * c ^ 2 * B * (R ^ 2 * θ) := by
      rw [norm_mul, norm_mul _ (conj (α z)), norm_conj]
      refine (mul_le_mul (mul_le_mul hcz (h.norm_first_le z hz1).1 (norm_nonneg _) (by positivity))
        (norm_along_shear_le hc hz1 h6 hT) (norm_nonneg _) (by positivity)).trans_eq ?_
      ring
    have h10 : ‖I * c * z * conj (dbar q α z) * b z‖ ≤ 2 * c * B * (R ^ 2 * θ) := by
      rw [mul_assoc I, norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_conj]
      refine (mul_le_mul (mul_le_mul hcz hT (norm_nonneg _) (by positivity))
        (h.norm_second_le z hz1).1 (norm_nonneg _) (by positivity)).trans ?_
      calc _ = 2 * c * B * (R * θ) := by ring
        _ ≤ _ := by gcongr
    rw [h7]
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    linarith
  have h5 : ‖∫ z, conj (α z) * b z * wirtinger Y z‖ ≤
      B * θ * (3 * C / R) * (Real.pi * (2 * R) ^ 2) := by
    refine norm_integral_mul_le (by positivity) (fun z hz => mem_closedBall_zero_iff.2
      (by linarith [(hsX (hsY ((tsupport_wirtinger_subset _).1 hz))).2])) (by positivity) hY'
      fun z hz => ?_
    have hz' := hsX (hsY ((tsupport_wirtinger_subset _).1 hz))
    have hz1 : ‖z‖ < 2 * R := by linarith [hz'.2]
    rw [norm_mul, norm_conj]
    exact mul_le_mul (h.norm_first_le z hz1).1 (h.norm_far_le z (by linarith [hz'.1]) hz1).1
      (norm_nonneg _) (by positivity)
  rw [← norm_neg, ← h1, h3]
  refine (norm_sub_le _ _).trans ?_
  have h6 : ‖(2 * I * c : ℂ)‖ = 2 * c := by simp [abs_of_nonneg hc]
  rw [norm_mul, h6]
  have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 2 * c)
  have h8 : 4 * Real.pi * C * (2 * ((1 + 4 * c) * B) + 8 * c ^ 2 * B + 2 * c * B) * (R ^ 3 * θ) ≤
      4 * Real.pi * C * (2 * ((1 + 4 * c) * B) + 8 * c ^ 2 * B + 2 * c * B) * (R ^ 4 * θ) := by
    gcongr
    norm_num
  have h9 : 4 * Real.pi * C * (6 * c * B) * (R * θ) ≤
      4 * Real.pi * C * (6 * c * B) * (R ^ 4 * θ) := by
    gcongr
    exact le_self_pow₀ hR four_ne_zero
  have h10 : (2 * ((1 + 4 * c) * B) + 8 * c ^ 2 * B + 2 * c * B) * (R ^ 2 * θ) * (C / R) *
      (Real.pi * (2 * R) ^ 2) =
      4 * Real.pi * C * (2 * ((1 + 4 * c) * B) + 8 * c ^ 2 * B + 2 * c * B) * (R ^ 3 * θ) := by
    field_simp
    ring
  have h11 : 2 * c * (B * θ * (3 * C / R) * (Real.pi * (2 * R) ^ 2)) =
      4 * Real.pi * C * (6 * c * B) * (R * θ) := by
    field_simp
    ring
  rw [h10] at h4
  rw [h11] at h7
  linarith

end IsShearSlice

end SeibergWitten.VortexLine

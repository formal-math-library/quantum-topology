/-
The equation of a wall without edges on the plane.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.BarrierCutoff
import Canon.Lemmas.SeibergWitten.DiscSurface.PlaneSolvable
import Canon.Lemmas.SeibergWitten.DiscSurface.Slices

/-!
# A wall without edges

In a wall whose coefficient depends only on the distance from an edge the linearised equation and
its adjoint have solutions, and they are small if the coefficient is large. They can be cut off at
the ends of the wall.

## Main result

* `SeibergWitten.DiscSurface.exists_isPlaneSolvable_of_wall`: solutions in a wall.
-/

open Complex MeasureTheory Set
open scoped ComplexConjugate ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten.DiscSurface

/-- On a line across the wall a function is bounded by its image. -/
private theorem integral_norm_sq_le_of_line {m : ℝ → ℝ} {m₀ : ℝ} (hm₀ : 0 < m₀) (hm : Continuous m)
    {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hum : ∀ x ∈ tsupport u, m₀ ≤ m x) :
    ∫ x, ‖u x‖ ^ 2 ≤ (m₀ ^ 2)⁻¹ * ∫ x, ‖I * deriv u x - m x * (I * conj (u x))‖ ^ 2 := by
  have hd : Continuous (deriv u) := hu.continuous_deriv (by simp)
  have hu0 {x : ℝ} (hx : x ∉ tsupport u) : u x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hd0 {x : ℝ} (hx : x ∉ tsupport u) : deriv u x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_deriv_subset h)
  have hint {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ x ∉ tsupport u, f x = 0) : Integrable f :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.intro huc.isCompact h0)
  have h2 : Integrable fun x => ‖u x‖ ^ 2 :=
    hint (hu.continuous.norm.pow 2) fun x hx => by simp [hu0 hx]
  have h3 : Integrable fun x => ‖I * deriv u x - m x * (I * conj (u x))‖ ^ 2 :=
    hint (((continuous_const.mul hd).sub ((continuous_ofReal.comp hm).mul
      (continuous_const.mul (continuous_conj.comp hu.continuous)))).norm.pow 2)
        fun x hx => by simp [hu0 hx, hd0 hx]
  -- the derivative of the difference of the squares of the parts
  have h4 : Integrable fun x => (u x).re ^ 2 - (u x).im ^ 2 :=
    hint (((continuous_re.comp hu.continuous).pow 2).sub ((continuous_im.comp hu.continuous).pow 2))
      fun x hx => by simp [hu0 hx]
  have h5 : Integrable fun x => 2 * ((u x).re * (deriv u x).re - (u x).im * (deriv u x).im) :=
    hint (continuous_const.mul (((continuous_re.comp hu.continuous).mul (continuous_re.comp hd)).sub
      ((continuous_im.comp hu.continuous).mul (continuous_im.comp hd))))
        fun x hx => by simp [hu0 hx]
  have h6 := integral_eq_zero_of_hasDerivAt_of_integrable (fun x => by
    have h4 := (hu.differentiable (by simp) x).hasDerivAt
    have h5 : HasDerivAt (fun x => (u x).re) (deriv u x).re x :=
      reCLM.hasFDerivAt.comp_hasDerivAt x h4
    have h6 : HasDerivAt (fun x => (u x).im) (deriv u x).im x :=
      imCLM.hasFDerivAt.comp_hasDerivAt x h4
    refine ((h5.fun_pow 2).fun_sub (h6.fun_pow 2)).congr_deriv ?_
    simp
    ring) h5 h4
  have h7 := integral_mono h2 ((h5.const_mul m₀⁻¹).add (h3.const_mul (m₀ ^ 2)⁻¹)) fun x => ?_
  · rwa [integral_add' (h5.const_mul _) (h3.const_mul _), integral_const_mul m₀⁻¹, h6, mul_zero,
      zero_add, integral_const_mul] at h7
  · by_cases hx : x ∈ tsupport u
    · have h8 := mul_nonneg (mul_nonneg hm₀.le (sub_nonneg.2 (hum x hx))) (sq_nonneg ‖u x‖)
      simp only [Pi.add_apply]
      rw [← mul_le_mul_iff_right₀ (pow_pos hm₀ 2)]
      have h9 : m₀ ^ 2 * (m₀⁻¹ * (2 * ((u x).re * (deriv u x).re - (u x).im * (deriv u x).im)) +
          (m₀ ^ 2)⁻¹ * ‖I * deriv u x - m x * (I * conj (u x))‖ ^ 2) =
            m₀ * (2 * ((u x).re * (deriv u x).re - (u x).im * (deriv u x).im)) +
              ‖I * deriv u x - m x * (I * conj (u x))‖ ^ 2 := by
        field_simp
      rw [h9]
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq] at *
      simp [normSq_apply] at h8 ⊢
      nlinarith [sq_nonneg ((deriv u x).re - m x * (u x).re + m₀ * (u x).re),
        sq_nonneg ((deriv u x).im + m x * (u x).im - m₀ * (u x).im)]
    · simp [hu0 hx, hd0 hx]

variable {τ m₀ x₀ x₁ : ℝ} {m : ℝ → ℝ} {A A' Q : ℂ → ℂ →L[ℝ] ℂ}

private theorem inner_apply_eq
    (hA : ∀ z b, A z b = I * b ∧ A' z b = τ * b ∧ Q z b = -(m z.re * (I * conj b))) (z a b : ℂ) :
    ⟪Q z a, b⟫ = ⟪a, Q z b⟫ := by
  simp only [(hA _ _).2.2, Complex.inner]
  simp
  ring

/-- The adjoint is the same operator with another sign. -/
private theorem planeAdjoint_eq
    (hA : ∀ z b, A z b = I * b ∧ A' z b = τ * b ∧ Q z b = -(m z.re * (I * conj b))) {w : ℂ → ℂ}
    {z : ℂ} (hw : DifferentiableAt ℝ w z) : planeAdjoint A A' Q w z =
      (-τ : ℝ) * fderiv ℝ w z I + I * fderiv ℝ w z 1 + Q z (w z) := by
  have h5 (x : ℂ) : (A x).adjoint (w x) = -I * w x := by
    refine ext_inner_right ℝ fun b => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, (hA x b).1, Complex.inner, Complex.inner]
    simp
    ring
  have h6 (x : ℂ) : (A' x).adjoint (w x) = τ * w x := by
    refine ext_inner_right ℝ fun b => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, (hA x b).2.1, Complex.inner, Complex.inner]
    simp
    ring
  have h7 : (Q z).adjoint (w z) = Q z (w z) := by
    refine ext_inner_right ℝ fun b => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, inner_apply_eq hA]
  simp only [planeAdjoint, h5, h6, h7, fderiv_const_mul hw]
  simp
  ring

/-- The coefficients are smooth, and the adjoint bounds its functions in the wall. -/
private theorem exists_adjoint_le (hτ : |τ| = 1) (hm₀ : 0 < m₀) (hm : ContDiff ℝ ∞ m)
    (hm₁ : ∀ x ∈ Icc x₀ x₁, m₀ ≤ m x)
    (hA : ∀ z b, A z b = I * b ∧ A' z b = τ * b ∧ Q z b = -(m z.re * (I * conj b))) :
    (ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ A' ∧ ContDiff ℝ ∞ Q ∧ ∀ z, ‖A z‖ ≤ 1 ∧ ‖A' z‖ ≤ 1) ∧
      ∀ w, IsPlaneTest {z : ℂ | z.re ∈ Ioo x₀ x₁} w →
        ∫ z, ‖w z‖ ^ 2 ≤ 4 * (m₀ ^ 2)⁻¹ * ∫ z, ‖planeAdjoint A A' Q w z‖ ^ 2 := by
  have h1 : A = fun _ => ContinuousLinearMap.mul ℝ ℂ I := by
    ext z b
    exact (hA z b).1
  have h2 : A' = fun _ => ContinuousLinearMap.mul ℝ ℂ τ := by
    ext z b
    exact (hA z b).2.1
  let L : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ I).comp (conjCLE : ℂ →L[ℝ] ℂ)
  have h3 : Q = fun z => -(m z.re) • L := by
    ext z b
    simp [(hA z b).2.2, L]
  have hQ : ContDiff ℝ ∞ Q := by
    rw [h3]
    exact (hm.comp reCLM.contDiff).neg.smul contDiff_const
  refine ⟨⟨h1 ▸ contDiff_const, h2 ▸ contDiff_const, hQ, fun z => ⟨?_, ?_⟩⟩, fun w hw => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun b => ?_
    simp [(hA z b).1]
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun b => ?_
    simp [(hA z b).2.1, hτ]
  have h4 (z : ℂ) : planeAdjoint A A' Q w z = (-τ : ℝ) * fderiv ℝ w z I + I * fderiv ℝ w z 1 +
      Q z (w z) + (0 : ℂ →L[ℝ] ℂ) (w z) := by
    rw [planeAdjoint_eq hA (hw.contDiff.differentiable (by simp) z), zero_apply, add_zero]
  have h5 := integral_norm_sq_le_of_slices (U := {z : ℂ | z.re ∈ Ioo x₀ x₁}) (S := Q)
    (R := fun _ => 0) (N := fun _ => (-τ : ℝ)) (ρ := fun _ => 1) (τ := -τ) (c := (m₀ ^ 2)⁻¹)
    (isOpen_Ioo.preimage continuous_re) (by rwa [abs_neg]) (by positivity) hQ.contDiffOn
    continuousOn_const continuousOn_const continuousOn_const (fun z _ => inner_apply_eq hA z)
    (fun z _ => by simp) (fun y u hu huc hus => ?_) hw
  · simpa only [h4, one_mul] using h5
  · have h6 (x : ℝ) : fderiv ℝ Q (x + y * I) I = 0 := by
      have h7 := (hQ.differentiable (by simp) (x + y * I)).hasFDerivAt.hasLineDerivAt I
      refine HasDerivAt.unique h7 ((hasDerivAt_const (0 : ℝ) (Q (x + y * I))).congr_of_eventuallyEq
        (.of_forall fun t => ?_))
      simp [h3]
    have h7 := integral_norm_sq_le_of_line hm₀ hm.continuous hu huc fun x hx =>
      hm₁ x (Ioo_subset_Icc_self (by simpa using hus x hx))
    simp only [one_mul, h6, (hA _ _).2.2, zero_apply, inner_zero_right, abs_zero, integral_zero]
    simp only [add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, mul_zero, zero_mul, sub_zero,
      add_zero, ← sub_eq_add_neg, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, integral_zero]
    have h8 : 0 ≤ ∫ x, ‖I * deriv u x - m x * (I * conj (u x))‖ ^ 2 :=
      integral_nonneg fun x => sq_nonneg _
    exact ⟨h7, by positivity, by positivity⟩

/-- Solutions in a wall without edges, cut off at its ends. -/
private theorem exists_isPlaneSolvable : ∃ C : ℝ, 0 ≤ C ∧ ∀ {τ m₀ x₀ x₁ r : ℝ} {m : ℝ → ℝ}
    {A A' Q : ℂ → ℂ →L[ℝ] ℂ}, |τ| = 1 → 0 < m₀ → 0 < r → ContDiff ℝ ∞ m →
    (∀ x ∈ Icc x₀ x₁, m₀ ≤ m x) →
    (∀ z b, A z b = I * b ∧ A' z b = τ * b ∧ Q z b = -(m z.re * (I * conj b))) →
      IsPlaneSolvable (planeOperator A A' Q) {z | z.re ∈ Icc (x₀ + r) (x₁ - r)}
        {z | z.re ∈ Icc x₀ x₁} (C / m₀) (C / (m₀ * r)) {0} := by
  obtain ⟨c, hc, hstep⟩ := exists_smoothStep
  refine ⟨8 * c + 2, by positivity, fun {τ m₀ x₀ x₁ r m A A' Q} hτ hm₀ hr hm hm₁ hA => ?_⟩
  obtain ⟨⟨hAc, hAc', hQc, hA1⟩, hadj⟩ := exists_adjoint_le hτ hm₀ hm hm₁ hA
  intro f hf hfX hf1
  have hU : IsOpen {z : ℂ | z.re ∈ Ioo x₀ x₁} := isOpen_Ioo.preimage continuous_re
  have hX : IsClosed {z : ℂ | z.re ∈ Icc (x₀ + r / 2) (x₁ - r / 2)} :=
    isClosed_Icc.preimage continuous_re
  have hfU : IsPlaneTest {z : ℂ | z.re ∈ Ioo x₀ x₁} f := ⟨hf.contDiff, hf.hasCompactSupport,
    (closure_minimal (Function.support_subset_iff'.2 hfX)
      (isClosed_Icc.preimage continuous_re)).trans fun z hz =>
        ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩
  obtain ⟨g, hg, hgf, hgX⟩ := exists_integral_planeOperator_sub_le_of_isClosed hU hAc.contDiffOn
    hAc'.contDiffOn hQc.contDiffOn (by positivity) hadj hfU hX
    (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩) (fun z _ => hA1 z)
    (δ := (1 / (m₀ * r)) ^ 2) (by positivity)
  -- the cut-off
  obtain ⟨χ₁, hχ₁, hχ₁01, hχ₁1, hχ₁0, hχ₁c, -⟩ := hstep (x₀ + r) (half_pos hr)
  obtain ⟨χ₂, hχ₂, hχ₂01, hχ₂1, hχ₂0, hχ₂c, -⟩ := hstep (r - x₁) (half_pos hr)
  let χ (x : ℝ) : ℝ := χ₁ x * χ₂ (-x)
  have hχ : ContDiff ℝ ∞ χ := hχ₁.mul (hχ₂.comp contDiff_neg)
  have hχ01 (x : ℝ) : 0 ≤ χ x ∧ χ x ≤ 1 := ⟨mul_nonneg (hχ₁01 x).1 (hχ₂01 _).1,
    mul_le_one₀ (hχ₁01 x).2 (hχ₂01 _).1 (hχ₂01 _).2⟩
  have hχd (x : ℝ) : |deriv χ x| ≤ 4 * c / r := by
    have h5 : HasDerivAt χ (deriv χ₁ x * χ₂ (-x) + χ₁ x * (deriv χ₂ (-x) * -1)) x :=
      (hχ₁.differentiable (by simp) x).hasDerivAt.mul
        ((hχ₂.differentiable (by simp) (-x)).hasDerivAt.comp x (hasDerivAt_neg x))
    have h6 : |deriv χ₁ x * χ₂ (-x)| ≤ c / (r / 2) := by
      rw [abs_mul, abs_of_nonneg (hχ₂01 _).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hχ₂01 _).2).trans (hχ₁c x)
    have h7 : |χ₁ x * (deriv χ₂ (-x) * -1)| ≤ c / (r / 2) := by
      rw [abs_mul, abs_of_nonneg (hχ₁01 _).1, mul_neg_one, abs_neg]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχ₁01 _).2).trans (hχ₂c _)
    rw [h5.deriv]
    refine (abs_add_le _ _).trans ((add_le_add h6 h7).trans_eq ?_)
    field_simp
    ring
  have hψ : ContDiff ℝ ∞ fun z : ℂ => χ z.re := hχ.comp reCLM.contDiff
  have hψd (z : ℂ) : fderiv ℝ (fun z : ℂ => χ z.re) z = deriv χ z.re • reCLM :=
    ((hχ.differentiable (by simp) z.re).hasDerivAt.comp_hasFDerivAt z reCLM.hasFDerivAt).fderiv
  have hg2 := integrable_norm_sq hg.contDiff.continuous hg.hasCompactSupport
  have hgm : ∫ z, ‖g z‖ ^ 2 ≤ (2 / m₀) ^ 2 := by
    refine hgf.trans ((mul_le_mul_of_nonneg_left hf1 (by positivity)).trans_eq ?_)
    field_simp
    norm_num
  refine ⟨0, rfl, fun z => χ z.re • g z, (hg.smul hψ).mono fun z hz => Ioo_subset_Icc_self hz, ?_,
    ?_⟩
  · refine (integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _) hg2
      (.of_forall fun z => ?_)).trans (hgm.trans (by gcongr; linarith))
    beta_reduce
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (hχ01 _).1]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hχ01 _).1 (hχ01 _).2)
  · obtain ⟨hD, hDc⟩ := hg.continuous_planeOperator hU hAc.continuous.continuousOn
      hAc'.continuous.continuousOn hQc.continuous.continuousOn
    let x (z : ℂ) : ℂ := χ z.re • (planeOperator A A' Q g z - f z)
    let y (z : ℂ) : ℂ := deriv χ z.re • (I * g z)
    have hx : Integrable fun z => ‖x z‖ ^ 2 := integrable_norm_sq
      (hψ.continuous.smul (hD.sub hf.contDiff.continuous))
      (HasCompactSupport.smul_left (f := fun z : ℂ => χ z.re)
        (f' := fun z => planeOperator A A' Q g z - f z) (hDc.sub hf.hasCompactSupport))
    have hy : Integrable fun z => ‖y z‖ ^ 2 := integrable_norm_sq
      (((hχ.continuous_deriv (by simp)).comp continuous_re).smul
        (continuous_const.mul hg.contDiff.continuous))
      (hg.hasCompactSupport.mono fun z hz h => hz (by simp [y, h]))
    have hDf : Integrable fun z => ‖planeOperator A A' Q g z - f z‖ ^ 2 :=
      integrable_norm_sq (hD.sub hf.contDiff.continuous) (hDc.sub hf.hasCompactSupport)
    have hx1 : ∫ z, ‖x z‖ ^ 2 ≤ (1 / (m₀ * r)) ^ 2 := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := {z : ℂ | z.re ∈ Icc (x₀ + r / 2) (x₁ - r / 2)}) fun z hz => ?_]
      · refine (setIntegral_mono hx.integrableOn hDf.integrableOn fun z => ?_).trans hgX
        show ‖χ z.re • _‖ ^ 2 ≤ _
        rw [norm_smul, mul_pow, Real.norm_of_nonneg (hχ01 _).1]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hχ01 _).1 (hχ01 _).2)
      · have h1 : χ z.re = 0 := by
          by_cases h : x₀ + r / 2 ≤ z.re
          · have h2 := hχ₂0 (-z.re) (by linarith [not_le.1 fun h' => hz ⟨h, h'⟩])
            simp [χ, h2]
          · have h2 := hχ₁0 z.re (by linarith)
            simp [χ, h2]
        simp [x, h1]
    have hy1 : ∫ z, ‖y z‖ ^ 2 ≤ ((8 * c + 1) / (m₀ * r)) ^ 2 := by
      have h1 : ∫ z, ‖y z‖ ^ 2 ≤ ∫ z, (4 * c / r) ^ 2 * ‖g z‖ ^ 2 := by
        refine integral_mono hy (hg2.const_mul _) fun z => ?_
        show ‖deriv χ z.re • (I * g z)‖ ^ 2 ≤ _
        rw [norm_smul, norm_mul, norm_I, one_mul, mul_pow, Real.norm_eq_abs]
        gcongr
        exact hχd _
      rw [integral_const_mul] at h1
      refine h1.trans ((mul_le_mul_of_nonneg_left hgm (by positivity)).trans ?_)
      rw [← mul_pow]
      have h2 : 4 * c / r * (2 / m₀) = 8 * c / (m₀ * r) := by
        field_simp
        ring
      rw [h2]
      gcongr
      linarith
    refine (integral_congr_ae (.of_forall fun z => ?_)).trans_le ((integral_norm_add_sq_le hx hy
      (by positivity) (by positivity) hx1 hy1).trans_eq (by ring))
    have h1 : χ z.re • f z = f z := by
      by_cases hz : z.re ∈ Icc (x₀ + r) (x₁ - r)
      · simp [χ, hχ₁1 _ hz.1, hχ₂1 (-z.re) (by linarith [hz.2])]
      · rw [hfX z hz, smul_zero]
    rw [planeOperator_smul (hψ.differentiable (by simp) z) (hg.contDiff.differentiable (by simp) z),
      hψd, (hA z _).1, Pi.zero_apply, sub_zero]
    simp only [x, y, smul_sub, h1]
    congr 2
    simp
    ring

/-- **Solutions in a wall** without edges, cut off at its ends, for the equation and its adjoint. -/
theorem exists_isPlaneSolvable_of_wall : ∃ C : ℝ, 0 ≤ C ∧ ∀ {τ m₀ x₀ x₁ r : ℝ} {m : ℝ → ℝ}
    {A A' Q : ℂ → ℂ →L[ℝ] ℂ}, |τ| = 1 → 0 < m₀ → 0 < r → ContDiff ℝ ∞ m →
    (∀ x ∈ Icc x₀ x₁, m₀ ≤ m x) →
    (∀ z b, A z b = I * b ∧ A' z b = τ * b ∧ Q z b = -(m z.re * (I * conj b))) →
      ∀ D ∈ ({planeOperator A A' Q, planeAdjoint A A' Q} : Set ((ℂ → ℂ) → ℂ → ℂ)),
        IsPlaneSolvable D {z | z.re ∈ Icc (x₀ + r) (x₁ - r)} {z | z.re ∈ Icc x₀ x₁} (C / m₀)
          (C / (m₀ * r)) {0} := by
  obtain ⟨C, hC, h⟩ := exists_isPlaneSolvable
  refine ⟨C, hC, fun {τ m₀ x₀ x₁ r m A A' Q} hτ hm₀ hr hm hm₁ hA D hD => ?_⟩
  obtain rfl | rfl := hD
  · exact h hτ hm₀ hr hm hm₁ hA
  intro f hf hfX hf1
  obtain ⟨s, hs, g, hg, hg1, hg2⟩ := h (τ := -τ) (A := A) (A' := fun z => -A' z) (Q := Q)
    (by rwa [abs_neg]) hm₀ hr hm hm₁ (fun z b => ⟨(hA z b).1, by simp [(hA z b).2.1], (hA z b).2.2⟩)
    f hf hfX hf1
  refine ⟨s, hs, g, hg, hg1, ?_⟩
  have h1 : planeAdjoint A A' Q g = planeOperator A (fun z => -A' z) Q g := by
    funext z
    rw [planeAdjoint_eq hA (hg.contDiff.differentiable (by simp) z), planeOperator, neg_apply,
      (hA _ _).1, (hA _ _).2.1]
    push_cast
    ring
  rwa [h1]

end SeibergWitten.DiscSurface

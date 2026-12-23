/-
The part of a field along polynomials changes slowly along an end with many sheets.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SlowChange
import Canon.Lemmas.SeibergWitten.VortexEnd.Variation

/-!
# The part along a polynomial

On an end with many sheets we take the scalar products of a field with the variations of the section
along a fixed polynomial. They are functions on the cylinder, and their derivative is bounded by the
adjoint of the linearised equation.

## Main results

* `SeibergWitten.VortexEnd.exists_norm_sq_mode_le`: the size of the variations.
* `SeibergWitten.VortexEnd.IsSheets.exists_norm_wirtinger_le`: the derivative.
-/

open Complex Filter MeasureTheory Set Metric Topology Polynomial SeibergWitten.PlaneVortex
  StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexEnd

variable {κ τ φ S : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}

/-- The Wirtinger derivatives are bounded by the derivative. -/
theorem norm_wirtinger_le (f : ℂ → ℂ) (z : ℂ) :
    ‖wirtinger f z‖ ≤ ‖fderiv ℝ f z‖ ∧ ‖wirtingerBar f z‖ ≤ ‖fderiv ℝ f z‖ := by
  have h1 : ‖fderiv ℝ f z 1‖ ≤ ‖fderiv ℝ f z‖ := by simpa using (fderiv ℝ f z).le_opNorm 1
  have h2 : ‖I * fderiv ℝ f z I‖ ≤ ‖fderiv ℝ f z‖ := by simpa using (fderiv ℝ f z).le_opNorm I
  rw [wirtinger, wirtingerBar, norm_div, norm_div, norm_ofNat, div_le_iff₀ two_pos,
    div_le_iff₀ two_pos, mul_two]
  exact ⟨norm_sub_le_of_le h1 h2, norm_add_le_of_le h1 h2⟩

/-- The derivative of the cut-off function is bounded, and vanishes where the section is small or
large. -/
theorem exists_norm_fderiv_cutoff_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, ‖fderiv ℝ cutoff w‖ ≤ C ∧
    (‖w‖ ^ 2 ≤ 1 / 4 ∨ 1 / 2 ≤ ‖w‖ ^ 2 → fderiv ℝ cutoff w = 0) := by
  have h1 (w : ℂ) (h : ‖w‖ ^ 2 ≤ 1 / 4 ∨ 1 / 2 ≤ ‖w‖ ^ 2) : fderiv ℝ cutoff w = 0 := by
    obtain h | h := h
    · refine IsLocalMin.fderiv_eq_zero (.of_forall fun v => ?_)
      rw [cutoff_eq_zero h]
      exact (cutoff_mem v).1
    · refine IsLocalMax.fderiv_eq_zero (.of_forall fun v => ?_)
      rw [cutoff_eq_one h]
      exact (cutoff_mem v).2
  have h2 : HasCompactSupport (fderiv ℝ cutoff) :=
    .intro (isCompact_closedBall (0 : ℂ) 1) fun w hw => h1 w (.inr (by
      rw [mem_closedBall_zero_iff, not_le] at hw
      nlinarith))
  obtain ⟨C, hC⟩ := h2.exists_bound_of_continuous (contDiff_cutoff.continuous_fderiv (by simp))
  exact ⟨C, (norm_nonneg _).trans (hC 0), fun w => ⟨hC w, h1 w⟩⟩

/-- The derivatives of a quotient that is cut off, in any direction. The function `β` is the section
along a curve through the point. -/
theorem exists_norm_sq_wirtingerBar_cutoff_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {P R : ℂ[X]} {g k : ℂ → ℝ}
    {β : ℂ → ℂ} {x z : ℂ} {N E : ℝ}, β x = P.eval z * Real.exp (g z) → DifferentiableAt ℝ β x →
      ‖fderiv ℝ β x‖ ≤ E → |g z - k z| ≤ 1 / 8 → ‖P.eval z * Real.exp (k z)‖ ≤ 1 →
        ‖R.eval z‖ * Real.exp (k z) ≤ N →
          ‖wirtingerBar (fun w => (cutoff (β w) : ℂ)) x * (R.eval z / P.eval z)‖ ^ 2 ≤
            C * (E * N) ^ 2 * (1 - ‖P.eval z * Real.exp (k z)‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_norm_fderiv_cutoff_le
  refine ⟨9 * (5 / 2 * C) ^ 2, by positivity,
    fun {P R g k β x z N E} hβ hd hE hgk h1 hN => ?_⟩
  have h0 : 0 ≤ 1 - ‖P.eval z * Real.exp (k z)‖ ^ 2 :=
    sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) h1)
  have h2 : fderiv ℝ (fun w => (cutoff (β w) : ℂ)) x =
      ofRealCLM ∘L (fderiv ℝ cutoff (β x) ∘L fderiv ℝ β x) :=
    (ofRealCLM.hasFDerivAt.comp x ((contDiff_cutoff.differentiable (by simp)
      (β x)).hasFDerivAt.comp x hd.hasFDerivAt)).fderiv
  have h3 := (norm_wirtinger_le (fun w => (cutoff (β w) : ℂ)) x).2
  rw [h2] at h3
  by_cases hx : ‖β x‖ ^ 2 ≤ 1 / 4 ∨ 1 / 2 ≤ ‖β x‖ ^ 2
  · rw [(h (β x)).2 hx, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
      norm_zero] at h3
    rw [norm_le_zero_iff.1 h3, zero_mul, norm_zero, zero_pow two_ne_zero]
    positivity
  · push Not at hx
    have h4 : ‖wirtingerBar (fun w => (cutoff (β w) : ℂ)) x‖ ≤ C * E :=
      h3.trans ((ofRealLI.norm_toContinuousLinearMap_comp).trans_le
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (h _).1 hE (norm_nonneg _) hC)))
    have h5 : 1 / 2 ≤ ‖β x‖ :=
      le_of_sq_le_sq ((by norm_num : (1 / 2 : ℝ) ^ 2 ≤ 1 / 4).trans hx.1.le) (norm_nonneg _)
    have h6 : ‖R.eval z * Real.exp (g z)‖ = ‖β x‖ * ‖R.eval z / P.eval z‖ := by
      have h7 : P.eval z ≠ 0 := fun h7 => by
        rw [hβ, h7, zero_mul, norm_zero] at h5
        norm_num at h5
      rw [hβ, ← norm_mul]
      congr 1
      field_simp
    have h7 := (norm_sub_norm_le_of_abs_sub_le R hgk).1
    rw [h6, norm_mul (R.eval z), norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h7
    have h8 : ‖R.eval z / P.eval z‖ ≤ 5 / 2 * N := by
      have h9 := mul_le_mul_of_nonneg_right h5 (norm_nonneg (R.eval z / P.eval z))
      linarith
    have h10 := one_le_of_norm_sq_lt (P := P) hgk (hβ ▸ hx.2)
    calc _ ≤ (C * E * (5 / 2 * N)) ^ 2 := by
          rw [norm_mul]
          exact pow_le_pow_left₀ (by positivity) (mul_le_mul h4 h8 (norm_nonneg _)
            ((norm_nonneg _).trans h4)) 2
      _ ≤ (C * E * (5 / 2 * N)) ^ 2 * (9 * (1 - ‖P.eval z * Real.exp (k z)‖ ^ 2)) :=
          le_mul_of_one_le_right (sq_nonneg _) h10
      _ = _ := by ring

/-- Fields of the size of the curvature are square integrable. -/
theorem memLp_of_norm_sq_le {q α : ℂ → ℂ} (h : IsVortex κ q α)
    {x : ℂ → EuclideanSpace ℂ (Fin 2)} (hx : Continuous x) {c : ℝ}
    (hc : ∀ z, ‖x z‖ ^ 2 ≤ c * (1 - ‖α z‖ ^ 2)) :
    MemLp x 2 ∧ ∫ z, ‖x z‖ ^ 2 ≤ c * ∫ z, (1 - ‖α z‖ ^ 2) := by
  have h1 := h.integrable.const_mul c
  have h2 : Integrable fun z => ‖x z‖ ^ 2 :=
    h1.mono' (hx.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hc z)
  exact ⟨(memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).2 h2,
    (integral_mono h2 h1 hc).trans_eq (integral_const_mul _ _)⟩

/-- The variations along polynomials are of the size of the curvature. -/
theorem exists_norm_sq_mode_le (hκ : 0 < κ) (E : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {P R : ℂ[X]} {g k : ℂ → ℝ}
    {z : ℂ} {N : ℝ}, DifferentiableAt ℝ g z →
      ‖fderiv ℝ (fun w => P.eval w * Real.exp (g w)) z‖ ≤ E → |g z - k z| ≤ 1 / 8 →
        ‖P.eval z * Real.exp (k z)‖ ≤ 1 → ‖R.eval z‖ * Real.exp (k z) ≤ N →
          ‖mode κ P g R z‖ ^ 2 ≤ C * N ^ 2 * (1 - ‖P.eval z * Real.exp (k z)‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_norm_sq_wirtingerBar_cutoff_le
  refine ⟨2 / κ * C * E ^ 2 + 9 * (5 / 4) ^ 2, by positivity,
    fun {P R g k z N} hg hE hgk h1 hN => ?_⟩
  have h0 : 0 ≤ 1 - ‖P.eval z * Real.exp (k z)‖ ^ 2 :=
    sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) h1)
  have h2 := h (β := fun w => P.eval w * Real.exp (g w)) (R := R) rfl
    ((P.differentiableAt.restrictScalars ℝ).fun_mul
      (ofRealCLM.differentiableAt.comp z hg.exp)) hE hgk h1 hN
  have h3 : ‖(1 - cutoff (P.eval z * Real.exp (g z))) * (R.eval z * Real.exp (g z))‖ ^ 2 ≤
      9 * (5 / 4) ^ 2 * N ^ 2 * (1 - ‖P.eval z * Real.exp (k z)‖ ^ 2) := by
    obtain h3 | h3 := le_or_gt (1 / 2) (‖P.eval z * Real.exp (g z)‖ ^ 2)
    · rw [cutoff_eq_one h3, ofReal_one, sub_self, zero_mul, norm_zero, zero_pow two_ne_zero]
      positivity
    · have h4 := cutoff_mem (P.eval z * Real.exp (g z))
      have h5 : ‖(1 - cutoff (P.eval z * Real.exp (g z)) : ℂ)‖ ≤ 1 := by
        rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg (sub_nonneg.2 h4.2)]
        linarith [h4.1]
      have h6 := (norm_sub_norm_le_of_abs_sub_le R hgk).1
      rw [norm_mul (R.eval z) (Real.exp (k z)), norm_real (Real.exp (k z)),
        Real.norm_of_nonneg (Real.exp_pos _).le] at h6
      calc _ ≤ (5 / 4 * N) ^ 2 := by
            rw [norm_mul]
            exact pow_le_pow_left₀ (by positivity) ((mul_le_of_le_one_left (norm_nonneg _) h5).trans
              (h6.trans (by linarith))) 2
        _ ≤ (5 / 4 * N) ^ 2 * (9 * (1 - ‖P.eval z * Real.exp (k z)‖ ^ 2)) :=
            le_mul_of_one_le_right (sq_nonneg _) (one_le_of_norm_sq_lt hgk h3)
        _ = _ := by ring
  have h4 : ‖mode κ P g R z‖ ^ 2 = 2 / κ * ‖wirtingerBar (fun w =>
      (cutoff (P.eval w * Real.exp (g w)) : ℂ)) z * (R.eval z / P.eval z)‖ ^ 2 +
      ‖(1 - cutoff (P.eval z * Real.exp (g z))) * (R.eval z * Real.exp (g z))‖ ^ 2 := by
    have h4 : ‖(2 * (I / √(2 * κ)) : ℂ)‖ ^ 2 = 2 / κ := by
      rw [norm_mul, norm_div, norm_I, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        div_pow, Real.sq_sqrt (by positivity), norm_ofNat]
      field_simp
    rw [← h4, ← mul_pow, ← norm_mul, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    congr 3
    simp only [mode, Matrix.cons_val_zero]
    ring
  rw [h4]
  have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 / κ by positivity)
  linarith

/-- **The derivative of the part along a polynomial** is bounded by the adjoint equation. -/
theorem IsSheets.exists_norm_wirtinger_le (ha : IsSheets τ φ S a) (hκ : 0 < κ) :
    ∃ K ε S' : ℝ, 0 < ε ∧ S ≤ S' ∧ ∀ (ρ T : ℝ) (g : ℂ → ℂ → ℝ)
      (r u : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)) (R : ℂ[X]) (b : ℂ) (N : ℝ), 1 ≤ ρ → S' ≤ T →
      IsNearPotential κ ρ τ φ T ε (sheetPolynomial ρ a) g → IsEndField τ φ T 1 m r →
      IsEndField τ φ T 0 (m + 1) u → (∀ b z, u b z 0 = 0) → T < b.re →
      (∀ z, ‖R.eval z‖ * Real.exp (potential κ (sheetPolynomial ρ a b) z) ≤ N) →
        ‖2 * wirtinger (fun c =>
            ∫ z, inner ℂ (mode κ (sheetPolynomial ρ a c) (g c) R z) (r c z)) b‖ ^ 2 ≤
          K * N ^ 2 * ∫ z, (‖adjointFirst κ ρ (sheetPolynomial ρ a) g r u b z‖ ^ 2 +
            ‖adjointSecond κ ρ (sheetPolynomial ρ a) g r u b z‖ ^ 2) := by
  obtain ⟨D, hD⟩ := ha.exists_forall_slow hκ
  obtain ⟨ε, S', hε, hS, h⟩ := hD (1 / 8) (by norm_num)
  obtain ⟨A, hA, hu⟩ := exists_integral_one_sub_le hκ m
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_sq_mode_le hκ D
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_sq_wirtingerBar_cutoff_le
  refine ⟨2 * A * (C₁ + 2 / κ * C₂), ε, S', hε, hS,
    fun ρ T g r u R b N hρ hT hg hr hu' hu0 hb hN => ?_⟩
  have hρ0 : ρ ≠ 0 := (one_pos.trans_le hρ).ne'
  have ha' := ha.mono (hS.trans hT)
  have hp := ha'.isEndPair hg
  have hPm := monic_sheetPolynomial ρ a b
  have hk := potential_spec hκ hPm.1
  have hh (z : ℂ) := h ρ T g b z hρ hT hg hb
  obtain ⟨hw, hd⟩ := ha'.wirtinger_integral_mode hκ hρ0 hg hr hu' hu0 hb R
  obtain ⟨hx, hy⟩ := ha'.isEndField_adjoint hg hr hu'
  set P := sheetPolynomial ρ a
  set x := adjointFirst κ ρ P g r u
  set y := adjointSecond κ ρ P g r u
  obtain ⟨l1, i1⟩ := memLp_of_norm_sq_le (x := mode κ (P b) (g b) R) hk.2
    (contDiff_fiber (ha'.contDiffOn_mode hκ hg R) hb).continuous fun z =>
      h1 (differentiableAt_fiber_base hg.contDiffOn hb z).1 (hh z).2.1 (hh z).1.1
        (hk.2.norm_le_one z) (hN z)
  obtain ⟨l2, i2⟩ := memLp_of_norm_sq_le hk.2 hw (c := 2 / κ * C₂ * N ^ 2) fun z => by
    have h5 := h2 (P := P b) (R := R) (g := g b) (β := fun c => endSection P g c z) (x := b) rfl
      (differentiableAt_fiber_base hp.contDiffOn_section hb z).2 (hh z).2.2.1 (hh z).1.1
      (hk.2.norm_le_one z) (hN z)
    have h6 : ‖modeShift κ ρ P g R b z‖ ^ 2 = 2 / (κ * ρ ^ 2) * ‖wirtingerBar (fun c =>
        (cutoff (endSection P g c z) : ℂ)) b * (R.eval z / (P b).eval z)‖ ^ 2 := by
      have h7 : ‖-(2 * I / (ρ * √(2 * κ)) : ℂ)‖ ^ 2 = 2 / (κ * ρ ^ 2) := by
        rw [norm_neg, norm_div, norm_mul, norm_mul, norm_I, norm_real, norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_ofNat, div_pow, mul_pow _ √(2 * κ),
          Real.sq_sqrt (by positivity), Real.norm_eq_abs, sq_abs]
        field_simp
      rw [← h7, ← mul_pow, ← norm_mul, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [modeShift]
    have h7 : 0 ≤ 1 - ‖(P b).eval z * Real.exp (potential κ (P b) z)‖ ^ 2 :=
      sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) (hk.2.norm_le_one z))
    rw [h6]
    refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans ?_
    have h8 : 2 / (κ * ρ ^ 2) * (C₂ * (1 / 8 * ρ * N) ^ 2 *
        (1 - ‖(P b).eval z * Real.exp (potential κ (P b) z)‖ ^ 2)) = 1 / 64 * (2 / κ * C₂ * N ^ 2 *
          (1 - ‖(P b).eval z * Real.exp (potential κ (P b) z)‖ ^ 2)) := by
      field_simp
      ring
    rw [h8]
    exact mul_le_of_le_one_left (by positivity) (by norm_num)
  have hL {k l : ℤ} {x : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)} (hx : IsEndField τ φ T k l x) :
      MemLp (x b) 2 := (contDiff_fiber hx.contDiff.contDiffOn
    hb).continuous.memLp_of_hasCompactSupport (hx.hasEndSupport.hasCompactSupport b)
  have h6 := norm_integral_inner_sq_le l1 (hL hx)
  have h7 := norm_integral_inner_sq_le l2 (hL hy)
  have hA' := hu hPm.1 hPm.2
  have hX : 0 ≤ ∫ z, ‖x b z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  have hY : 0 ≤ ∫ z, ‖y b z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  have h8 := h6.trans (mul_le_mul_of_nonneg_right
    (i1.trans (mul_le_mul_of_nonneg_left hA' (by positivity))) hX)
  have h9 := h7.trans (mul_le_mul_of_nonneg_right
    (i2.trans (mul_le_mul_of_nonneg_left hA' (by positivity))) hY)
  rw [hd, integral_add ((hL hx).integrable_norm_pow two_ne_zero)
    ((hL hy).integrable_norm_pow two_ne_zero)]
  have h10 {u v : ℂ} {s t : ℝ} (hu : ‖u‖ ^ 2 ≤ s) (hv : ‖v‖ ^ 2 ≤ t) :
      ‖u - v‖ ^ 2 ≤ 2 * (s + t) := by
    have h11 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2
    linarith [sq_nonneg (‖u‖ - ‖v‖)]
  refine (h10 h9 h8).trans ?_
  have h11 : 0 ≤ 2 * A * N ^ 2 * (C₁ * (∫ z, ‖y b z‖ ^ 2) + 2 / κ * C₂ * ∫ z, ‖x b z‖ ^ 2) := by
    positivity
  linarith

end SeibergWitten.VortexEnd

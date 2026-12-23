/-
The parts of a field along powers on an end with many sheets.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.ModeDerivative
import Canon.Lemmas.SeibergWitten.VortexEnd.Slices
import Canon.Lemmas.SeibergWitten.VortexEnd.Squares
import Canon.Lemmas.SeibergWitten.VortexEnd.Weights
import Mathlib.Algebra.Order.Chebyshev

/-!
# The parts of a field along powers

On an end with many sheets the scalar products of a field with the variations of the section along
the powers of the coordinate are sections of flat line bundles over the cylinder. The adjoint of the
linearised equation bounds them in a weighted norm, and together with the linearised equation along
the planes they bound the field.

## Main results

* `SeibergWitten.VortexEnd.IsSheets.integral_inner_mode`: the sections.
* `SeibergWitten.VortexEnd.IsSheets.exists_integral_part_le`: their bound.
* `SeibergWitten.VortexEnd.IsSheets.exists_integral_plane_le`: the bound for the field on a plane.
-/

open Complex Filter MeasureTheory Set Metric Topology Polynomial SeibergWitten.PlaneVortex
  StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Real

noncomputable section

namespace SeibergWitten.VortexEnd

variable {κ ρ τ φ S ε : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ} {g : ℂ → ℂ → ℝ} {b : ℂ}
  {r : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}

/-- The integral over the quotient is one over a period of the cylinder. -/
theorem HasEndSupport.endIntegral_eq_integral {f : ℂ × ℂ → ℝ} (h : HasEndSupport S f)
    (hf : Continuous f) (hτ : 0 ≤ τ) :
    Integrable (fun p : ℝ × ℝ => ∫ z, f (⟨p.1, p.2⟩, z)) (periodMeasure τ) ∧
      endIntegral τ (fun b z => f (b, z)) = ∫ p, (∫ z, f (⟨p.1, p.2⟩, z)) ∂periodMeasure τ := by
  obtain ⟨R, hR⟩ := h.exists_eq_zero
  have h0 (b : ℂ) (hb : R ≤ |b.re|) : ∫ z, f (b, z) = 0 := by simp only [hR b hb, integral_zero]
  have hc : Continuous fun b => ∫ z, f (b, z) := by
    obtain ⟨S', N, -, h1⟩ := h
    have h2 (b : ℂ) : ∫ z, f (b, z) = ∫ z in closedBall 0 N, f (b, z) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => h1 (b, z)
        (.inr (.inr (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)).le))).symm
    simp only [h2]
    exact continuous_parametric_integral_of_continuous (f := fun b z => f (b, z)) hf
      (isCompact_closedBall 0 N)
  exact ⟨integrable_period hc h0, integral_period hτ hc h0⟩

/-- The values of a polynomial of small degree, in terms of its leading coefficients. -/
theorem eval_eq_sum_coeff {R : ℂ[X]} (hR : R.degree < m) (z : ℂ) :
    R.eval z = ∑ k : Fin m, R.coeff (m - 1 - k) * z ^ (m - 1 - k : ℕ) := by
  rw [eval_eq_sum, ← sum_fin (fun e a => a * z ^ e) (by simp) hR, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fin.revPerm_apply, Fin.val_rev, show m - (k + 1) = m - 1 - (k : ℕ) by omega]

/-- The part of a field along a polynomial is bounded by the parts along the powers. -/
theorem norm_integral_inner_mode_le_sum {P R : ℂ[X]} {g : ℂ → ℝ} {x : ℂ → EuclideanSpace ℂ (Fin 2)}
    (hR : R.degree < m) (hi : ∀ j : ℕ, Integrable fun z => inner ℂ (mode κ P g (X ^ j) z) (x z)) :
    ‖∫ z, inner ℂ (mode κ P g R z) (x z)‖ ≤ ∑ k : Fin m, ‖R.coeff (m - 1 - k)‖ *
      ‖∫ z, inner ℂ (mode κ P g (X ^ (m - 1 - k : ℕ)) z) (x z)‖ := by
  have h1 (R : ℂ[X]) (z : ℂ) : mode κ P g R z = R.eval z • mode κ P g 1 z := by
    ext i
    fin_cases i <;> simp [mode] <;> ring
  have h2 (z : ℂ) : inner ℂ (mode κ P g R z) (x z) = ∑ k : Fin m, conj (R.coeff (m - 1 - k)) *
      inner ℂ (mode κ P g (X ^ (m - 1 - k : ℕ)) z) (x z) := by
    simp only [h1 R, h1 (X ^ _), inner_smul_left, ← mul_assoc, ← Finset.sum_mul,
      eval_eq_sum_coeff hR, map_sum, map_mul, eval_pow, eval_X]
  simp only [h2]
  rw [integral_finsetSum _ fun k _ => (hi _).const_mul _]
  refine norm_sum_le_of_le _ fun k _ => ?_
  rw [integral_const_mul, norm_mul, norm_conj]

/-- The variations along powers under the rotation. -/
theorem IsSheets.mode_apply_add (ha : IsSheets τ φ S a)
    (hg : IsNearPotential κ ρ τ φ S ε (sheetPolynomial ρ a) g) (hb : S < b.re) (j : ℕ) (z : ℂ) :
    mode κ (sheetPolynomial ρ a (b + τ * I)) (g (b + τ * I)) (X ^ j) (exp (-(φ * I)) * z) =
      !₂[exp ((m - j - 1) * φ * I) * mode κ (sheetPolynomial ρ a b) (g b) (X ^ j) z 0,
        exp (-(j * φ * I)) * mode κ (sheetPolynomial ρ a b) (g b) (X ^ j) z 1] := by
  have hp := ha.isEndPair hg
  have hP := ha.eval_sheetPolynomial_add ρ hb z
  have hχ : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ =>
      (cutoff (endSection (sheetPolynomial ρ a) g p.1 p.2) : ℂ)) {p | S < p.1.re} :=
    (ofRealCLM.contDiff.comp contDiff_cutoff).comp_contDiffOn hp.contDiffOn_section
  have hχ1 (b z : ℂ) (hb : S < b.re) :
      cutoff (endSection (sheetPolynomial ρ a) g (b + τ * I) (exp (-(φ * I)) * z)) =
        cutoff (endSection (sheetPolynomial ρ a) g b z) := by
    have h1 : ‖exp (-((m : ℤ) * φ * I))‖ = 1 := by simp [norm_exp]
    rw [cutoff, cutoff, hp.section_apply_add b z hb, norm_mul, h1, one_mul]
  have h1 := (wirtinger_apply_add (φ := φ) (c := 1)
    (f := fun b z => (cutoff (endSection (sheetPolynomial ρ a) g b z) : ℂ)) hχ
    (fun b z hb => by rw [hχ1 b z hb, one_mul]) hb z).1.2
  rw [one_mul] at h1
  set P := sheetPolynomial ρ a
  have h2 : wirtingerBar (fun w => (cutoff ((P (b + τ * I)).eval w *
      Real.exp (g (b + τ * I) w)) : ℂ)) (exp (-(φ * I)) * z) = exp (-(φ * I)) *
        wirtingerBar (fun w => (cutoff ((P b).eval w * Real.exp (g b w)) : ℂ)) z := h1
  have h3 : cutoff ((P (b + τ * I)).eval (exp (-(φ * I)) * z) *
      Real.exp (g (b + τ * I) (exp (-(φ * I)) * z))) =
        cutoff ((P b).eval z * Real.exp (g b z)) := hχ1 b z hb
  have h4 : (exp (-(φ * I)) * z) ^ j = exp (-(j * φ * I)) * z ^ j := by
    rw [mul_pow, ← exp_nat_mul]
    ring_nf
  have h5 : exp ((m - j - 1) * φ * I) * exp (-(m * φ * I)) =
      exp (-(φ * I)) * exp (-(j * φ * I)) := by
    rw [← exp_add, ← exp_add]
    ring_nf
  simp only [mode, Matrix.cons_val_zero, Matrix.cons_val_one, h2, h3]
  simp only [hP, hg.apply_add b z hb, eval_pow, eval_X, h4]
  ext i
  fin_cases i
  · simp only [Matrix.cons_val_zero, Fin.zero_eta]
    have h6 := exp_ne_zero (-(m * φ * I))
    rw [mul_div_mul_comm, ← mul_div_cancel_right₀ (exp ((m - j - 1) * φ * I)) h6, h5]
    ring
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one]
    ring

/-- The scalar product of a field with a variation. -/
theorem IsSheets.inner_mode (ha : IsSheets τ φ S a) (hκ : 0 < κ)
    (hg : IsNearPotential κ ρ τ φ S ε (sheetPolynomial ρ a) g) (hr : IsEndField τ φ S 1 m r)
    (R : ℂ[X]) :
    ContDiff ℝ ∞ (fun p : ℂ × ℂ =>
        inner ℂ (mode κ (sheetPolynomial ρ a p.1) (g p.1) R p.2) (r p.1 p.2)) ∧
      HasEndSupport S fun p : ℂ × ℂ =>
        inner ℂ (mode κ (sheetPolynomial ρ a p.1) (g p.1) R p.2) (r p.1 p.2) := by
  obtain ⟨S', N, hS, h0⟩ := hr.eq_zero
  have s1 : HasEndSupport S fun p : ℂ × ℂ =>
      inner ℂ (mode κ (sheetPolynomial ρ a p.1) (g p.1) R p.2) (r p.1 p.2) :=
    ⟨S', N, hS, fun p hp => by simp [h0 p.1 p.2 hp]⟩
  exact ⟨s1.contDiff ((ha.contDiffOn_mode hκ hg R).inner ℂ hr.contDiff.contDiffOn), s1⟩

/-- **The part of a field along a power** is a section of a flat line bundle over the cylinder. -/
theorem IsSheets.integral_inner_mode (ha : IsSheets τ φ S a) (hκ : 0 < κ)
    (hg : IsNearPotential κ ρ τ φ S ε (sheetPolynomial ρ a) g) (hr : IsEndField τ φ S 1 m r)
    (j : ℕ) : ContDiff ℝ ∞ (fun b =>
        ∫ z, inner ℂ (mode κ (sheetPolynomial ρ a b) (g b) (X ^ j) z) (r b z)) ∧
      (∀ b : ℂ, ∫ z, inner ℂ (mode κ (sheetPolynomial ρ a (b + τ * I)) (g (b + τ * I)) (X ^ j) z)
          (r (b + τ * I) z) = exp (-((m - j) * φ * I)) *
        ∫ z, inner ℂ (mode κ (sheetPolynomial ρ a b) (g b) (X ^ j) z) (r b z)) ∧
      ∃ R : ℝ, ∀ b : ℂ, R ≤ |b.re| →
        ∫ z, inner ℂ (mode κ (sheetPolynomial ρ a b) (g b) (X ^ j) z) (r b z) = 0 := by
  obtain ⟨c1, s1⟩ := ha.inner_mode hκ hg hr (X ^ j)
  obtain ⟨S', N, hS, h0⟩ := hr.eq_zero
  refine ⟨(s1.contDiff_integral c1).1, fun b => ?_, ?_⟩
  · rw [← integral_comp_rotation φ, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    beta_reduce
    obtain hb | hb := lt_or_ge S b.re
    · rw [ha.mode_apply_add hg hb, hr.apply_add]
      simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, map_mul, ← exp_conj, conj_I, conj_ofReal, map_sub, map_natCast,
        map_one, map_neg]
      have h1 : exp (-((1 : ℤ) * φ * I)) * exp ((m - j - 1) * φ * -I) =
          exp (-((m - j) * φ * I)) := by
        rw [← exp_add]
        push_cast
        ring_nf
      have h2 : exp (-((m : ℤ) * φ * I)) * exp (-(j * φ * -I)) = exp (-((m - j) * φ * I)) := by
        rw [← exp_add]
        push_cast
        ring_nf
      linear_combination (r b z 0 * conj (mode κ (sheetPolynomial ρ a b) (g b) (X ^ j) z 0)) * h1 +
        (r b z 1 * conj (mode κ (sheetPolynomial ρ a b) (g b) (X ^ j) z 1)) * h2
    · have h1 := h0 b z (.inl (hb.trans hS.le))
      have h2 := h0 (b + τ * I) (exp (-(φ * I)) * z) (.inl (by simpa using hb.trans hS.le))
      rw [h1, h2, inner_zero_right, inner_zero_right, mul_zero]
  · obtain ⟨R, hR⟩ := s1.exists_eq_zero
    exact ⟨R, fun b hb => by simp only [hR b hb, integral_zero]⟩

/-- **The part of a field along a power** is bounded by the adjoint equation, with a weight. -/
theorem IsSheets.exists_integral_part_le (ha : IsSheets τ φ S a) (hκ : 0 < κ) (hτ : 0 < τ)
    {ι : Type*} {T : Finset ι} {μ : ι → ℝ} {j : ℕ} {M S₁ : ℝ} (hμ : ∀ i ∈ T, 0 < μ i)
    (hT : ∀ A ⊆ T, ∀ N : ℤ, τ * ∑ i ∈ A, μ i ≠ (m - j) * φ + 2 * π * N)
    (hM : ∀ (ρ : ℝ) (b z : ℂ), 0 < ρ → S₁ < b.re → (∏ i ∈ T, (1 + ρ * Real.exp (-(μ i * b.re)))) *
      (‖z‖ ^ j * Real.exp (potential κ (sheetPolynomial ρ a b) z)) ≤ M) :
    ∃ K ε S' : ℝ, 0 ≤ K ∧ 0 < ε ∧ S ≤ S' ∧ ∀ (ρ R : ℝ) (g : ℂ → ℂ → ℝ)
      (r u : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)), 1 ≤ ρ → S' ≤ R →
      IsNearPotential κ ρ τ φ R ε (sheetPolynomial ρ a) g → IsEndField τ φ R 1 m r →
      IsEndField τ φ R 0 (m + 1) u →
      Integrable (fun p : ℝ × ℝ => ((∏ i ∈ T, (1 + ρ * Real.exp (-(μ i * p.1)))) *
        ‖∫ z, inner ℂ (mode κ (sheetPolynomial ρ a ⟨p.1, p.2⟩) (g ⟨p.1, p.2⟩) (X ^ j) z)
          (r ⟨p.1, p.2⟩ z)‖) ^ 2) (periodMeasure τ) ∧
      ∫ p : ℝ × ℝ, ((∏ i ∈ T, (1 + ρ * Real.exp (-(μ i * p.1)))) *
        ‖∫ z, inner ℂ (mode κ (sheetPolynomial ρ a ⟨p.1, p.2⟩) (g ⟨p.1, p.2⟩) (X ^ j) z)
          (r ⟨p.1, p.2⟩ z)‖) ^ 2 ∂periodMeasure τ ≤
        K * endIntegral τ fun b z => ‖adjointFirst κ ρ (sheetPolynomial ρ a) g r u b z‖ ^ 2 +
          ‖adjointSecond κ ρ (sheetPolynomial ρ a) g r u b z‖ ^ 2 := by
  obtain ⟨K₁, h1⟩ := exists_integral_prod_weight_le (θ := (m - j) * φ) hτ hμ hT
  obtain ⟨K₂, ε, S₂, hε, hS₂, h2⟩ := ha.exists_norm_wirtinger_le hκ
  refine ⟨|K₁| * (|K₂| * M ^ 2), ε, max S₁ S₂, by positivity, hε, hS₂.trans (le_max_right _ _),
    fun ρ R g r u hρ hR hg hr hu => ?_⟩
  obtain ⟨hR₁, hR₂⟩ := max_le_iff.1 hR
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have ha' := ha.mono (hS₂.trans hR₂)
  obtain ⟨l1, l2, N, l3⟩ := ha'.integral_inner_mode hκ hg hr j
  set l : ℂ → ℂ := fun b => ∫ z, inner ℂ (mode κ (sheetPolynomial ρ a b) (g b) (X ^ j) z) (r b z)
    with hl
  have h1 := h1 ρ l hρ0 l1 (fun b => (l2 b).trans (by push_cast; rfl)) ⟨N, l3⟩
  set W : ℝ → ℝ := fun s => ∏ i ∈ T, (1 + ρ * Real.exp (-(μ i * s)))
  have hl0 : Continuous fun b : ℂ => (W b.re * ‖l b‖) ^ 2 := by
    have := l1.continuous
    fun_prop
  have hl1 (b : ℂ) (hb : N ≤ |b.re|) : (W b.re * ‖l b‖) ^ 2 = 0 := by
    rw [show l b = 0 from l3 b hb]
    simp
  refine ⟨integrable_period hl0 hl1, (integral_period hτ.le hl0 hl1).symm.trans_le (h1.trans ?_)⟩
  have hW (s : ℝ) : 0 < W s := Finset.prod_pos fun i _ => by positivity
  have hu' := hu.component.2
  obtain ⟨hx, hy⟩ := ha'.isEndField_adjoint hg hr hu'
  obtain ⟨c1, s1⟩ := hx.norm_sq_add hy
  obtain ⟨i1, e1⟩ := s1.endIntegral_eq_integral c1 hτ.le
  have h3 := endIntegral_adjoint_le ha' hτ hg hr hu
  rw [e1] at h3
  set G : ℂ → ℝ := fun b => ∫ z, (‖adjointFirst κ ρ (sheetPolynomial ρ a) g r
    (fun b z => !₂[0, u b z 1]) b z‖ ^ 2 + ‖adjointSecond κ ρ (sheetPolynomial ρ a) g r
      (fun b z => !₂[0, u b z 1]) b z‖ ^ 2)
  have hG (b : ℂ) : 0 ≤ G b := integral_nonneg fun z => by positivity
  have hK : Continuous fun b : ℂ => (W b.re * ‖2 * wirtinger l b‖) ^ 2 := by
    have := (contDiff_wirtinger l1).1.continuous
    fun_prop
  have hK0 (b : ℂ) (hb : N + 1 ≤ |b.re|) : (W b.re * ‖2 * wirtinger l b‖) ^ 2 = 0 := by
    rw [wirtinger, fderiv_eq_zero_of_lt l3 hb]
    simp
  have h4 (b : ℂ) : (W b.re * ‖2 * wirtinger l b‖) ^ 2 ≤ |K₂| * M ^ 2 * G b := by
    obtain hb | hb := lt_or_ge R b.re
    · have h5 := h2 ρ R g r _ (X ^ j) b (M / W b.re) hρ hR₂ hg hr hu' (fun b z => rfl) hb
          fun z => by
        rw [le_div_iff₀ (hW _), mul_comm, eval_pow, eval_X, norm_pow]
        exact hM ρ b z hρ0 (hR₁.trans_lt hb)
      calc _ = W b.re ^ 2 * ‖2 * wirtinger l b‖ ^ 2 := mul_pow _ _ _
        _ ≤ W b.re ^ 2 * (K₂ * (M / W b.re) ^ 2 * G b) :=
            mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
        _ = K₂ * (M ^ 2 * G b) := by
            have := (hW b.re).ne'
            field_simp
        _ ≤ |K₂| * (M ^ 2 * G b) :=
            mul_le_mul_of_nonneg_right (le_abs_self K₂) (mul_nonneg (sq_nonneg M) (hG b))
        _ = _ := (mul_assoc _ _ _).symm
    · obtain ⟨S₃, N', hS₃, h0⟩ := hr.eq_zero
      have h5 : l =ᶠ[𝓝 b] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds
          (hb.trans_lt hS₃)] with c hc
        simp [hl, h0 c _ (.inl (le_of_lt hc))]
      rw [(wirtinger_congr h5).1, (wirtinger_zero b).1, mul_zero, norm_zero, mul_zero,
        zero_pow two_ne_zero]
      exact mul_nonneg (by positivity) (hG b)
  rw [integral_period hτ.le hK hK0]
  have h5 : ∫ p, (W (⟨p.1, p.2⟩ : ℂ).re * ‖2 * wirtinger l ⟨p.1, p.2⟩‖) ^ 2 ∂periodMeasure τ ≤
      |K₂| * M ^ 2 * endIntegral τ fun b z =>
        ‖adjointFirst κ ρ (sheetPolynomial ρ a) g r u b z‖ ^ 2 +
          ‖adjointSecond κ ρ (sheetPolynomial ρ a) g r u b z‖ ^ 2 := by
    refine (integral_mono (integrable_period hK hK0) (i1.const_mul _) fun p => h4 _).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_right (le_abs_self K₁) (integral_nonneg fun p => sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left h5 (abs_nonneg K₁))

/-- The fields on a plane are bounded by the equations along it and the parts along the powers. -/
theorem IsSheets.exists_integral_plane_le (ha : IsSheets τ φ S a) (hκ : 0 < κ)
    {W : Fin m → ℝ → ℂ → ℝ} {M S₁ : ℝ}
    (hW : ∀ (ρ : ℝ) (b : ℂ), 0 < ρ → S₁ < b.re → ∀ R : ℂ[X], R.degree < m →
      (∀ z, ‖R.eval z‖ * Real.exp (potential κ (sheetPolynomial ρ a b) z) ≤ 1) → ∀ k : Fin m,
        ‖R.coeff (m - 1 - k)‖ ≤ M * W k ρ b) : ∃ K ε S' : ℝ, 0 ≤ K ∧ 0 < ε ∧ S ≤ S' ∧
      ∀ (ρ R : ℝ) (g : ℂ → ℂ → ℝ) (r u : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)) (b : ℂ), 1 ≤ ρ →
        S' ≤ R → IsNearPotential κ ρ τ φ R ε (sheetPolynomial ρ a) g → IsEndField τ φ R 1 m r →
          IsEndField τ φ R 0 (m + 1) u → ∫ z, (‖r b z‖ ^ 2 + ‖u b z‖ ^ 2) ≤
            K * ((∫ z, (‖adjointLinearised κ (realConnection (g b))
                (endSection (sheetPolynomial ρ a) g b) (u b) z‖ ^ 2 +
              ‖linearised κ (realConnection (g b)) (endSection (sheetPolynomial ρ a) g b)
                (r b) z‖ ^ 2)) +
              ∑ k : Fin m, (W k ρ b * ‖∫ z, inner ℂ (mode κ (sheetPolynomial ρ a b) (g b)
                (X ^ (m - 1 - k : ℕ)) z) (r b z)‖) ^ 2) := by
  obtain ⟨K₁, ε₁, hε₁, h1⟩ := exists_integral_norm_sq_le hκ m
  obtain ⟨D, hD⟩ := ha.exists_forall_slow hκ
  obtain ⟨ε, S₂, hε, hS₂, h2⟩ := hD ε₁ hε₁
  refine ⟨|K₁| * (1 + M ^ 2 * m), ε, max S₁ S₂, by positivity, hε, hS₂.trans (le_max_right _ _),
    fun ρ R g r u b hρ hR hg hr hu => ?_⟩
  obtain ⟨hR₁, hR₂⟩ := max_le_iff.1 hR
  have ha' := ha.mono (hS₂.trans hR₂)
  have hp := ha'.isEndPair hg
  have hA := hp.isEndField_linearised (κ := κ) hr
  have hB := hp.isEndField_adjointLinearised (κ := κ) hu
  have hi {k l : ℤ} {x : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)} (hx : IsEndField τ φ R k l x) :
      Integrable fun z => ‖x b z‖ ^ 2 :=
    (hx.hasEndSupport.map₂ hx.hasEndSupport (F := fun x _ => ‖x‖ ^ 2) (by simp)).integrable
      (hx.contDiff.continuous.norm.pow 2) b
  set l : Fin m → ℂ := fun k => ∫ z, inner ℂ (mode κ (sheetPolynomial ρ a b) (g b)
    (X ^ (m - 1 - k : ℕ)) z) (r b z)
  rw [integral_add (hi hr) (hi hu), integral_add (hi hB) (hi hA)]
  set I₁ := ∫ z, ‖adjointLinearised κ (realConnection (g b)) (endSection (sheetPolynomial ρ a) g b)
    (u b) z‖ ^ 2
  set I₂ := ∫ z, ‖linearised κ (realConnection (g b)) (endSection (sheetPolynomial ρ a) g b)
    (r b) z‖ ^ 2
  have hI₂ : 0 ≤ I₂ := integral_nonneg fun z => sq_nonneg _
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun z => sq_nonneg _
  have hL : 0 ≤ ∑ k, (W k ρ b * ‖l k‖) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have h3 : (∫ z, ‖r b z‖ ^ 2) + ∫ z, ‖u b z‖ ^ 2 ≤
      |K₁| * (I₂ + M ^ 2 * m * (∑ k, (W k ρ b * ‖l k‖) ^ 2) + I₁) := by
    obtain hb | hb := lt_or_ge R b.re
    · obtain ⟨hPm, hPd⟩ := monic_sheetPolynomial ρ a b
      have h3 {k l : ℤ} {x : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)} (hx : IsEndField τ φ R k l x) :=
        h1 hPm hPd (contDiff_fiber hg.contDiffOn hb) (fun z => (h2 ρ R g b z hρ hR₂ hg hb).1) (x b)
          (contDiff_fiber hx.contDiff.contDiffOn hb) (hx.hasEndSupport.hasCompactSupport b)
      have h4 := (h3 hr).2 (M * ∑ k, W k ρ b * ‖l k‖) fun Q hQ hQ1 => by
        refine (norm_integral_inner_mode_le_sum hQ fun j => ?_).trans ?_
        · obtain ⟨c1, s1⟩ := ha'.inner_mode hκ hg hr (X ^ j)
          exact s1.integrable c1.continuous b
        · rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hW ρ b (one_pos.trans_le hρ) (hR₁.trans_lt hb) Q hQ
            hQ1 k) (norm_nonneg _)
      have h5 := mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun k => W k ρ b * ‖l k‖)) (sq_nonneg M)
      rw [Finset.card_univ, Fintype.card_fin, ← mul_pow, ← mul_assoc] at h5
      have h6 := h4.trans ((mul_le_mul_of_nonneg_right (le_abs_self K₁) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (add_le_add_right h5 _) (abs_nonneg K₁)))
      have h7 := ((h3 hu).1).trans (mul_le_mul_of_nonneg_right (le_abs_self K₁) hI₁)
      rw [mul_add]
      exact add_le_add h6 h7
    · obtain ⟨S₃, N, hS₃, h3⟩ := hr.eq_zero
      obtain ⟨S₄, N', hS₄, h4⟩ := hu.eq_zero
      simp only [h3 b _ (.inl (hb.trans hS₃.le)), h4 b _ (.inl (hb.trans hS₄.le)), norm_zero,
        zero_pow two_ne_zero, integral_zero, add_zero]
      positivity
  refine h3.trans ?_
  rw [mul_assoc |K₁|]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg K₁)
  have h4 := mul_nonneg (by positivity : 0 ≤ M ^ 2 * m) (add_nonneg hI₂ hI₁)
  linarith

end SeibergWitten.VortexEnd

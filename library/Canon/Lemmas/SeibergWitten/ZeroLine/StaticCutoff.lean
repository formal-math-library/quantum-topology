/-
The static Seiberg-Witten equations for a pair that is cut off to the solutions on the planes.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.BetaBounds
import Canon.Lemmas.SeibergWitten.ZeroLine.StaticNear

/-!
# Cutting off near a line of zeros

A pair of a connection and a spinor which is defined near a part of a line of zeros of the
perturbation is continued by the solutions on the planes across the line. We bound the error of the
static equations which arises from this.

## Main results

* `SeibergWitten.ZeroLine.staticValue_planePair`: the equations at the solutions on the planes.
* `SeibergWitten.ZeroLine.exists_norm_staticValue_glued_le`: the error.
-/

open Complex Set SeibergWitten.PlaneVortex SeibergWitten.VortexLine StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ : ℝ} {m : ℂ} {c : ℝ → ℝ} {g : ℝ → ℂ → ℝ}

/-- The static equations at the solutions on the planes. -/
theorem staticValue_planePair (hκ : 0 < κ) (hm : m ≠ 0) (hc : ContDiff ℝ ∞ c)
    (hg : ∀ t, IsPotential κ (c t) m (g t)) (w : ℝ × ℂ → ℂ) (p : ℝ × ℂ) :
    staticValue κ c w (planePair κ m g) p = sliceError κ m g w p := by
  obtain ⟨h0, h1, h2⟩ := staticBasis_apply
  have hP : DifferentiableAt ℝ (planePair κ m g) p :=
    (contDiff_planePair hκ hm hc hg).differentiable (by simp) p
  have hk : (√(2 * κ) : ℂ) ≠ 0 := by
    rw [Ne, ofReal_eq_zero, Real.sqrt_eq_zero (by positivity)]
    positivity
  have hk2 : √(2 * κ) ^ 2 = 2 * κ := Real.sq_sqrt (by positivity)
  -- the derivatives
  have h3 : HasFDerivAt (fun z => planePair κ m g (p.1, z)) _ p.2 :=
    HasFDerivAt.comp (f := fun z => (p.1, z)) p.2 hP.hasFDerivAt (hasFDerivAt_prodMk_right p.1 p.2)
  have h4 (L : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℝ] ℂ) (v : ℂ) :
      L (fderiv ℝ (planePair κ m g) p (0, v)) =
        fderiv ℝ (fun z => L (planePair κ m g (p.1, z))) p.2 v :=
    (congrArg (· v) (L.hasFDerivAt.comp p.2 h3).fderiv).symm
  have h5 : HasDerivAt (fun t => planePair κ m g (t, p.2))
      (fderiv ℝ (planePair κ m g) p (1, 0)) p.1 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t => (t, p.2)) p.1 hP.hasFDerivAt
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have h6 (L : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℝ] ℂ) :
      L (fderiv ℝ (planePair κ m g) p (1, 0)) =
        deriv (fun t => L (planePair κ m g (t, p.2))) p.1 :=
    ((L.hasFDerivAt.comp_hasDerivAt p.1 h5).deriv).symm
  let F (i : Fin 2) : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℝ] ℂ :=
    ((EuclideanSpace.proj i).restrictScalars ℝ).comp (WithLp.fstL 2 ℝ _ _)
  let S (i : Fin 2) : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℝ] ℂ :=
    ((EuclideanSpace.proj i).restrictScalars ℝ).comp (WithLp.sndL 2 ℝ _ _)
  have k0 : (fderiv ℝ (planePair κ m g) p (1, 0)).fst 0 =
      deriv (fun t => realConnection (g t) p.2) p.1 / √(2 * κ) :=
    (h6 (F 0)).trans (deriv_div_const _)
  have k1 : (fderiv ℝ (planePair κ m g) p (1, 0)).fst 1 =
      deriv (fun t => profileSection (g t) p.2) p.1 := h6 (F 1)
  have k2 : (fderiv ℝ (planePair κ m g) p (1, 0)).snd 0 = 0 :=
    (h6 (S 0)).trans (deriv_const _ _)
  have k3 : (fderiv ℝ (planePair κ m g) p (1, 0)).snd 1 =
      deriv (fun t => betaSection m (g t) p.2) p.1 := h6 (S 1)
  have l0 (v : ℂ) : (fderiv ℝ (planePair κ m g) p (0, v)).fst 0 =
      fderiv ℝ (realConnection (g p.1)) p.2 v / √(2 * κ) := by
    have h7 : DifferentiableAt ℝ (realConnection (g p.1)) p.2 :=
      (((contDiff_wirtinger (ofRealCLM.contDiff.comp (hg p.1).contDiff)).2.differentiable
        (by simp) p.2).const_mul (2 * I)).neg
    refine (h4 (F 0) v).trans ?_
    rw [show (fun z => F 0 (planePair κ m g (p.1, z))) = fun z =>
      realConnection (g p.1) z * (√(2 * κ) : ℂ)⁻¹ from rfl, fderiv_mul_const h7]
    simp [-Real.sqrt_mul, div_eq_inv_mul]
  have l1 (v : ℂ) : (fderiv ℝ (planePair κ m g) p (0, v)).fst 1 =
      fderiv ℝ (profileSection (g p.1)) p.2 v := h4 (F 1) v
  have l2 (v : ℂ) : (fderiv ℝ (planePair κ m g) p (0, v)).snd 0 = 0 :=
    (h4 (S 0) v).trans (by simp [S, planePair])
  have l3 (v : ℂ) : (fderiv ℝ (planePair κ m g) p (0, v)).snd 1 =
      fderiv ℝ (betaSection m (g p.1)) p.2 v := h4 (S 1) v
  -- the vortex equations
  have hg0 : DifferentiableAt ℝ (g p.1) p.2 := (hg p.1).contDiff.differentiable (by simp) p.2
  have hα : fderiv ℝ (profileSection (g p.1)) p.2 1 + I * fderiv ℝ (profileSection (g p.1)) p.2 I =
      I * realConnection (g p.1) p.2 * profileSection (g p.1) p.2 := by
    have h7 := (wirtinger_exp_mul hg0 (differentiableAt_id (x := p.2))).2
    have h8 : (fun w => (Real.exp (g p.1 w) : ℂ) * id w) = profileSection (g p.1) :=
      funext fun w => mul_comm _ _
    rw [h8, (wirtinger_of_differentiableAt differentiableAt_id).2] at h7
    rw [fderiv_apply_one_eq, fderiv_apply_I_eq, h7]
    simp only [realConnection, profileSection, id]
    linear_combination (wirtinger (profileSection (g p.1)) p.2 + Real.exp (g p.1 p.2) *
      (wirtingerBar (fun w => (g p.1 w : ℂ)) p.2 * p.2)) * I_mul_I
  have hβ : fderiv ℝ (betaSection m (g p.1)) p.2 1 - I * fderiv ℝ (betaSection m (g p.1)) p.2 I =
      I * conj (realConnection (g p.1) p.2) * betaSection m (g p.1) p.2 := by
    have h7 := (wirtinger_exp_mul hg0.neg (differentiableAt_const (c := m))).1
    have h8 : (fun w => (Real.exp ((-g p.1) w) : ℂ) * m) = betaSection m (g p.1) :=
      funext fun w => mul_comm _ _
    rw [h8] at h7
    have h10 : wirtingerBar (fun w => ((-g p.1) w : ℂ)) p.2 =
        -wirtingerBar (fun w => (g p.1 w : ℂ)) p.2 := by
      have h11 := (wirtinger_const_mul (f := fun w => (g p.1 w : ℂ)) (-1)
        (ofRealCLM.differentiableAt.comp p.2 hg0)).2
      simpa using h11
    have h11 : wirtinger (fun _ : ℂ => m) p.2 = 0 := by simp [wirtinger]
    rw [h10, h11] at h7
    rw [fderiv_apply_one_eq, fderiv_apply_I_eq, h7]
    simp only [realConnection, betaSection, map_neg, map_mul, conj_I, conj_ofNat, Pi.neg_apply]
    linear_combination (wirtingerBar (betaSection m (g p.1)) p.2 - Real.exp (-g p.1 p.2) *
      (conj (wirtingerBar (fun w => (g p.1 w : ℂ)) p.2) * m)) * I_mul_I
  have h9 := curvature_realConnection (hg p.1).contDiff p.2
  rw [(hg p.1).laplacian_eq] at h9
  unfold staticValue
  rw [Fin.sum_univ_three, h0, h1, h2]
  refine ext_parts (fun j => ?_) (fun j => ?_) <;> fin_cases j
  · have h10 : conj (profileSection (g p.1) p.2) * betaSection m (g p.1) p.2 = m * conj p.2 := by
      have h11 : (Real.exp (g p.1 p.2) : ℂ) * Real.exp (-g p.1 p.2) = 1 := by
        rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
      simp only [profileSection, betaSection, map_mul, conj_ofReal]
      linear_combination conj p.2 * m * h11
    simp [-Real.sqrt_mul, staticSymbol, sliceError, bracket, bracketFirst, k0, k2, l2, planePair]
    linear_combination I * √(2 * κ) * h10
  · simp [-Real.sqrt_mul, staticSymbol, sliceError, bracket, bracketFirst, k1, l3, planePair]
    field_simp
    linear_combination -hβ
  · apply Complex.ext
    · simp [sliceError]
    · simp [-Real.sqrt_mul, staticSymbol, sliceError, bracket, bracketSecond, k2, l0, planePair]
      obtain ⟨n1, n2⟩ := norm_sections_sq m (g p.1) p.2
      rw [← Complex.normSq_eq_norm_sq, normSq_apply] at n1 n2
      rw [n1, n2]
      simp [wirtinger, Real.exp_neg] at h9
      have hk0 : √(2 * κ) ≠ 0 := by exact_mod_cast hk
      generalize (Real.exp (2 * g p.1 p.2))⁻¹ = E at h9 ⊢
      field_simp
      rw [hk2]
      linear_combination 2 * h9
  · simp [-Real.sqrt_mul, staticSymbol, sliceError, bracket, bracketSecond, k3, l1, planePair]
    field_simp
    linear_combination hα

/-- The linear part of the static equations is no longer than that of the linearised equations. -/
private theorem norm_part_le (E : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))) :
    ‖(WithLp.toLp 2 (E.fst, !₂[I * (E.snd 0).im, E.snd 1]) :
      WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)))‖ ≤ ‖E‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq E.snd,
    Fin.sum_univ_two]
  refine add_le_add le_rfl ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  refine add_le_add ?_ le_rfl
  have h1 := Complex.abs_im_le_norm (E.snd 0)
  have h2 : ‖I * ((E.snd 0).im : ℂ)‖ = |(E.snd 0).im| := by simp
  simpa [-sq_abs, h2] using pow_le_pow_left₀ (abs_nonneg _) h1 2

/-- The static equations where a pair is cut off. -/
private theorem exists_norm_staticValue_le (κ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {c : ℝ → ℝ} {w : ℝ × ℂ → ℂ}
    {P U : ℝ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))}
    {χ : ℝ × ℂ → ℝ} {p : ℝ × ℂ}, DifferentiableAt ℝ P p → DifferentiableAt ℝ U p →
      DifferentiableAt ℝ χ p → χ p ∈ Set.Icc 0 1 →
        ‖staticValue κ c w (fun q => P q + χ q • (U q - P q)) p‖ ≤
          ‖staticValue κ c w P p‖ + ‖staticValue κ c w U p‖ + 3 * ‖fderiv ℝ χ p‖ * ‖U p - P p‖ +
            C * ‖U p - P p‖ ^ 2 := by
  refine ⟨‖staticTerm κ‖, by positivity, fun {c w P U χ p} hP hU hχ h01 => ?_⟩
  have hD : DifferentiableAt ℝ (fun q => U q - P q) p := hU.sub hP
  have h1 := staticValue_add (κ := κ) (c := c) (w := w) hP hD rfl
  have h2 := staticValue_add (κ := κ) (c := c) (w := w) hP (hχ.fun_smul hD) rfl
  have h3 := norm_staticHessian_smul_sub_le (κ := κ) (m := 0) 0 hχ hD
  rw [staticHessian_eq 0 (hχ.fun_smul hD), staticHessian_eq 0 hD] at h3
  rw [bracket_self, map_smul, map_smul, smul_apply] at h2
  rw [bracket_self] at h1
  rw [map_smul, smul_add, add_sub_add_right_eq_sub] at h3
  rw [h2]
  simp only [add_sub_cancel] at h1
  generalize ∑ i, staticSymbol i (fderiv ℝ (fun q => χ q • (U q - P q)) p (staticBasis i)) = A at *
  generalize ∑ i, staticSymbol i (fderiv ℝ (fun q => U q - P q) p (staticBasis i)) = B at *
  have h4 := norm_part_le (A - χ p • B)
  have h5 := (staticTerm κ).le_opNorm₂ (U p - P p) (U p - P p)
  have h6 : staticValue κ c w P p + (1 / 2 : ℝ) • χ p • χ p • staticTerm κ (U p - P p) (U p - P p) +
      WithLp.toLp 2 ((A + staticTerm κ (P p) (χ p • (U p - P p))).fst,
        !₂[I * ((A + staticTerm κ (P p) (χ p • (U p - P p))).snd 0).im,
          (A + staticTerm κ (P p) (χ p • (U p - P p))).snd 1]) =
      (1 - χ p) • staticValue κ c w P p + χ p • staticValue κ c w U p +
        (-(χ p * (1 - χ p) / 2)) • staticTerm κ (U p - P p) (U p - P p) + WithLp.toLp 2
          ((A - χ p • B).fst, !₂[I * ((A - χ p • B).snd 0).im, (A - χ p • B).snd 1]) := by
    rw [show staticValue κ c w U p = _ from h1, map_smul]
    generalize staticTerm κ (U p - P p) (U p - P p) = Q
    generalize staticTerm κ (P p) (U p - P p) = R
    refine ext_parts (fun j => ?_) (fun j => ?_) <;> fin_cases j <;> simp <;> ring
  rw [h6]
  obtain ⟨h7, h8⟩ := h01
  have h9 : ‖(1 - χ p) • staticValue κ c w P p‖ ≤ ‖staticValue κ c w P p‖ := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h8)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have h10 : ‖χ p • staticValue κ c w U p‖ ≤ ‖staticValue κ c w U p‖ := by
    rw [norm_smul, Real.norm_of_nonneg h7]
    exact mul_le_of_le_one_left (norm_nonneg _) h8
  have h11 : ‖(-(χ p * (1 - χ p) / 2)) • staticTerm κ (U p - P p) (U p - P p)‖ ≤
      ‖staticTerm κ‖ * ‖U p - P p‖ ^ 2 := by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (by nlinarith)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (by nlinarith)).trans (h5.trans_eq (by ring))
  refine norm_add₄_le.trans ?_
  linarith [h4.trans h3]

/-- The size of the perturbation where its component along the line is not positive. -/
private theorem fieldSize_le_error (hm : m ≠ 0) {c X : ℝ} (hc : c ≤ 0) (z : ℂ)
    (hX : X = ‖m‖ * (‖z‖ + (√(fieldSize c m z))⁻¹) + max (-c) 0) : fieldSize c m z ≤ 3 * X := by
  have hm0 := norm_pos_iff.2 hm
  have hr := Real.sqrt_pos.2 (fieldSize_pos hm c z)
  obtain ⟨q, hq, hq3, hq2⟩ : ∃ q : ℝ, 0 < q ∧ q ^ 3 = ‖m‖ ∧ ‖m‖ ^ (2 / 3 : ℝ) = q ^ 2 := by
    refine ⟨‖m‖ ^ (1 / 3 : ℝ), by positivity, ?_, ?_⟩ <;>
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le] <;> norm_num
  have hF : fieldSize c m z = -c + ‖m‖ * ‖z‖ + q ^ 2 := by rw [fieldSize, hq2, abs_of_nonpos hc]
  have h1 : 0 ≤ ‖m‖ * ‖z‖ := by positivity
  have h2 : 0 ≤ ‖m‖ * (√(fieldSize c m z))⁻¹ := by positivity
  rw [max_eq_left (by linarith)] at hX
  rcases le_total (q ^ 2) (-c + ‖m‖ * ‖z‖) with h3 | h3
  · linarith
  · have h4 : √(fieldSize c m z) ≤ 2 * q :=
      Real.sqrt_le_iff.2 ⟨by positivity, by rw [hF]; nlinarith⟩
    have h5 : q ^ 2 ≤ 2 * (‖m‖ * (√(fieldSize c m z))⁻¹) := by
      rw [← div_eq_mul_inv, ← mul_div_assoc, le_div_iff₀ hr, ← hq3]
      nlinarith
    linarith

/-- The part `β` of the solutions on the planes is bounded by the error of nearby fields. -/
private theorem exists_norm_betaSection_le (hκ : 0 < κ) : ∃ B : ℝ, 0 < B ∧ ∀ {c : ℝ} {m : ℂ}
    {g : ℂ → ℝ} {z : ℂ} {X : ℝ}, m ≠ 0 → IsPotential κ c m g →
      X = ‖m‖ * (‖z‖ + (√(fieldSize c m z))⁻¹) + max (-c) 0 →
        ‖betaSection m g z‖ * √(fieldSize c m z) ≤ B * X ∧ ‖betaSection m g z‖ ^ 2 ≤ B * X := by
  obtain ⟨B, hB, hβ⟩ := exists_norm_betaSection_bounds hκ
  obtain ⟨C, hC, h0⟩ := exists_norm_sections_sq_le hκ
  obtain ⟨A, hA, hA0, hAB⟩ : ∃ A, A = B + 3 * √C ∧ 0 ≤ A ∧ B ≤ A :=
    ⟨_, rfl, by positivity, by linarith [Real.sqrt_nonneg C]⟩
  refine ⟨A + √C * A + 1, by positivity, fun {c m g z X} hm h hX => ?_⟩
  have hm0 := norm_pos_iff.2 hm
  have hF := fieldSize_pos hm c z
  have hr := Real.sqrt_pos.2 hF
  have hr2 := Real.mul_self_sqrt hF.le
  have hX0 : 0 ≤ X := hX ▸ by positivity
  have hb := norm_nonneg (betaSection m g z)
  have h1 : ‖betaSection m g z‖ ≤ √C * √(fieldSize c m z) := by
    rw [← Real.sqrt_mul hC.le]
    exact Real.le_sqrt_of_sq_le (h0 hm h z).2.1
  have h2 : ‖betaSection m g z‖ * √(fieldSize c m z) ≤ A * X := by
    rcases le_total 0 c with hc | hc
    · have h3 : ‖m‖ * (‖z‖ + (√(fieldSize c m z))⁻¹) ≤ X := by
        rw [hX]
        exact le_add_of_nonneg_right (le_max_right _ _)
      refine ((hβ hm h z).2 hc).2.trans (mul_le_mul hAB h3 (by positivity) hA0)
    · have h3 := fieldSize_le_error hm hc z hX
      have h4 := mul_le_mul_of_nonneg_right h1 hr.le
      rw [mul_assoc, hr2] at h4
      have h5 := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg C)
      have h6 : 0 ≤ B * X := by positivity
      rw [hA]
      linarith
  have h3 := mul_le_mul_of_nonneg_left h1 hb
  have h4 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg C)
  have h5 : 0 ≤ A * X := by positivity
  have h6 : 0 ≤ √C * A * X := by positivity
  constructor <;> linarith

/-- The error of the solutions on the planes and of a pair that is cut off. -/
theorem exists_norm_staticValue_glued_le (hκ : 0 < κ) : ∃ N : ℝ, 1 ≤ N ∧ ∀ {m : ℂ}
    {c : ℝ → ℝ} {g : ℝ → ℂ → ℝ} {ε X : ℝ} {q : ℝ × ℂ}, m ≠ 0 → ContDiff ℝ ∞ c →
    (∀ t, IsPotential κ (c t) m (g t)) → ε ≤ 1 → |deriv c q.1| ≤ ε * ‖m‖ →
    X = ‖m‖ * (‖q.2‖ + (√(fieldSize (c q.1) m q.2))⁻¹) + max (-c q.1) 0 →
    ‖staticValue κ c (acrossField c m) (planePair κ m g) q‖ ≤ N * ε * X ∧
      ∀ {U : ℝ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))}
        {χ : ℝ × ℂ → ℝ}, DifferentiableAt ℝ U q → DifferentiableAt ℝ χ q → χ q ∈ Icc 0 1 →
          ‖U q - planePair κ m g q‖ ≤ ε * ‖betaSection m (g q.1) q.2‖ →
          ‖fderiv ℝ χ q‖ ≤ √(fieldSize (c q.1) m q.2) →
          ‖staticValue κ c (acrossField c m) U q‖ ≤ ε * X →
          ‖staticValue κ c (acrossField c m)
            (fun p => planePair κ m g p + χ p • (U p - planePair κ m g p)) q‖ ≤ N * ε * X := by
  obtain ⟨C, hC, h1⟩ := exists_norm_sliceError_le_add hκ
  obtain ⟨B, hB, h2⟩ := exists_norm_betaSection_le hκ
  obtain ⟨T, hT, h3⟩ := exists_norm_staticValue_le κ
  refine ⟨2 * C + 1 + 3 * B + T * B, by linarith [mul_nonneg hT hB.le],
    fun {m c g ε X q} hm hc hg hε hcε hX => ?_⟩
  have hm0 := norm_pos_iff.2 hm
  have hε0 : 0 ≤ ε := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hcε) hm0
  have hX0 : 0 ≤ X := hX ▸ by positivity
  have hcd := hc.differentiable (by simp)
  have h4 : ‖staticValue κ c (acrossField c m) (planePair κ m g) q‖ ≤ 2 * C * ε * X := by
    rw [staticValue_planePair hκ hm hc hg]
    have h5 : ‖acrossField c m q - m * conj q.2‖ ≤ |deriv c q.1| * ‖q.2‖ := by
      rw [acrossField, add_sub_cancel_left, norm_mul, norm_real, Real.norm_eq_abs, abs_mul]
      have h6 : |deriv c q.1| * |q.2.re| ≤ |deriv c q.1| * ‖q.2‖ := by
        gcongr
        exact abs_re_le_norm _
      have h7 : ‖(I / 2 : ℂ)‖ = 1 / 2 := by simp
      rw [h7]
      linarith [mul_nonneg (abs_nonneg (deriv c q.1)) (abs_nonneg q.2.re)]
    have h6 := mul_le_mul_of_nonneg_right hcε
      (show 0 ≤ 2 * ‖q.2‖ + (√(fieldSize (c q.1) m q.2))⁻¹ by positivity)
    have h7 : ‖m‖ * (2 * ‖q.2‖ + (√(fieldSize (c q.1) m q.2))⁻¹) ≤ 2 * X := by
      have h8 : 0 ≤ ‖m‖ * (√(fieldSize (c q.1) m q.2))⁻¹ := by positivity
      have h9 : 0 ≤ max (-c q.1) 0 := le_max_right _ _
      linarith
    have h8 := mul_le_mul_of_nonneg_left h7 hε0
    refine (h1 hm hg (hcd _)).trans ?_
    rw [mul_comm 2 C, mul_assoc, mul_assoc]
    gcongr
    linarith
  obtain ⟨h5, h6⟩ := h2 hm (hg q.1) hX
  have k1 : 0 ≤ ε * X := by positivity
  have k2 : 0 ≤ B * (ε * X) := by positivity
  have k3 : 0 ≤ T * B * (ε * X) := by positivity
  refine ⟨by linarith, fun {U χ} hU hχ h01 h7 h8 h9 => ?_⟩
  have h10 := h3 (c := c) (w := acrossField c m)
    ((contDiff_planePair hκ hm hc hg).differentiable (by simp) q) hU hχ h01
  have h11 : ‖fderiv ℝ χ q‖ * ‖U q - planePair κ m g q‖ ≤ B * (ε * X) := by
    refine (mul_le_mul h8 h7 (norm_nonneg _) (Real.sqrt_nonneg _)).trans ?_
    linarith [mul_le_mul_of_nonneg_left h5 hε0]
  have h12 : T * ‖U q - planePair κ m g q‖ ^ 2 ≤ T * B * (ε * X) := by
    rw [mul_assoc]
    gcongr
    refine (pow_le_pow_left₀ (norm_nonneg _) h7 2).trans ?_
    rw [mul_pow]
    have h13 : ε ^ 2 ≤ ε := by nlinarith
    refine (mul_le_mul h13 h6 (sq_nonneg _) hε0).trans_eq (by ring)
  linarith

end SeibergWitten.ZeroLine

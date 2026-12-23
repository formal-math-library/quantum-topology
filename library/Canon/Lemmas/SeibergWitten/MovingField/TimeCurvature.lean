/-
The curvature in the time is small in the mean for solutions of bounded energy.
-/
import Canon.Lemmas.SeibergWitten.MovingField.CurvatureLaplacian
import Canon.Lemmas.SeibergWitten.MovingField.SpinorBounds
import Canon.Lemmas.SeibergWitten.VortexPosition.WeakCurvature

/-!
# The curvature in the time

The first coordinate on `ℂ × ℂ` is the time. If the derivatives of a solution of the Seiberg-Witten
equations in the time are bounded in square mean, then the component of the curvature along the
first factor is small in the mean, compared with the mass of the solution.

## Main results

* `SeibergWitten.MovingField.integral_mul_flatLaplacian`: Green's identity.
* `SeibergWitten.MovingField.exists_integral_mul_abs_curvature_le`: the curvature in the time.
-/

open EmbeddedContact MeasureTheory Metric SeibergWitten.VortexPosition SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.MovingField

section Green

variable {U : Set (ℂ × ℂ)} {f g : ℂ × ℂ → ℝ}

/-- The Laplacian of a smooth function is continuous. -/
theorem continuousOn_flatLaplacian (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContinuousOn (flatLaplacian f) U := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU le_rfl
  exact continuousOn_finsetSum _ fun i _ => ((h1.continuousOn_fderiv_of_isOpen hU
    (by simp)).clm_apply continuousOn_const).clm_apply continuousOn_const

/-- **Green's identity** with a function of compact support. -/
theorem integral_mul_flatLaplacian (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (hU : IsOpen U)
    (hs : tsupport g ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ∫ p, g p * flatLaplacian f p = ∫ p, flatLaplacian g p * f p := by
  have hμ : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hf' (i : Fin 4) : ContDiffOn ℝ ∞ (fun p => fderiv ℝ f p (axis i)) U :=
    (hf.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const
  have hg' (i : Fin 4) : ContDiff ℝ ∞ fun p => fderiv ℝ g p (axis i) :=
    (hg.fderiv_right (by simp)).clm_apply contDiff_const
  have hs' (i : Fin 4) : tsupport (fun p => fderiv ℝ g p (axis i)) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ _).trans hs
  have h3 (p : ℂ × ℂ) : g p * flatLaplacian f p =
      ∑ i, g p * fderiv ℝ (fun q => fderiv ℝ f q (axis i)) p (axis i) := by
    by_cases hp : g p = 0
    · simp [hp]
    · rw [flatLaplacian, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => congrArg _ (fderiv_fderiv_apply ?_ _ _).symm
      exact (hf.contDiffAt (hU.mem_nhds (hs (subset_tsupport g hp)))).of_le h2
  have h4 (p : ℂ × ℂ) : flatLaplacian g p * f p =
      ∑ i, fderiv ℝ (fun q => fderiv ℝ g q (axis i)) p (axis i) * f p := by
    rw [flatLaplacian, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => congrArg (· * _)
      (fderiv_fderiv_apply (hg.contDiffAt.of_le h2) _ _).symm
  simp only [h3, h4]
  rw [integral_finsetSum _ fun i _ => integrable_mul_of_tsupport_subset hg.continuous hc hs
    (((hf' i).continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const),
    integral_finsetSum _ fun i _ => integrable_mul_of_tsupport_subset
      (((hg' i).continuous_fderiv (by simp)).clm_apply continuous_const)
      ((hc.fderiv_apply ℝ _).fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans (hs' i))
      hf.continuousOn]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_fderiv_of_tsupport_subset (hg.of_le (by simp)) hc hU hs
    ((hf' i).of_le (by simp)), integral_mul_fderiv_of_tsupport_subset ((hg' i).of_le (by simp))
      (hc.fderiv_apply ℝ _) hU (hs' i) (hf.of_le (by simp)), neg_neg]

end Green

/-- The inequality of the means with a weight. -/
private theorem two_mul_le {l : ℝ} (hl : 0 < l) (x y : ℝ) :
    2 * (x * y) ≤ l * x ^ 2 + l⁻¹ * y ^ 2 := by
  have h1 : l * x ^ 2 + l⁻¹ * y ^ 2 - 2 * (x * y) = l⁻¹ * (l * x - y) ^ 2 := by
    field_simp
    ring
  linarith [mul_nonneg (inv_pos.2 hl).le (sq_nonneg (l * x - y))]

/-- The curvature in the time at a point. -/
private theorem exists_abs_curvature_le (D : ℝ) {r : ℝ} (hr : 0 < r) : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    ∀ κ, 1 ≤ κ → ∀ {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
      {p : ℂ × ℂ} {l : ℝ}, IsVacuumOn D U s t →
      IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2) (fun p => conj (s p) * t p) U A α β →
      closedBall p r ⊆ U → 0 < l → |defect s t α β p| ≤ b ∧ |curvature A 0 1 p| ≤ D * (a +
        flatLaplacian (fun q => √(1 + curvature A 0 1 q ^ 2)) p / (2 * κ) +
        l / κ * (curvature A 0 1 p ^ 2 + κ * (‖covariantDeriv A α p (axis 0)‖ ^ 2 +
          ‖covariantDeriv A β p (axis 0)‖ ^ 2)) +
        l⁻¹ * (b * (1 + κ * |defect s t α β p|) - flatLaplacian (defect s t α β) p / 2)) := by
  obtain ⟨C₁, h₁⟩ := exists_norm_iteratedFDeriv_field_le D
  obtain ⟨C₂, hC₂, h₂⟩ := exists_abs_flatLaplacian_le D
  obtain ⟨C, hC, h₃⟩ := exists_norm_sq_le D hr
  refine ⟨C + 5 * |C₁|, C₂ + 2 * C + 2 * D ^ 2, by positivity, by positivity,
    fun κ hκ U s t α β A p l hs h hp hl => ?_⟩
  have hκ0 : 0 < κ := one_pos.trans_le hκ
  have hpU := hp (mem_closedBall_self hr.le)
  obtain ⟨hc, hw, hcw⟩ := h₁ hs
  have e₁ := le_flatLaplacian_curvature hκ0.le hs.isOpen hc hw h hpU
    ((hcw p hpU 2 (by simp)).1.trans (le_abs_self _))
    ((hcw p hpU 2 (by simp)).2.trans (le_abs_self _)) 0 1
  have e₂ := flatLaplacian_defect hs h hpU
  have e₃ := h₃ κ hκ hs h hp
  have e₄ := hs.norm_sq_le hpU
  have e₅ := (abs_le.1 (h₂ hs p hpU)).2
  have e₆ := hs.one_le p hpU
  have e₇ (η : ℂ × ℂ → ℂ) : ‖covariantDeriv A η p (axis 1)‖ ^ 2 ≤ gradientSq A η p :=
    Finset.single_le_sum (f := fun i => ‖covariantDeriv A η p (axis i)‖ ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ 1)
  have e₈ : defect s t α β p = ‖s p‖ ^ 2 + ‖t p‖ ^ 2 - (‖α p‖ ^ 2 + ‖β p‖ ^ 2) := rfl
  have e₉ := e₇ α
  have e₁₀ := e₇ β
  clear e₇
  set E := curvature A 0 1 p
  set h := defect s t α β p
  set q := ‖α p‖ ^ 2 + ‖β p‖ ^ 2
  set m := ‖s p‖ ^ 2 + ‖t p‖ ^ 2
  set N := flatLaplacian (fun q => √(1 + curvature A 0 1 q ^ 2)) p
  set H := flatLaplacian (defect s t α β) p
  set x := ‖covariantDeriv A α p (axis 0)‖
  set y := ‖covariantDeriv A β p (axis 0)‖
  set x' := ‖covariantDeriv A α p (axis 1)‖
  set y' := ‖covariantDeriv A β p (axis 1)‖
  have hq : 0 ≤ q := by positivity
  have hm : 0 ≤ m := by positivity
  have hh : |h| ≤ 2 * D ^ 2 + C := abs_le.2 ⟨by linarith, by linarith⟩
  have hl' : 0 < l⁻¹ := inv_pos.2 hl
  refine ⟨hh.trans (by linarith), ?_⟩
  have f₁ : q * |E| ≤ q + 2 * (x * x' + y * y') + 5 * |C₁| + N / (2 * κ) := by
    have f := div_le_div_of_nonneg_right e₁ (show 0 ≤ 2 * κ by positivity)
    have f' : (2 * κ * q * (|E| - 1) - 4 * κ * (x * x' + y * y') - 10 * |C₁| * κ) / (2 * κ) =
        q * (|E| - 1) - 2 * (x * x' + y * y') - 5 * |C₁| := by
      field_simp
      ring
    linarith
  have f₂ := two_mul_le hl x x'
  have f₃ := two_mul_le hl y y'
  have f₄ := two_mul_le (div_pos hl hκ0) |E| |h|
  rw [sq_abs, inv_div, div_eq_inv_mul κ l] at f₄
  have f₅ : x' ^ 2 + y' ^ 2 ≤ C₂ / 2 - H / 2 + C * (κ * |h|) := by
    have f : q * h ≤ C * |h| :=
      (mul_le_mul_of_nonneg_left (le_abs_self h) hq).trans (by gcongr)
    have f' := mul_le_mul_of_nonneg_left f hκ0.le
    have f'' : 0 ≤ κ * ‖secondPart s t α β p‖ ^ 2 := by positivity
    linarith
  have f₆ := mul_le_mul_of_nonneg_left f₅ hl'.le
  have f₇ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (abs_nonneg h))
    (mul_pos hl' hκ0).le
  have f₈ : l / κ * (E ^ 2 + κ * (x ^ 2 + y ^ 2)) = l / κ * E ^ 2 + l * (x ^ 2 + y ^ 2) := by
    field_simp
  have f₉ : 0 ≤ l⁻¹ * (C₂ / 2 + 2 * C + 2 * D ^ 2) := by positivity
  have f₁₀ : 0 ≤ l⁻¹ * (κ * |h|) * (C₂ + C / 2 + D ^ 2) := by positivity
  have f₁₁ : 0 ≤ l / κ * E ^ 2 := by positivity
  refine (le_mul_of_one_le_left (abs_nonneg E) e₆).trans ?_
  rw [mul_assoc, f₈]
  refine mul_le_mul_of_nonneg_left ?_ (hs.pos hpU).le
  have f₁₂ : m * |E| ≤ q * |E| + |E| * |h| := by
    rw [show m = q + h by linarith, add_mul, mul_comm h]
    gcongr
    exact le_abs_self h
  linarith

/-- **The curvature in the time and along the first factor** is small in the mean, if the energy of
the derivative in the time is bounded. -/
theorem exists_integral_mul_abs_curvature_le (D : ℝ) {r : ℝ} (hr : 0 < r) : ∃ K : ℝ, 0 < K ∧
    ∀ κ, K ≤ κ → ∀ {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
      {χ : ℂ × ℂ → ℝ} {b : ℂ × ℂ}, IsVacuumOn D U s t →
      IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2) (fun p => conj (s p) * t p) U A α β →
      ContDiff ℝ ∞ χ → (∀ p, 0 ≤ χ p ∧ χ p ≤ D ∧ |flatLaplacian χ p| ≤ D) →
      (∀ p ∈ tsupport χ, ‖p - b‖ ≤ D ∧ closedBall p r ⊆ U) →
      ∫ p in tsupport χ, (curvature A 0 1 p ^ 2 + κ * (‖covariantDeriv A α p (axis 0)‖ ^ 2 +
        ‖covariantDeriv A β p (axis 0)‖ ^ 2)) ≤ D * κ →
      ∫ p, χ p * |curvature A 0 1 p| ≤ K * √(K + ∫ p, χ p * (κ * |defect s t α β p|)) := by
  obtain ⟨a, b, ha, hb, h₁⟩ := exists_abs_curvature_le D hr
  have hμ : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  set V := volume.real (closedBall (0 : ℂ × ℂ) D)
  set B := D * (a * (D * V) + D * (V + D) + D * D + b * (D * V + 1) + D * (b * V)) with hB
  refine ⟨1 + |B|, by positivity, fun κ hκ U s t α β A χ b₀ hs h hχ hχD hχU hE => ?_⟩
  have hκ1 : 1 ≤ κ := by linarith [abs_nonneg B]
  have hκ0 : 0 < κ := one_pos.trans_le hκ1
  have hD : 0 ≤ D := (hχD 0).1.trans (hχD 0).2.1
  have hU := hs.isOpen
  have hS : tsupport χ ⊆ closedBall b₀ D := fun p hp => mem_closedBall_iff_norm.2 (hχU p hp).1
  have hSU : tsupport χ ⊆ U := fun p hp => (hχU p hp).2 (mem_closedBall_self hr.le)
  have hc : HasCompactSupport χ := (isCompact_closedBall b₀ D).of_isClosed_subset
    (isClosed_tsupport χ) hS
  -- the parts of the integrals
  have hi {f : ℂ × ℂ → ℝ} (hf : ContinuousOn f U) : Integrable fun p => χ p * f p :=
    integrable_mul_of_tsupport_subset hχ.continuous hc hSU hf
  have hSi {f : ℂ × ℂ → ℝ} (hf : ContinuousOn f U) : IntegrableOn f (tsupport χ) :=
    (hf.mono hSU).integrableOn_compact hc.isCompact
  have hadd {f g : ℂ × ℂ → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
      ∫ p, χ p * (f p + g p) = (∫ p, χ p * f p) + ∫ p, χ p * g p := by
    simp only [mul_add]
    exact integral_add (hi hf) (hi hg)
  have hmul (c : ℝ) (f : ℂ × ℂ → ℝ) : ∫ p, χ p * (c * f p) = c * ∫ p, χ p * f p := by
    simp only [mul_left_comm]
    exact integral_const_mul c _
  have hle {f g : ℂ × ℂ → ℝ} (hg : ∀ p, |g p| ≤ D) (hg0 : ∀ p ∉ tsupport χ, g p = 0)
      (hf : ContinuousOn f U) : |∫ p, g p * f p| ≤ D * ∫ p in tsupport χ, |f p| := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport χ) fun p hp => by
      rw [hg0 p hp, zero_mul], ← integral_const_mul]
    refine (Real.norm_eq_abs _).ge.trans
      (norm_integral_le_of_norm_le ((hSi hf).abs.const_mul D) (.of_forall fun p => ?_))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hg p) (norm_nonneg _)
  have hχ0 (p : ℂ × ℂ) (hp : p ∉ tsupport χ) : χ p = 0 := image_eq_zero_of_notMem_tsupport hp
  have hΔ0 (p : ℂ × ℂ) (hp : p ∉ tsupport χ) : flatLaplacian χ p = 0 := by
    rw [flatLaplacian_congr (notMem_tsupport_iff_eventuallyEq.1 hp)]
    exact flatLaplacian_const 0
  have hχD' (p : ℂ × ℂ) : |χ p| ≤ D := (abs_of_nonneg (hχD p).1).trans_le (hχD p).2.1
  have hEc : ContDiffOn ℝ ∞ (curvature A 0 1) U := fun p hp =>
    (contDiffAt_curvature (h.contDiffOn_form.contDiffAt (hU.mem_nhds hp)) 0 1).contDiffWithinAt
  have hN : ContDiffOn ℝ ∞ (fun q => √(1 + curvature A 0 1 q ^ 2)) U :=
    (contDiffOn_const.add (hEc.pow 2)).sqrt fun p _ => by positivity
  have hh : ContDiffOn ℝ ∞ (defect s t α β) U := hs.contDiffOn_defect h
  have hd {η : ℂ × ℂ → ℂ} (hη : ContDiffOn ℝ ∞ η U) :
      ContinuousOn (fun p => covariantDeriv A η p (axis 0)) U := fun p hp =>
    (contDiffAt_covariantDeriv (h.contDiffOn_form.contDiffAt (hU.mem_nhds hp))
      (hη.contDiffAt (hU.mem_nhds hp)) _).continuousAt.continuousWithinAt
  have hF : ContinuousOn (fun p => curvature A 0 1 p ^ 2 + κ *
      (‖covariantDeriv A α p (axis 0)‖ ^ 2 + ‖covariantDeriv A β p (axis 0)‖ ^ 2)) U :=
    (hEc.continuousOn.pow 2).add (continuousOn_const.mul
      (((hd h.contDiffOn_first).norm.pow 2).add ((hd h.contDiffOn_second).norm.pow 2)))
  set F : ℂ × ℂ → ℝ := fun p => curvature A 0 1 p ^ 2 + κ *
    (‖covariantDeriv A α p (axis 0)‖ ^ 2 + ‖covariantDeriv A β p (axis 0)‖ ^ 2) with hFdef
  have hF0 (p : ℂ × ℂ) : 0 ≤ F p := by positivity
  set X := ∫ p, χ p * (κ * |defect s t α β p|) with hX
  have hX0 : 0 ≤ X := integral_nonneg fun p => mul_nonneg (hχD p).1 (by positivity)
  set l := √(1 + X) with hl
  have hl1 : 1 ≤ l := Real.one_le_sqrt.2 (by linarith)
  have hl2 : l ^ 2 = 1 + X := Real.sq_sqrt (by linarith)
  -- the integral of the inequality at points
  have h₂ : ∫ p, χ p * |curvature A 0 1 p| ≤ D * (a * (∫ p, χ p * 1) +
      (2 * κ)⁻¹ * (∫ p, χ p * flatLaplacian (fun q => √(1 + curvature A 0 1 q ^ 2)) p) +
      l / κ * (∫ p, χ p * F p) + l⁻¹ * b * ((∫ p, χ p * 1) + X) -
      l⁻¹ / 2 * ∫ p, χ p * flatLaplacian (defect s t α β) p) := by
    have k₁ : ContinuousOn (fun _ : ℂ × ℂ => (1 : ℝ)) U := continuousOn_const
    have k₂ := continuousOn_flatLaplacian hU hN
    have k₃ : ContinuousOn (fun p => κ * |defect s t α β p|) U :=
      continuousOn_const.mul hh.continuousOn.abs
    have k₄ := continuousOn_flatLaplacian hU hh
    have c {f : ℂ × ℂ → ℝ} (hf : ContinuousOn f U) (x : ℝ) : ContinuousOn (fun p => x * f p) U :=
      continuousOn_const.mul hf
    have d {f g : ℂ × ℂ → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
      ContinuousOn (fun p => f p + g p) U := hf.add hg
    have k₅ := d (c (d k₁ k₃) (l⁻¹ * b)) (c k₄ (-(l⁻¹ / 2)))
    have k₆ := d (c hF (l / κ)) k₅
    have k₇ := d (c k₂ (2 * κ)⁻¹) k₆
    refine (integral_mono (hi hEc.continuousOn.abs) (hi (c (d (c k₁ a) k₇) D))
      fun p => ?_).trans_eq ?_
    · by_cases hp : p ∈ tsupport χ
      · refine mul_le_mul_of_nonneg_left ?_ (hχD p).1
        refine (h₁ κ hκ1 hs h (hχU p hp).2 (one_pos.trans_le hl1)).2.trans_eq ?_
        simp only [hFdef]
        ring
      · simp [hχ0 p hp]
    · rw [hmul, hadd (c k₁ a) k₇, hmul, hadd (c k₂ (2 * κ)⁻¹) k₆, hmul, hadd (c hF (l / κ)) k₅,
        hmul, hadd (c (d k₁ k₃) (l⁻¹ * b)) (c k₄ (-(l⁻¹ / 2))), hmul, hadd k₁ k₃,
        hmul (-(l⁻¹ / 2))]
      ring
  -- the size of its parts
  have hV : volume.real (tsupport χ) ≤ V := by
    refine (measureReal_mono hS (isCompact_closedBall b₀ D).measure_ne_top).trans_eq ?_
    rw [measureReal_def, Measure.addHaar_closedBall_center]
    rfl
  have hV0 : 0 ≤ V := measureReal_nonneg
  have h1 : ∫ _ in tsupport χ, (1 : ℝ) ≤ V := by simpa using hV
  have i₁ : ∫ p, χ p * 1 ≤ D * V := by
    refine (le_abs_self _).trans ((hle hχD' hχ0 (continuousOn_const (c := 1))).trans ?_)
    simpa using mul_le_mul_of_nonneg_left hV hD
  have i₂ : ∫ p, χ p * flatLaplacian (fun q => √(1 + curvature A 0 1 q ^ 2)) p ≤
      D * (V + D * κ) := by
    rw [integral_mul_flatLaplacian hχ hc hU hSU hN]
    refine (le_abs_self _).trans ((hle (fun p => (hχD p).2.2) hΔ0 hN.continuousOn).trans
      (mul_le_mul_of_nonneg_left ?_ hD))
    refine le_trans ?_ (add_le_add h1 hE)
    rw [← integral_add (hSi continuousOn_const) (hSi hF)]
    refine integral_mono (hSi hN.continuousOn).abs ((hSi continuousOn_const).add (hSi hF))
      fun p => ?_
    have h2 : 1 + curvature A 0 1 p ^ 2 ≤ 1 + F p :=
      add_le_add_right (le_add_of_nonneg_right (by positivity)) 1
    refine (abs_of_nonneg (Real.sqrt_nonneg _)).trans_le (le_trans (Real.sqrt_le_iff.2
      ⟨by positivity, ?_⟩) h2)
    nlinarith [sq_nonneg (curvature A 0 1 p), sq_nonneg (curvature A 0 1 p ^ 2)]
  have i₃ : ∫ p, χ p * F p ≤ D * (D * κ) := by
    refine (le_abs_self _).trans ((hle hχD' hχ0 hF).trans (mul_le_mul_of_nonneg_left ?_ hD))
    simpa only [abs_of_nonneg (hF0 _)] using hE
  have i₄ : -∫ p, χ p * flatLaplacian (defect s t α β) p ≤ D * (b * V) := by
    rw [integral_mul_flatLaplacian hχ hc hU hSU hh]
    refine (neg_le_abs _).trans ((hle (fun p => (hχD p).2.2) hΔ0 hh.continuousOn).trans
      (mul_le_mul_of_nonneg_left ?_ hD))
    refine (setIntegral_mono_on (hSi hh.continuousOn).abs (hSi continuousOn_const)
      (isClosed_tsupport χ).measurableSet fun p hp =>
        (h₁ κ hκ1 hs h (hχU p hp).2 one_pos).1).trans ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hV hb
  have hl0 : 0 < l := one_pos.trans_le hl1
  have hl3 : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl1
  have hl4 : l⁻¹ * X ≤ l := by
    rw [inv_mul_le_iff₀ hl0]
    nlinarith
  have hK : B * l ≤ (1 + |B|) * √(1 + |B| + X) := by
    refine mul_le_mul (by linarith [le_abs_self B]) (Real.sqrt_le_sqrt (by linarith [abs_nonneg B]))
      hl0.le (by positivity)
  refine (h₂.trans ?_).trans hK
  rw [hB, mul_assoc D]
  refine mul_le_mul_of_nonneg_left ?_ hD
  have j₁ : a * ∫ p, χ p * 1 ≤ a * (D * V) * l :=
    (mul_le_mul_of_nonneg_left i₁ ha).trans (le_mul_of_one_le_right (by positivity) hl1)
  have j₂ : (2 * κ)⁻¹ * ∫ p, χ p * flatLaplacian (fun q => √(1 + curvature A 0 1 q ^ 2)) p ≤
      D * (V + D) * l := by
    refine (mul_le_mul_of_nonneg_left i₂ (by positivity)).trans
      (le_trans ?_ (le_mul_of_one_le_right (by positivity) hl1))
    rw [inv_mul_le_iff₀ (by positivity)]
    have : V ≤ κ * V := le_mul_of_one_le_left hV0 hκ1
    nlinarith [mul_nonneg hD hV0, mul_nonneg hD hD, mul_nonneg hκ0.le (mul_nonneg hD hD),
      mul_le_mul_of_nonneg_left this hD]
  have j₃ : l / κ * ∫ p, χ p * F p ≤ D * D * l := by
    refine (mul_le_mul_of_nonneg_left i₃ (by positivity)).trans_eq ?_
    field_simp
  have j₄ : l⁻¹ * b * ((∫ p, χ p * 1) + X) ≤ b * (D * V + 1) * l := by
    have j : l⁻¹ * (∫ p, χ p * 1) ≤ D * V * l := by
      refine (mul_le_mul_of_nonneg_left i₁ (inv_pos.2 hl0).le).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hl3.trans hl1) (by positivity)
    have j' := mul_le_mul_of_nonneg_left (add_le_add j hl4) hb
    linarith
  have j₅ : -(l⁻¹ / 2 * ∫ p, χ p * flatLaplacian (defect s t α β) p) ≤ D * (b * V) * l := by
    rw [← mul_neg]
    refine (mul_le_mul_of_nonneg_left i₄ (by positivity)).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

end SeibergWitten.MovingField

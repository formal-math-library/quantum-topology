/-
Stokes' theorem for the curvature of a solution and the field near a flat ray.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.Basic
import Canon.Lemmas.SeibergWitten.MovingField.SpinorNearZeros
import Canon.Lemmas.SeibergWitten.MovingField.Stokes
import Canon.Lemmas.SeibergWitten.VortexPosition.WeakCurvature

/-!
# Stokes' theorem near a flat ray

The selfdual two-form of the field near a ray is exact up to a small multiple of the area form of
the first factor, and it has a primitive that vanishes on the ray. So the energy of a solution near
the ray is at most the flux through the fibres and terms with derivatives of the cut-off function.

## Main result

* `SeibergWitten.FlatRay.integral_mul_add_le`
-/

open Complex EmbeddedContact MeasureTheory SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

open MovingField

variable {κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {U : Set (ℂ × ℂ)}
  {p : ℂ × ℂ}

/-- A one-form whose derivative is twice the selfdual two-form of the field near a ray, up to a
multiple of the area form of the first factor. -/
private def rayForm (k : ℝ → ℝ) (p : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℝ :=
  (p.2.im ^ 2 - (1 - deriv k p.1.im) * p.2.re ^ 2) • reCLM.comp (.fst ℝ ℂ ℂ) +
    ((2 - deriv k p.1.im) * (p.2.re * p.2.im)) • imCLM.comp (.fst ℝ ℂ ℂ) +
      k p.1.im • (p.2.re • imCLM.comp (.snd ℝ ℂ ℂ) - p.2.im • reCLM.comp (.snd ℝ ℂ ℂ))

private theorem contDiff_rayForm (hk : ContDiff ℝ ∞ k) : ContDiff ℝ ∞ (rayForm k) := by
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => k p.1.im := hk.comp (imCLM.contDiff.comp contDiff_fst)
  have h2 : ContDiff ℝ ∞ fun p : ℂ × ℂ => deriv k p.1.im :=
    (hk.deriv' (n := ∞)).comp (imCLM.contDiff.comp contDiff_fst)
  have h3 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.re := reCLM.contDiff.comp contDiff_snd
  have h4 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.im := imCLM.contDiff.comp contDiff_snd
  exact ((((h4.pow 2).sub ((contDiff_const.sub h2).mul (h3.pow 2))).smul contDiff_const).add
    (((contDiff_const.sub h2).mul (h3.mul h4)).smul contDiff_const)).add
      (h1.smul ((h3.smul contDiff_const).sub (h4.smul contDiff_const)))

private theorem rayForm_apply (k : ℝ → ℝ) (p : ℂ × ℂ) (i : Fin 4) : rayForm k p (axis i) =
    ![p.2.im ^ 2 - (1 - deriv k p.1.im) * p.2.re ^ 2, (2 - deriv k p.1.im) * (p.2.re * p.2.im),
      -(k p.1.im * p.2.im), k p.1.im * p.2.re] i := by
  fin_cases i <;> simp [rayForm, axis]

/-- The components of the curvature of a connection. -/
private theorem curvature_eq_fderiv (hA : DifferentiableAt ℝ A p) (i j : Fin 4) :
    curvature A i j p = fderiv ℝ (fun q => A q (axis j)) p (axis i) -
      fderiv ℝ (fun q => A q (axis i)) p (axis j) := by
  rw [fderiv_clm_apply hA (differentiableAt_const _),
    fderiv_clm_apply hA (differentiableAt_const _)]
  simp [curvature, connectionCurvature]

/-- The derivative of `rayForm` is twice the two-form of the field, up to the part along the first
factor. -/
private theorem curvature_rayForm (hk : ContDiff ℝ ∞ k) (p : ℂ × ℂ) :
    curvature (rayForm k) 0 1 p = -(iteratedDeriv 2 k p.1.im * p.2.re ^ 2) ∧
    curvature (rayForm k) 0 2 p = 2 * ((1 - deriv k p.1.im) * p.2.re) ∧
    curvature (rayForm k) 0 3 p = -(2 * p.2.im) ∧ curvature (rayForm k) 1 2 p = -(2 * p.2.im) ∧
    curvature (rayForm k) 1 3 p = -(2 * ((1 - deriv k p.1.im) * p.2.re)) ∧
    curvature (rayForm k) 2 3 p = 2 * k p.1.im := by
  have hd := (contDiff_rayForm hk).differentiable (by simp) p
  let t : ℂ × ℂ →L[ℝ] ℝ := imCLM.comp (.fst ℝ ℂ ℂ)
  let y : ℂ × ℂ →L[ℝ] ℝ := reCLM.comp (.snd ℝ ℂ ℂ)
  let z : ℂ × ℂ →L[ℝ] ℝ := imCLM.comp (.snd ℝ ℂ ℂ)
  have hy : HasFDerivAt (fun q : ℂ × ℂ => q.2.re) y p := y.hasFDerivAt
  have hz : HasFDerivAt (fun q : ℂ × ℂ => q.2.im) z p := z.hasFDerivAt
  have h0 : HasFDerivAt (fun q : ℂ × ℂ => k q.1.im) (deriv k p.1.im • t) p :=
    (hk.differentiable (by simp) p.1.im).hasDerivAt.comp_hasFDerivAt p t.hasFDerivAt
  have h1 : HasFDerivAt (fun q : ℂ × ℂ => deriv k q.1.im) (iteratedDeriv 2 k p.1.im • t) p := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hk.deriv' (n := ∞)).differentiable (by simp) p.1.im).hasDerivAt.comp_hasFDerivAt p
      t.hasFDerivAt
  have d0 := ((hz.pow 2).fun_sub ((h1.const_sub 1).fun_mul (hy.pow 2))).fderiv
  have d1 := ((h1.const_sub 2).fun_mul (hy.fun_mul hz)).fderiv
  have d2 := (h0.fun_mul hz).fun_neg.fderiv
  have d3 := (h0.fun_mul hy).fderiv
  simp only [curvature_eq_fderiv hd, rayForm_apply, Matrix.cons_val]
  rw [d0, d1, d2, d3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [t, y, z, axis]
  all_goals ring

/-- The two-form of the field and the curvature of a solution. -/
private theorem mul_le_neg_wedge (hκ : 0 < κ) (h : IsSolutionOn κ (rayFst k) (raySnd k) U A α β)
    (hk : ContDiff ℝ ∞ k) (hp : p ∈ U) :
    2 * (κ * (rayLength k p * (rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2))) +
        k p.1.im * curvature A 2 3 p) ≤
      -wedge (fun i j => curvature (rayForm k) i j p) (fun i j => curvature A i j p) -
        iteratedDeriv 2 k p.1.im * p.2.re ^ 2 * curvature A 2 3 p := by
  obtain ⟨e01, e02, e03, e12, e13, e23⟩ := curvature_rayForm hk p
  have h1 : curvature A 0 1 p + curvature A 2 3 p = κ * (‖α p‖ ^ 2 - ‖β p‖ ^ 2 - rayFst k p) := by
    simpa [axis, curvature] using h.trace_eq p hp
  have h2 : curvature A 0 2 p - curvature A 1 3 p =
      (2 * κ * I * (conj (α p) * β p - raySnd k p)).re := by
    simpa [axis, curvature] using congrArg re (h.curvature_eq p hp)
  have h3 : curvature A 0 3 p + curvature A 1 2 p =
      (2 * κ * I * (conj (α p) * β p - raySnd k p)).im := by
    simpa [axis, curvature] using congrArg im (h.curvature_eq p hp)
  have h4 := mul_le_mul_of_nonneg_left
    (field_mul_le (rayFst k p) (raySnd k p) (α p) (β p)) hκ.le
  have h5 : rayLength k p ^ 2 = rayFst k p ^ 2 + 4 * ‖raySnd k p‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have h6 : p.2.im = -2 * (raySnd k p).re := by simp [raySnd]
  have h7 : (1 - deriv k p.1.im) * p.2.re = -2 * (raySnd k p).im := by
    simp [raySnd]
    ring
  change κ * _ ≤ κ * (rayLength k p * _) at h4
  have h8 : -(2 * ((1 - deriv k p.1.im) * p.2.re)) * (curvature A 0 2 p - curvature A 1 3 p) +
      2 * p.2.im * (curvature A 0 3 p + curvature A 1 2 p) -
        2 * k p.1.im * (curvature A 0 1 p + curvature A 2 3 p) = 2 * κ * (rayLength k p ^ 2 -
          (rayFst k p * (‖α p‖ ^ 2 - ‖β p‖ ^ 2) +
            4 * (conj (raySnd k p) * (conj (α p) * β p)).re)) := by
    rw [h1, h2, h3, h5, h6, h7, rayFst, Complex.sq_norm (raySnd k p), normSq_apply]
    simp
    ring
  simp only [wedge, e01, e02, e03, e12, e13, e23]
  linarith

private theorem abs_rayForm_le (hk : |deriv k p.1.im| ≤ 1) (i : Fin 4) :
    |rayForm k p (axis i)| ≤ 2 * (‖p.2‖ * (|k p.1.im| + ‖p.2‖)) := by
  have hy := abs_re_le_norm p.2
  have hz := abs_im_le_norm p.2
  have h0 := norm_nonneg p.2
  have hk0 := mul_nonneg h0 (abs_nonneg (k p.1.im))
  have h1 := abs_le.1 hk
  have hyz : |p.2.re * p.2.im| ≤ ‖p.2‖ ^ 2 / 2 := by
    rw [Complex.sq_norm, normSq_apply, abs_le]
    constructor <;> nlinarith [sq_nonneg (p.2.re + p.2.im), sq_nonneg (p.2.re - p.2.im)]
  rw [rayForm_apply]
  fin_cases i
  · have h2 : ‖p.2‖ ^ 2 = p.2.re ^ 2 + p.2.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
    change |p.2.im ^ 2 - (1 - deriv k p.1.im) * p.2.re ^ 2| ≤ _
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg p.2.re, sq_nonneg p.2.im]
  · change |(2 - deriv k p.1.im) * (p.2.re * p.2.im)| ≤ _
    rw [abs_mul]
    have h2 : |2 - deriv k p.1.im| ≤ 3 := abs_le.2 (by constructor <;> linarith)
    nlinarith [mul_le_mul h2 hyz (abs_nonneg _) (by norm_num)]
  · change |-(k p.1.im * p.2.im)| ≤ _
    rw [abs_neg, abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left hz (abs_nonneg (k p.1.im))]
  · change |k p.1.im * p.2.re| ≤ _
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left hy (abs_nonneg (k p.1.im))]

/-- The curvature of the product of a function and a connection. -/
private theorem curvature_smul {χ : ℂ × ℂ → ℝ} {Λ : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
    (hχ : DifferentiableAt ℝ χ p) (hΛ : DifferentiableAt ℝ Λ p) (i j : Fin 4) :
    curvature (fun q => χ q • Λ q) i j p = χ p * curvature Λ i j p +
      (fderiv ℝ χ p (axis i) * Λ p (axis j) - fderiv ℝ χ p (axis j) * Λ p (axis i)) := by
  simp only [curvature, connectionCurvature]
  rw [fderiv_fun_smul hχ hΛ]
  simp
  ring

/-- **Stokes' theorem** for the curvature and the field of a ray. -/
theorem integral_mul_add_le {δ : ℝ} {χ : ℂ × ℂ → ℝ} (hκ : 0 < κ) (hU : IsOpen U)
    (h : IsSolutionOn κ (rayFst k) (raySnd k) U A α β) (hk : ContDiff ℝ ∞ k)
    (hkδ : ∀ p ∈ U, |deriv k p.1.im| ≤ 1 ∧ |iteratedDeriv 2 k p.1.im| ≤ δ) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ U) (h0 : ∀ p, 0 ≤ χ p) :
    ∫ p, χ p * (κ * (rayLength k p * (rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2))) +
        k p.1.im * curvature A 2 3 p) ≤
      50 * ∫ p, (‖fderiv ℝ χ p‖ * (‖p.2‖ * (|k p.1.im| + ‖p.2‖)) + χ p * (δ * ‖p.2‖ ^ 2)) *
        ∑ i, ∑ j, |curvature A i j p| := by
  have hr := contDiff_rayForm hk
  have hΛ : ContDiff ℝ ∞ fun p => χ p • rayForm k p := hχ.smul hr
  have hΛs : tsupport (fun p => χ p • rayForm k p) ⊆ tsupport χ :=
    closure_mono fun _ hp => left_ne_zero_of_smul hp
  have hΛc : HasCompactSupport fun p => χ p • rayForm k p := hc.smul_right
  have h1 := integral_wedge_curvature hU h.contDiffOn_form hΛ hΛc (hΛs.trans hs)
  have hF (i j : Fin 4) : ContinuousOn (curvature A i j) U := fun p hp =>
    (contDiffAt_curvature (h.contDiffOn_form.contDiffAt (hU.mem_nhds hp))
      i j).continuousAt.continuousWithinAt
  let S (p : ℂ × ℂ) : ℝ := ∑ i, ∑ j, |curvature A i j p|
  have hS : ContinuousOn S U :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => (hF i j).abs
  have hFS (i j : Fin 4) (p : ℂ × ℂ) : |curvature A i j p| ≤ S p :=
    (Finset.single_le_sum (f := fun j => |curvature A i j p|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |curvature A i j p|)
        (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i))
  have key (p : ℂ × ℂ) : 2 * (χ p * (κ * (rayLength k p * (rayLength k p -
      (‖α p‖ ^ 2 + ‖β p‖ ^ 2))) + k p.1.im * curvature A 2 3 p)) ≤
        -wedge (fun i j => curvature (fun p => χ p • rayForm k p) i j p)
          (fun i j => curvature A i j p) + 100 * ((‖fderiv ℝ χ p‖ * (‖p.2‖ * (|k p.1.im| + ‖p.2‖)) +
            χ p * (δ * ‖p.2‖ ^ 2)) * S p) := by
    have h2 (i j : Fin 4) := curvature_smul (hχ.differentiable (by simp) p)
      (hr.differentiable (by simp) p) i j
    by_cases hp : p ∈ tsupport χ
    · have h3 := mul_le_mul_of_nonneg_left (mul_le_neg_wedge hκ h hk (hs hp)) (h0 p)
      have h4 (i j k' l : Fin 4) : |(fderiv ℝ χ p (axis i) * rayForm k p (axis j) -
          fderiv ℝ χ p (axis j) * rayForm k p (axis i)) * curvature A k' l p| ≤
            4 * (‖fderiv ℝ χ p‖ * (‖p.2‖ * (|k p.1.im| + ‖p.2‖)) * S p) := by
        have h5 (i : Fin 4) : |fderiv ℝ χ p (axis i)| ≤ ‖fderiv ℝ χ p‖ := by
          simpa [norm_axis] using (fderiv ℝ χ p).le_opNorm (axis i)
        have h6 := fun i => abs_rayForm_le (hkδ p (hs hp)).1 i
        have h7 (i j : Fin 4) := mul_le_mul (h5 i) (h6 j) (abs_nonneg _) (norm_nonneg _)
        rw [abs_mul]
        refine (mul_le_mul (((abs_sub _ _).trans (add_le_add (abs_mul _ _).le
          (abs_mul _ _).le)).trans (add_le_add (h7 i j) (h7 j i))) (hFS k' l p) (abs_nonneg _)
            (by positivity)).trans (le_of_eq (by ring))
      have h5 : |χ p * (iteratedDeriv 2 k p.1.im * p.2.re ^ 2 * curvature A 2 3 p)| ≤
          χ p * (δ * ‖p.2‖ ^ 2) * S p := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (h0 p), abs_of_nonneg (sq_nonneg p.2.re),
          mul_assoc (χ p)]
        have h6 := (hkδ p (hs hp)).2
        have h7 : p.2.re ^ 2 ≤ ‖p.2‖ ^ 2 := by
          rw [Complex.sq_norm, normSq_apply]
          nlinarith [sq_nonneg p.2.im]
        have h8 := (abs_nonneg _).trans h6
        gcongr
        exacts [h0 p, hFS 2 3 p]
      have h6 := (abs_nonneg _).trans h5
      have h7 := (abs_nonneg _).trans (h4 0 1 2 3)
      simp only [wedge, h2] at h3 ⊢
      linarith [(abs_le.1 h5).1, (abs_le.1 h5).2, (abs_le.1 (h4 0 1 2 3)).2,
        (abs_le.1 (h4 0 2 1 3)).1, (abs_le.1 (h4 0 3 1 2)).2, (abs_le.1 (h4 1 2 0 3)).2,
        (abs_le.1 (h4 1 3 0 2)).1, (abs_le.1 (h4 2 3 0 1)).2]
    · simp [h2, wedge, image_eq_zero_of_notMem_tsupport hp, fderiv_of_notMem_tsupport ℝ hp]
  have hΛF (i j : Fin 4) : tsupport (curvature (fun p => χ p • rayForm k p) i j) ⊆ tsupport χ :=
    closure_minimal (fun p hp => by_contra fun hp' => hp (by
      simp [curvature, connectionCurvature, fderiv_of_notMem_tsupport ℝ fun hp => hp' (hΛs hp)]))
        (isClosed_tsupport _)
  have i1 (i j k' l : Fin 4) : Integrable fun p =>
      curvature (fun p => χ p • rayForm k p) i j p * curvature A k' l p :=
    VortexPosition.integrable_mul_of_tsupport_subset (continuous_iff_continuousAt.2 fun p =>
      (contDiffAt_curvature hΛ.contDiffAt i j).continuousAt)
        (hc.of_isClosed_subset (isClosed_tsupport _) (hΛF i j)) ((hΛF i j).trans hs) (hF k' l)
  have i2 : Integrable fun p => wedge (fun i j => curvature (fun p => χ p • rayForm k p) i j p)
      (fun i j => curvature A i j p) :=
    (((((i1 _ _ _ _).sub (i1 _ _ _ _)).add (i1 _ _ _ _)).add (i1 _ _ _ _)).sub
      (i1 _ _ _ _)).add (i1 _ _ _ _)
  have c0 : Continuous fun p : ℂ × ℂ => k p.1.im :=
    hk.continuous.comp (continuous_im.comp continuous_fst)
  have c1 : Continuous (raySnd k) := by
    have : Continuous fun p : ℂ × ℂ => deriv k p.1.im :=
      (hk.continuous_deriv (by simp)).comp (continuous_im.comp continuous_fst)
    unfold raySnd
    fun_prop
  have c2 : Continuous (rayLength k) :=
    Real.continuous_sqrt.comp ((c0.pow 2).add (continuous_const.mul (c1.norm.pow 2)))
  have i3 : Integrable fun p => (‖fderiv ℝ χ p‖ * (‖p.2‖ * (|k p.1.im| + ‖p.2‖)) +
      χ p * (δ * ‖p.2‖ ^ 2)) * S p := by
    refine ((VortexPosition.integrable_norm_mul_of_tsupport_subset (hχ.continuous_fderiv (by simp))
      (hc.fderiv ℝ) ((tsupport_fderiv_subset ℝ).trans hs) ((continuous_snd.norm.mul
        (c0.abs.add continuous_snd.norm)).continuousOn.mul hS)).fun_add
      (VortexPosition.integrable_mul_of_tsupport_subset hχ.continuous hc hs
        (((continuous_const (y := δ)).mul (continuous_snd.norm.pow 2)).continuousOn.mul hS))).congr
          (.of_forall fun p => ?_)
    simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, add_mul, mul_assoc]
  have i4 : Integrable fun p => χ p * (κ * (rayLength k p * (rayLength k p -
      (‖α p‖ ^ 2 + ‖β p‖ ^ 2))) + k p.1.im * curvature A 2 3 p) :=
    VortexPosition.integrable_mul_of_tsupport_subset hχ.continuous hc hs ((continuousOn_const.mul
      (c2.continuousOn.mul (c2.continuousOn.sub ((h.contDiffOn_first.continuousOn.norm.pow 2).add
        (h.contDiffOn_second.continuousOn.norm.pow 2))))).add (c0.continuousOn.mul (hF 2 3)))
  have h2 := integral_mono ((i4.const_mul 2).add i2) (i3.const_mul 100) fun p => by
    simpa [neg_add_eq_sub, le_sub_iff_add_le] using key p
  rw [integral_add' (i4.const_mul 2) i2, integral_const_mul, integral_const_mul, h1] at h2
  linarith

end SeibergWitten.FlatRay

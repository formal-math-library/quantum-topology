/-
The derivatives of a spinor in terms of its parts along a field and across it.
-/
import Canon.Lemmas.SeibergWitten.MovingField.FieldCurvature
import Canon.Lemmas.SeibergWitten.MovingField.VacuumBounds

/-!
# The two parts of a spinor

On `ℂ × ℂ` a field without zeros is the square of a spinor, the vacuum. Each spinor is the sum of a
multiple of the vacuum and of its part across it. We compare the derivatives of a spinor with those
of its parts, and the curvature of a solution with their sizes.

## Main results

* `SeibergWitten.MovingField.exists_gradientSq_add_le`: the derivatives.
* `SeibergWitten.MovingField.norm_sq_mul_gradientSq_le`: for a section that is nearly holomorphic
  the derivative of its length bounds that of the section.
* `SeibergWitten.MovingField.IsBoundedAt.sizes`: the sizes of the parts.
* `SeibergWitten.MovingField.abs_curvature_le_parts`: the curvature.
-/

open Complex EmbeddedContact SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff Topology

noncomputable section

namespace SeibergWitten.MovingField

variable {D K κ : ℝ} {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}

/-- A spinor is the sum of its parts. -/
theorem eq_firstPart_add_secondPart (hm : ‖s p‖ ^ 2 + ‖t p‖ ^ 2 ≠ 0) :
    α p = s p * firstPart s t α β p + -(conj (t p) * ((‖s p‖ ^ 2 + ‖t p‖ ^ 2 : ℝ) : ℂ)⁻¹) *
      secondPart s t α β p ∧
    β p = t p * firstPart s t α β p + conj (s p) * ((‖s p‖ ^ 2 + ‖t p‖ ^ 2 : ℝ) : ℂ)⁻¹ *
      secondPart s t α β p := by
  have h0 : ((‖s p‖ ^ 2 + ‖t p‖ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hm
  have h1 : ((‖s p‖ ^ 2 + ‖t p‖ ^ 2 : ℝ) : ℂ) = conj (s p) * s p + conj (t p) * t p := by
    rw [conj_mul', conj_mul']
    simp
  rw [firstPart, secondPart]
  constructor
  · field_simp
    rw [h1]
    ring
  · field_simp
    rw [h1]
    ring

/-- The derivative of a combination of two sections. -/
private theorem gradientSq_combination_le {η u v x y : ℂ × ℂ → ℂ} {C : ℝ}
    (h : η =ᶠ[𝓝 p] fun q => x q * u q + y q * v q) (hu : DifferentiableAt ℝ u p)
    (hv : DifferentiableAt ℝ v p) (hx : DifferentiableAt ℝ x p) (hy : DifferentiableAt ℝ y p)
    (hC : ∀ n ≤ 1, ‖iteratedFDeriv ℝ n x p‖ ≤ C ∧ ‖iteratedFDeriv ℝ n y p‖ ≤ C) :
    gradientSq A η p ≤
      16 * C ^ 2 * (gradientSq A u p + gradientSq A v p + ‖u p‖ ^ 2 + ‖v p‖ ^ 2) := by
  have h0 := hC 0 zero_le_one
  have h1 := hC 1 le_rfl
  rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero] at h0
  rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one] at h1
  have hC0 : 0 ≤ C := (norm_nonneg _).trans h0.1
  have key (i : Fin 4) : ‖covariantDeriv A η p (axis i)‖ ^ 2 ≤ 4 * C ^ 2 *
      (‖covariantDeriv A u p (axis i)‖ ^ 2 + ‖covariantDeriv A v p (axis i)‖ ^ 2 +
        (‖u p‖ ^ 2 + ‖v p‖ ^ 2)) := by
    have e1 (f : ℂ × ℂ → ℂ) (hf : ‖fderiv ℝ f p‖ ≤ C) : ‖fderiv ℝ f p (axis i)‖ ≤ C :=
      (ContinuousLinearMap.le_opNorm _ _).trans (by rwa [norm_axis, mul_one])
    have e2 : ‖covariantDeriv A η p (axis i)‖ ≤ C * (‖covariantDeriv A u p (axis i)‖ + ‖u p‖ +
        (‖covariantDeriv A v p (axis i)‖ + ‖v p‖)) := by
      rw [covariantDeriv_congr h, covariantDeriv_add (hx.fun_mul hu) (hy.fun_mul hv),
        covariantDeriv_mul hx hu, covariantDeriv_mul hy hv]
      refine (norm_add_le_of_le (norm_add_le _ _) (norm_add_le _ _)).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul, mul_add, mul_add, mul_add]
      gcongr
      exacts [h0.1, e1 x h1.1, h0.2, e1 y h1.2]
    refine (pow_le_pow_left₀ (norm_nonneg _) e2 2).trans ?_
    rw [mul_pow, mul_comm 4, mul_assoc]
    gcongr
    generalize ‖covariantDeriv A u p (axis i)‖ = a
    generalize ‖covariantDeriv A v p (axis i)‖ = b
    generalize ‖u p‖ = c
    generalize ‖v p‖ = d
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
      sq_nonneg (b - d), sq_nonneg (c - d)]
  refine (Finset.sum_le_sum fun i _ => key i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [gradientSq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 : 0 ≤ ∑ i, ‖covariantDeriv A u p (axis i)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h4 : 0 ≤ ∑ i, ‖covariantDeriv A v p (axis i)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  push_cast
  nlinarith [mul_nonneg (sq_nonneg C) h3, mul_nonneg (sq_nonneg C) h4]

theorem IsVacuumOn.norm_sq_pos (h : IsVacuumOn D U s t) (hp : p ∈ U) : 0 < ‖s p‖ ^ 2 + ‖t p‖ ^ 2 :=
  pos_of_mul_pos_right (one_pos.trans_le (h.one_le p hp)) (h.pos hp).le

/-- The first part of a spinor is smooth. -/
theorem IsVacuumOn.contDiffOn_firstPart {c : ℂ × ℂ → ℝ} {w : ℂ × ℂ → ℂ} (hs : IsVacuumOn D U s t)
    (h : IsSolutionOn κ c w U A α β) : ContDiffOn ℝ ∞ (firstPart s t α β) U := by
  have h1 : ContDiffOn ℝ ∞ (fun q => ((‖s q‖ ^ 2 + ‖t q‖ ^ 2 : ℝ) : ℂ)) U :=
    ofRealCLM.contDiff.comp_contDiffOn hs.contDiffOn_norm_sq
  exact (((conjCLE.contDiff.comp_contDiffOn hs.contDiffOn_fst).mul h.contDiffOn_first).add
    ((conjCLE.contDiff.comp_contDiffOn hs.contDiffOn_snd).mul h.contDiffOn_second)).mul
      (h1.inv fun q hq => ofReal_ne_zero.2 (hs.norm_sq_pos hq).ne')

/-- **The derivatives of a spinor** are bounded by its parts and their derivatives. -/
theorem exists_gradientSq_add_le (D : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ {κ : ℝ} {U : Set (ℂ × ℂ)}
    {s t α β w : ℂ × ℂ → ℂ} {c : ℂ × ℂ → ℝ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}, IsVacuumOn D U s t →
      IsSolutionOn κ c w U A α β → ∀ p ∈ U, gradientSq A α p + gradientSq A β p ≤
        C * (gradientSq A (firstPart s t α β) p + gradientSq A (secondPart s t α β) p +
          ‖firstPart s t α β p‖ ^ 2 + ‖secondPart s t α β p‖ ^ 2) := by
  have hm (z : ℂ × ℂ) (hz : z ∈ ({0}ᶜ : Set (ℂ × ℂ))) : (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 : ℝ) ≠ 0 := by
    intro h
    have h1 : ‖z.1‖ = 0 := by nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
    have h2 : ‖z.2‖ = 0 := by nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
    exact hz (Prod.ext (norm_eq_zero.1 h1) (norm_eq_zero.1 h2))
  have hψ {f : ℂ × ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
      ContDiffOn ℝ ∞ (fun z : ℂ × ℂ => conj (f z) * ((‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 : ℝ) : ℂ)⁻¹) {0}ᶜ :=
    (conjCLE.contDiff.comp hf).contDiffOn.mul ((ofRealCLM.contDiff.comp
      ((contDiff_fst.norm_sq ℝ).add (contDiff_snd.norm_sq ℝ))).contDiffOn.inv
        fun z hz => ofReal_ne_zero.2 (hm z hz))
  obtain ⟨C₁, h1⟩ := exists_norm_iteratedFDeriv_le (hψ contDiff_fst) D
  obtain ⟨C₂, h2⟩ := exists_norm_iteratedFDeriv_le (hψ contDiff_snd).neg D
  set C := |D| + |C₁| + |C₂| + 1
  refine ⟨32 * C ^ 2, by positivity, fun {κ U s t α β w c A} hs h p hp => ?_⟩
  have hn := hs.isOpen.mem_nhds hp
  have hd {f : ℂ × ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f U) : DifferentiableAt ℝ f p :=
    (hf.contDiffAt hn).differentiableAt (by simp)
  have hu := hd (hs.contDiffOn_firstPart h)
  have hv := hd (hs.contDiffOn_secondPart h)
  have b0 : D ≤ C := by linarith [le_abs_self D, abs_nonneg C₁, abs_nonneg C₂]
  have b1 : C₁ ≤ C := by linarith [le_abs_self C₁, abs_nonneg D, abs_nonneg C₂]
  have b2 : C₂ ≤ C := by linarith [le_abs_self C₂, abs_nonneg C₁, abs_nonneg D]
  have e1 := gradientSq_combination_le (A := A) (η := α) (C := C)
    (by filter_upwards [hn] with q hq using
      (eq_firstPart_add_secondPart (α := α) (β := β) (hs.norm_sq_pos hq).ne').1)
    hu hv (hd hs.contDiffOn_fst) (hd (h2 hs).1) fun n hn =>
      ⟨(hs.norm_iteratedFDeriv_le p hp n (by lia)).1.trans b0, ((h2 hs).2 p hp n (by lia)).trans b2⟩
  have e2 := gradientSq_combination_le (A := A) (η := β) (C := C)
    (by filter_upwards [hn] with q hq using
      (eq_firstPart_add_secondPart (α := α) (β := β) (hs.norm_sq_pos hq).ne').2)
    hu hv (hd hs.contDiffOn_snd) (hd (h1 hs).1) fun n hn =>
      ⟨(hs.norm_iteratedFDeriv_le p hp n (by lia)).2.trans b0, ((h1 hs).2 p hp n (by lia)).trans b1⟩
  linarith

/-- A linear function on `ℂ × ℂ` in terms of its values on the basis. -/
private theorem apply_eq_sum (L : ℂ × ℂ →L[ℝ] ℝ) (x : ℂ × ℂ) : L x = x.1.re * L (axis 0) +
    x.1.im * L (axis 1) + x.2.re * L (axis 2) + x.2.im * L (axis 3) := by
  have h1 : x = x.1.re • axis 0 + x.1.im • axis 1 + x.2.re • axis 2 + x.2.im • axis 3 := by
    ext <;> simp [axis]
  conv_lhs => rw [h1]
  simp

/-- The complex structure given by the field is orthogonal. -/
theorem sum_fieldStructure_sq (hm : ‖s p‖ ^ 2 + ‖t p‖ ^ 2 ≠ 0) (L : ℂ × ℂ →L[ℝ] ℝ) :
    ∑ i, L (fieldStructure s t p (axis i)) ^ 2 = ∑ i, L (axis i) ^ 2 := by
  set m : ℝ := ‖s p‖ ^ 2 + ‖t p‖ ^ 2 with hm'
  set a : ℝ := (‖s p‖ ^ 2 - ‖t p‖ ^ 2) / m with ha
  set b : ℂ := 2 * conj (s p) * t p / m with hb
  have h1 (x : ℂ × ℂ) : fieldStructure s t p x =
      (I * (a * x.1 - b * conj x.2), I * (a * x.2 + b * conj x.1)) := by
    have hm0 : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm
    ext1 <;> simp [fieldStructure, ha, hb, ← hm'] <;> field_simp
  have h2 : a ^ 2 + b.re ^ 2 + b.im ^ 2 = 1 := by
    have h3 : b.re ^ 2 + b.im ^ 2 = (2 * ‖s p‖ * ‖t p‖ / m) ^ 2 := by
      rw [pow_two, pow_two, ← normSq_apply, normSq_eq_norm_sq, hb, norm_div, norm_real, div_pow,
        div_pow, Real.norm_eq_abs, sq_abs]
      simp
    rw [add_assoc, h3, ha]
    field_simp
    rw [hm']
    ring
  have h3 (x : ℂ × ℂ) : L (fieldStructure s t p x) =
      (-(a * x.1.im - b.re * -x.2.im - b.im * x.2.re)) * L (axis 0) +
        (a * x.1.re - b.re * x.2.re - b.im * x.2.im) * L (axis 1) +
        (-(a * x.2.im + b.re * -x.1.im + b.im * x.1.re)) * L (axis 2) +
        (a * x.2.re + b.re * x.1.re + b.im * x.1.im) * L (axis 3) := by
    rw [apply_eq_sum, h1]
    simp
    ring
  simp only [Fin.sum_univ_four, h3]
  generalize L (axis 0) = l₀
  generalize L (axis 1) = l₁
  generalize L (axis 2) = l₂
  generalize L (axis 3) = l₃
  clear_value a b
  simp [axis]
  linear_combination (l₀ ^ 2 + l₁ ^ 2 + l₂ ^ 2 + l₃ ^ 2) * h2

/-- For a section that is nearly holomorphic **the derivative of its length** bounds that of the
section. -/
theorem norm_sq_mul_gradientSq_le (hm : ‖s p‖ ^ 2 + ‖t p‖ ^ 2 ≠ 0) {u : ℂ × ℂ → ℂ}
    (h : ∀ x, ‖covariantDeriv A u p (fieldStructure s t p x) - I * covariantDeriv A u p x‖ ≤
      K * ‖x‖) : ‖u p‖ ^ 2 * gradientSq A u p ≤
        5 / 2 * ∑ i, (conj (u p) * covariantDeriv A u p (axis i)).re ^ 2 +
          12 * K ^ 2 * ‖u p‖ ^ 2 := by
  have h1 := sum_fieldStructure_sq hm (reCLM.comp (conj (u p) • (fderiv ℝ u p +
    (I * u p) • ofRealCLM.comp (A p))))
  have h2 (x : ℂ × ℂ) : reCLM.comp (conj (u p) • (fderiv ℝ u p + (I * u p) •
      ofRealCLM.comp (A p))) x = (conj (u p) * covariantDeriv A u p x).re := by
    change (conj (u p) * (fderiv ℝ u p x + I * u p * (A p x : ℂ))).re = _
    rw [covariantDeriv]
    congr 2
    ring
  simp only [h2] at h1
  have h3 (i : Fin 4) : ‖u p‖ ^ 2 * ‖covariantDeriv A u p (axis i)‖ ^ 2 ≤
      (conj (u p) * covariantDeriv A u p (axis i)).re ^ 2 + (3 / 2 *
        (conj (u p) * covariantDeriv A u p (fieldStructure s t p (axis i))).re ^ 2 +
          3 * (K ^ 2 * ‖u p‖ ^ 2)) := by
    set x := covariantDeriv A u p (axis i)
    set y := covariantDeriv A u p (fieldStructure s t p (axis i))
    have h4 : ‖u p‖ ^ 2 * ‖x‖ ^ 2 = (conj (u p) * x).re ^ 2 + (conj (u p) * x).im ^ 2 := by
      rw [← mul_pow, ← norm_conj (u p), ← norm_mul, ← normSq_eq_norm_sq, normSq_apply]
      ring
    have h5 : |(conj (u p) * y).re + (conj (u p) * x).im| ≤ ‖u p‖ * K := by
      have h6 : (conj (u p) * y).re + (conj (u p) * x).im = (conj (u p) * (y - I * x)).re := by
        simp only [mul_re, mul_im, sub_re, sub_im, I_re, I_im]
        ring
      rw [h6]
      refine (abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_conj]
      gcongr
      simpa [norm_axis] using h (axis i)
    have h6 := sq_le_sq' (neg_le_of_abs_le h5) (le_of_abs_le h5)
    rw [h4]
    generalize (conj (u p) * x).im = b at *
    generalize (conj (u p) * y).re = c at *
    linarith [sq_nonneg (c + 2 * (c + b))]
  rw [gradientSq, Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => h3 i).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h1]
  simp
  ring

/-- **The sizes** of the two parts of a solution. -/
theorem IsBoundedAt.sizes (h : IsBoundedAt s t α β A K κ p) (hs : IsVacuumOn D U s t) (hp : p ∈ U)
    (hκ : 0 < κ) (hK : K * D ≤ κ) : 0 ≤ K ∧ ‖firstPart s t α β p‖ ^ 2 ≤ 2 ∧
      ‖α p‖ ^ 2 + ‖β p‖ ^ 2 ≤ 4 * D ^ 2 ∧ κ * (‖firstPart s t α β p‖ ^ 2 - 1) ≤ K * D ∧
      κ * ‖secondPart s t α β p‖ ^ 2 ≤ 4 * K * D ^ 2 ∧ (κ * ‖secondPart s t α β p‖) ^ 2 ≤
        K * (κ * ((‖s p‖ ^ 2 + ‖t p‖ ^ 2) * (1 - ‖firstPart s t α β p‖ ^ 2)) + K) := by
  have hD := hs.pos hp
  have hm := hs.norm_sq_pos hp
  have h1 := hs.one_le p hp
  have h2 := hs.norm_sq_le hp
  have hK0 : 0 ≤ K := (gradientSq_nonneg _).trans h.gradientSq_secondPart_le
  have h3 := defect_eq (α := α) (β := β) hm.ne'
  have h4 := h.defect_nonneg
  have h5 := h.secondPart_le
  have h6 : K / κ ≤ ‖s p‖ ^ 2 + ‖t p‖ ^ 2 := by
    rw [div_le_iff₀ hκ]
    nlinarith
  have h7 : defect s t α β p = ‖s p‖ ^ 2 + ‖t p‖ ^ 2 - (‖α p‖ ^ 2 + ‖β p‖ ^ 2) := rfl
  set m := ‖s p‖ ^ 2 + ‖t p‖ ^ 2
  set g := ‖firstPart s t α β p‖ ^ 2
  set w := ‖secondPart s t α β p‖
  have h8 : 0 ≤ w ^ 2 / m := by positivity
  have h9 : m * (g - 1) ≤ K / κ := by linarith
  refine ⟨hK0, by nlinarith, by linarith, ?_, ?_, ?_⟩
  · have h10 := mul_le_mul_of_nonneg_left h9 hκ.le
    rw [mul_div_cancel₀ _ hκ.ne'] at h10
    by_cases hg : g ≤ 1
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 (not_le.1 hg).le)]
  · have h10 : defect s t α β p + K / κ ≤ 4 * D ^ 2 := by
      linarith [sq_nonneg ‖α p‖, sq_nonneg ‖β p‖]
    nlinarith
  · have h10 := mul_le_mul_of_nonneg_left h5 hκ.le
    have h11 : κ * (K * (defect s t α β p + K / κ)) = K * (κ * defect s t α β p + K) := by
      field_simp
    rw [mul_pow, pow_two κ, mul_assoc]
    refine h10.trans (h11.trans_le ?_)
    gcongr
    linarith

/-- **The components of the curvature** are bounded by the part that the equations do not determine
and by the distance of the spinor from the vacuum. -/
theorem abs_curvature_le_parts (hs : IsVacuumOn D U s t) (h : IsSolutionOn κ
    (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2) (fun p => conj (s p) * t p) U A α β) (hp : p ∈ U) (hκ : 0 ≤ κ)
    (hq : ‖α p‖ ^ 2 + ‖β p‖ ^ 2 ≤ 4 * D ^ 2) (hu : ‖firstPart s t α β p‖ ≤ 2) (i j : Fin 4) :
    |curvature A i j p| ≤ √(1 + ∑ k, antiSelfDual A p k ^ 2) + κ * (8 * D ^ 3 *
      ‖secondPart s t α β p‖ + 2 * D ^ 2 * |1 - ‖firstPart s t α β p‖ ^ 2|) := by
  have hD := hs.pos hp
  have hm := hs.norm_sq_pos hp
  have h0 := hs.norm_iteratedFDeriv_le p hp 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero] at h0
  have h1 : (‖s p‖ ^ 2 + ‖t p‖ ^ 2)⁻¹ ≤ D := by
    rw [inv_le_comm₀ hm hD, ← one_div, div_le_iff₀' hD]
    exact hs.one_le p hp
  obtain ⟨h2, h3⟩ := eq_firstPart_add_secondPart (α := α) (β := β) hm.ne'
  have hα : ‖α p‖ ≤ 2 * D :=
    (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖β p‖]) (by positivity)).2
  have hβ : ‖β p‖ ≤ 2 * D :=
    (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖α p‖]) (by positivity)).2
  set u := firstPart s t α β p
  set v := secondPart s t α β p
  have h4 : ‖((‖s p‖ ^ 2 + ‖t p‖ ^ 2 : ℝ) : ℂ)⁻¹‖ ≤ D := by
    rwa [norm_inv, norm_real, Real.norm_of_nonneg hm.le]
  have h5 : ‖α p - s p * u‖ ≤ D ^ 2 * ‖v‖ := by
    nth_rw 1 [h2]
    rw [add_sub_cancel_left, norm_mul, norm_neg, norm_mul, norm_conj, pow_two D]
    gcongr
    exact h0.2
  have h6 : ‖β p - t p * u‖ ≤ D ^ 2 * ‖v‖ := by
    nth_rw 1 [h3]
    rw [add_sub_cancel_left, norm_mul, norm_mul, norm_conj, pow_two D]
    gcongr
    exact h0.1
  have hsu : ‖s p * u‖ ≤ 2 * D := by
    rw [norm_mul, mul_comm 2]
    exact mul_le_mul h0.1 hu (norm_nonneg _) hD.le
  have htu : ‖t p * u‖ ≤ 2 * D := by
    rw [norm_mul, mul_comm 2]
    exact mul_le_mul h0.2 hu (norm_nonneg _) hD.le
  refine abs_curvature_le_add h hp hκ ?_ ?_ i j
  · have hsq {x y : ℂ} (hx : ‖x‖ ≤ 2 * D) (hy : ‖y‖ ≤ 2 * D) (hxy : ‖x - y‖ ≤ D ^ 2 * ‖v‖) :
        |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ 4 * D ^ 3 * ‖v‖ := by
      have k1 : ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ - ‖y‖) * (‖x‖ + ‖y‖) := by ring
      rw [k1, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖x‖ + ‖y‖)]
      refine (mul_le_mul ((abs_norm_sub_norm_le x y).trans hxy) (add_le_add hx hy) (by positivity)
        (by positivity)).trans_eq ?_
      ring
    have k1 : ‖α p‖ ^ 2 - ‖β p‖ ^ 2 - (‖s p‖ ^ 2 - ‖t p‖ ^ 2) = (‖α p‖ ^ 2 - ‖s p * u‖ ^ 2) -
        (‖β p‖ ^ 2 - ‖t p * u‖ ^ 2) - (‖s p‖ ^ 2 - ‖t p‖ ^ 2) * (1 - ‖u‖ ^ 2) := by
      rw [norm_mul, norm_mul]
      ring
    have k2 : |(‖s p‖ ^ 2 - ‖t p‖ ^ 2) * (1 - ‖u‖ ^ 2)| ≤ 2 * D ^ 2 * |1 - ‖u‖ ^ 2| := by
      rw [abs_mul]
      gcongr
      rw [abs_le]
      constructor <;> linarith [hs.norm_sq_le hp, sq_nonneg ‖s p‖, sq_nonneg ‖t p‖]
    rw [k1]
    refine (abs_sub _ _).trans ?_
    linarith [abs_sub (‖α p‖ ^ 2 - ‖s p * u‖ ^ 2) (‖β p‖ ^ 2 - ‖t p * u‖ ^ 2), hsq hα hsu h5,
      hsq hβ htu h6]
  · have k1 : conj (α p) * β p - conj (s p) * t p = conj (α p - s p * u) * β p +
        conj (s p * u) * (β p - t p * u) - conj (s p) * t p * (1 - ‖u‖ ^ 2 : ℝ) := by
      push_cast
      rw [← conj_mul', map_sub, map_mul]
      ring
    have k2 : ‖conj (s p) * t p * (1 - ‖u‖ ^ 2 : ℝ)‖ ≤ D ^ 2 * |1 - ‖u‖ ^ 2| := by
      rw [norm_mul, norm_mul, norm_conj, norm_real, Real.norm_eq_abs, pow_two D]
      gcongr
      exacts [h0.1, h0.2]
    have k3 : ‖conj (α p - s p * u) * β p‖ ≤ 2 * D ^ 3 * ‖v‖ := by
      rw [norm_mul, norm_conj]
      exact (mul_le_mul h5 hβ (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have k4 : ‖conj (s p * u) * (β p - t p * u)‖ ≤ 2 * D ^ 3 * ‖v‖ := by
      rw [norm_mul, norm_conj]
      exact (mul_le_mul hsu h6 (norm_nonneg _) (by positivity)).trans_eq (by ring)
    rw [k1]
    linarith [norm_sub_le_of_le (norm_add_le_of_le k3 k4) k2]

end SeibergWitten.MovingField

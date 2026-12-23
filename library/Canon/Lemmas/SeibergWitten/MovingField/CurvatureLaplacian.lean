/-
The curvature of solutions of the Seiberg-Witten equations for a large field that varies.
-/
import Canon.Lemmas.SeibergWitten.MovingField.Bochner
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The curvature for a large field that varies

The equations determine the selfdual part of the curvature. As the curvature is closed, its
divergence is given by the derivatives of this part, and its Laplacian by the derivatives of the
divergence. Both are quadratic in the spinor and its first derivatives, up to derivatives of the
field.

## Main results

* `SeibergWitten.MovingField.abs_sum_fderiv_curvature_sub_le`: the divergence.
* `SeibergWitten.MovingField.exists_le_flatLaplacian_antiSelfDual`: the Laplacian of the length of
  the part that the equations do not determine.
* `SeibergWitten.MovingField.le_flatLaplacian_curvature`: the Laplacian of a component.
-/

open Complex EmbeddedContact Filter SeibergWitten.ZeroLine Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.MovingField

section Connection

variable {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {η : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} {p : ℂ × ℂ}

/-- The curvature is smooth. -/
theorem contDiffAt_curvature (hA : ContDiffAt ℝ ∞ A p) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (curvature A i j) p := by
  have h := hA.fderiv_right (m := ∞) (by simp)
  exact ((h.clm_apply contDiffAt_const).clm_apply contDiffAt_const).sub
    ((h.clm_apply contDiffAt_const).clm_apply contDiffAt_const)

private theorem fderiv_curvature (hA : ContDiffAt ℝ ∞ A p) (i j : Fin 4) (x : ℂ × ℂ) :
    fderiv ℝ (curvature A i j) p x = fderiv ℝ (fderiv ℝ A) p x (axis i) (axis j) -
      fderiv ℝ (fderiv ℝ A) p x (axis j) (axis i) := by
  have h := ((hA.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h' := fun i j => (h.clm_apply (hasFDerivAt_const (axis i) p)).clm_apply
    (hasFDerivAt_const (axis j) p)
  have h1 : HasFDerivAt (curvature A i j) _ p := (h' i j).sub (h' j i)
  rw [h1.fderiv]
  simp

private theorem fderiv_fderiv_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ × ℂ → E} (hf : ContDiffAt ℝ ∞ f p) (x y : ℂ × ℂ) :
    fderiv ℝ (fderiv ℝ f) p x y = fderiv ℝ (fderiv ℝ f) p y x := by
  refine hf.isSymmSndFDerivAt ?_ _ _
  rw [minSmoothness_of_isRCLikeNormedField]
  norm_cast

/-- The curvature is closed. -/
theorem fderiv_curvature_sub (hA : ContDiffAt ℝ ∞ A p) (i j k : Fin 4) :
    fderiv ℝ (curvature A j k) p (axis i) = fderiv ℝ (curvature A i k) p (axis j) -
      fderiv ℝ (curvature A i j) p (axis k) := by
  simp only [fderiv_curvature hA]
  rw [fderiv_fderiv_comm hA (axis i) (axis j), fderiv_fderiv_comm hA (axis i) (axis k),
    fderiv_fderiv_comm hA (axis j) (axis k)]
  ring

/-- **The Laplacian of the curvature** is given by the derivatives of its divergence. -/
private theorem flatLaplacian_curvature (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) (hp : p ∈ U)
    (j k : Fin 4) : flatLaplacian (curvature A j k) p =
      fderiv ℝ (fun q => ∑ i, fderiv ℝ (curvature A i k) q (axis i)) p (axis j) -
        fderiv ℝ (fun q => ∑ i, fderiv ℝ (curvature A i j) q (axis i)) p (axis k) := by
  have hU' := hU.mem_nhds hp
  have hc := contDiffAt_curvature (hA.contDiffAt hU')
  have hd : ∀ i j x, DifferentiableAt ℝ (fun q => fderiv ℝ (curvature A i j) q x) p := fun i j x =>
    (((hc i j).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt
      (by simp)
  rw [fderiv_fun_sum fun i _ => hd i k _, fderiv_fun_sum fun i _ => hd i j _, sum_apply, sum_apply,
    ← Finset.sum_sub_distrib, flatLaplacian]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (fun q => fderiv ℝ (curvature A j k) q (axis i)) =ᶠ[𝓝 p] fun q =>
      fderiv ℝ (curvature A i k) q (axis j) - fderiv ℝ (curvature A i j) q (axis k) := by
    filter_upwards [hU'] with q hq
    exact fderiv_curvature_sub (hA.contDiffAt (hU.mem_nhds hq)) i j k
  have h2 := fun i j => fderiv_fderiv_apply ((hc i j).of_le (by norm_cast))
  rw [← h2 j k, h1.fderiv_eq, fderiv_fun_sub (hd i k _) (hd i j _), sub_apply, h2 i k, h2 i j,
    h2 i k, h2 i j, fderiv_fderiv_comm (hc i k) (axis i) (axis j),
    fderiv_fderiv_comm (hc i j) (axis i) (axis k)]

/-- The derivative of the imaginary part of `η̄ D η`. -/
private theorem fderiv_im_conj_mul (hA : ContDiffAt ℝ ∞ A p) (hη : ContDiffAt ℝ ∞ η p)
    (x y : ℂ × ℂ) : DifferentiableAt ℝ (fun q => (conj (η q) * covariantDeriv A η q y).im) p ∧
      fderiv ℝ (fun q => (conj (η q) * covariantDeriv A η q y).im) p x =
        (conj (covariantDeriv A η p x) * covariantDeriv A η p y +
          conj (η p) * covariantDeriv A (fun q => covariantDeriv A η q y) p x).im := by
  obtain ⟨L, hL, hLx⟩ := hasFDerivAt_covariantDeriv hA hη y
  have h1 : HasFDerivAt (fun q => conj (η q)) ((conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ η p)) p :=
    conjCLE.hasFDerivAt.comp p (hη.differentiableAt (by simp)).hasFDerivAt
  have h2 := imCLM.hasFDerivAt.comp p (h1.mul hL)
  refine ⟨h2.differentiableAt, ?_⟩
  have h3 : fderiv ℝ (fun q => (conj (η q) * covariantDeriv A η q y).im) p = _ := h2.fderiv
  rw [h3, covariantDeriv.eq_def A (fun q => covariantDeriv A η q y), hL.fderiv]
  simp [covariantDeriv]
  ring

/-- The derivatives of the imaginary part of `η̄ D η` commute up to the curvature. -/
private theorem fderiv_im_conj_mul_sub (hA : ContDiffAt ℝ ∞ A p) (hη : ContDiffAt ℝ ∞ η p)
    (x y : ℂ × ℂ) : fderiv ℝ (fun q => (conj (η q) * covariantDeriv A η q y).im) p x -
      fderiv ℝ (fun q => (conj (η q) * covariantDeriv A η q x).im) p y =
        ‖η p‖ ^ 2 * connectionCurvature A p x y +
          2 * (conj (covariantDeriv A η p x) * covariantDeriv A η p y).im := by
  have h := congrArg (fun z => (conj (η p) * z).im) (covariantDeriv_covariantDeriv_sub hA hη x y)
  have h1 : (conj (η p) * (I * connectionCurvature A p x y * η p)).im =
      ‖η p‖ ^ 2 * connectionCurvature A p x y := by
    have h2 : conj (η p) * (I * connectionCurvature A p x y * η p) =
        (‖η p‖ ^ 2 * connectionCurvature A p x y : ℝ) * I := by
      push_cast
      rw [← conj_mul']
      ring
    rw [h2, mul_I_im, ofReal_re]
  rw [(fderiv_im_conj_mul hA hη x y).2, (fderiv_im_conj_mul hA hη y x).2, ← h1, ← h]
  simp
  ring

end Connection

variable {κ : ℝ} {c : ℂ × ℂ → ℝ} {w α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {U : Set (ℂ × ℂ)}
  {p : ℂ × ℂ}

/-- The derivative of the product of two sections. -/
theorem hasFDerivAt_conj_mul {η θ : ℂ × ℂ → ℂ} (hη : DifferentiableAt ℝ η p)
    (hθ : DifferentiableAt ℝ θ p) : ∃ L : ℂ × ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun q => conj (η q) * θ q) L p ∧ ∀ x, L x =
        conj (covariantDeriv A η p x) * θ p + conj (η p) * covariantDeriv A θ p x := by
  have h1 : HasFDerivAt (fun q => conj (η q)) ((conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ η p)) p :=
    conjCLE.hasFDerivAt.comp p hη.hasFDerivAt
  refine ⟨_, h1.mul hθ.hasFDerivAt, fun x => ?_⟩
  simp [covariantDeriv]
  ring

private theorem hasFDerivAt_norm_sq {η : ℂ × ℂ → ℂ} (hη : DifferentiableAt ℝ η p) :
    ∃ L : ℂ × ℂ →L[ℝ] ℝ, HasFDerivAt (fun q => ‖η q‖ ^ 2) L p ∧ ∀ x, L x =
      2 * (conj (η p) * covariantDeriv A η p x).re := by
  obtain ⟨L, hL, hLx⟩ := hasFDerivAt_conj_mul (A := A) hη hη
  have h1 := reCLM.hasFDerivAt.comp p hL
  refine ⟨_, h1.congr_of_eventuallyEq (.of_forall fun q => ?_), fun x => ?_⟩
  · simp [conj_mul', ← ofReal_pow]
  · simp [hLx]
    ring

/-- The derivatives of the field in the divergence of the curvature. -/
private def fieldTerm (c : ℂ × ℂ → ℝ) (w : ℂ × ℂ → ℂ) (j : Fin 4) (p : ℂ × ℂ) : ℝ :=
  ![1, -1, 1, -1] j * fderiv ℝ c p (axis (![1, 0, 3, 2] j)) +
    2 * (![I, 1, -I, -1] j * fderiv ℝ w p (axis (![2, 2, 0, 0] j)) +
      ![1, -I, -1, I] j * fderiv ℝ w p (axis (![3, 3, 1, 1] j))).re

/-- **The divergence of the curvature** of a solution. -/
private theorem sum_fderiv_curvature (hU : IsOpen U) (hc : ContDiffOn ℝ ∞ c U)
    (hw : ContDiffOn ℝ ∞ w U) (h : IsSolutionOn κ c w U A α β) (hp : p ∈ U) (j : Fin 4) :
    ∑ i, fderiv ℝ (curvature A i j) p (axis i) =
      2 * κ * ((conj (α p) * covariantDeriv A α p (axis j)).im +
        (conj (β p) * covariantDeriv A β p (axis j)).im) + κ * fieldTerm c w j p := by
  have hU' := hU.mem_nhds hp
  have hA := h.contDiffOn_form.contDiffAt hU'
  have hα := h.differentiableAt_fst hU'
  have hβ := h.differentiableAt_snd hU'
  have hc' := (hc.contDiffAt hU').differentiableAt (by simp)
  have hw' := (hw.contDiffAt hU').differentiableAt (by simp)
  have hF := fun i j => ((contDiffAt_curvature hA i j).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨L, hL, hLx⟩ := hasFDerivAt_norm_sq (A := A) hα
  obtain ⟨L', hL', hLx'⟩ := hasFDerivAt_norm_sq (A := A) hβ
  obtain ⟨M, hM, hMx⟩ := hasFDerivAt_conj_mul (A := A) hα hβ
  have h1 : fderiv ℝ (curvature A 0 1) p + fderiv ℝ (curvature A 2 3) p =
      κ • (L - L' - fderiv ℝ c p) := by
    refine ((hF 0 1).add (hF 2 3)).unique
      ((((hL.sub hL').sub hc'.hasFDerivAt).const_mul κ).congr_of_eventuallyEq ?_)
    filter_upwards [hU'] with q hq
    exact h.trace_eq q hq
  have h2 : fderiv ℝ (curvature A 0 2) p - fderiv ℝ (curvature A 1 3) p =
      reCLM.comp ((2 * κ * I) • (M - fderiv ℝ w p)) := by
    refine ((hF 0 2).sub (hF 1 3)).unique ((reCLM.hasFDerivAt.comp p
      ((hM.sub hw'.hasFDerivAt).const_mul (2 * κ * I))).congr_of_eventuallyEq ?_)
    filter_upwards [hU'] with q hq
    simpa [axis, curvature] using congrArg re (h.curvature_eq q hq)
  have h3 : fderiv ℝ (curvature A 0 3) p + fderiv ℝ (curvature A 1 2) p =
      imCLM.comp ((2 * κ * I) • (M - fderiv ℝ w p)) := by
    refine ((hF 0 3).add (hF 1 2)).unique ((imCLM.hasFDerivAt.comp p
      ((hM.sub hw'.hasFDerivAt).const_mul (2 * κ * I))).congr_of_eventuallyEq ?_)
    filter_upwards [hU'] with q hq
    simpa [axis, curvature] using congrArg im (h.curvature_eq q hq)
  replace h1 := fun i => DFunLike.congr_fun h1 (axis i)
  replace h2 := fun i => DFunLike.congr_fun h2 (axis i)
  replace h3 := fun i => DFunLike.congr_fun h3 (axis i)
  have hs : ∀ i j x, fderiv ℝ (curvature A i j) p x = -fderiv ℝ (curvature A j i) p x :=
    fun i j x => by simp only [fderiv_curvature hA]; ring
  have hd : ∀ i x, fderiv ℝ (curvature A i i) p x = 0 :=
    fun i x => by simp only [fderiv_curvature hA]; ring
  have e1 : covariantDeriv A α p (axis 0) + I * covariantDeriv A α p (axis 1) =
      covariantDeriv A β p (axis 2) - I * covariantDeriv A β p (axis 3) := by
    simpa [axis, dbarAlong, delAlong] using h.dbarAlong_fst p hp
  have e2 : covariantDeriv A α p (axis 2) + I * covariantDeriv A α p (axis 3) =
      -(covariantDeriv A β p (axis 0) - I * covariantDeriv A β p (axis 1)) := by
    simpa [axis, dbarAlong, delAlong] using h.dbarAlong_snd p hp
  have e1r := congrArg re e1
  have e1i := congrArg im e1
  have e2r := congrArg re e2
  have e2i := congrArg im e2
  simp only [add_re, sub_re, neg_re, add_im, sub_im, neg_im, I_mul_re, I_mul_im] at e1r e1i e2r e2i
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, reCLM_apply,
    imCLM_apply, hLx, hLx', hMx, smul_eq_mul] at h1 h2 h3
  have c1 := fderiv_curvature_sub hA 1 2 3
  have c2 := fderiv_curvature_sub hA 0 2 3
  have c3 := fderiv_curvature_sub hA 0 1 3
  have c4 := fderiv_curvature_sub hA 0 1 2
  fin_cases j
  · simp only [Fin.sum_univ_four, Fin.zero_eta, hd, hs 1 0, hs 2 0, hs 3 0]
    have k1 := h1 1
    have k2 := h2 2
    have k3 := h3 3
    simp [fieldTerm] at k1 k2 k3 ⊢
    linear_combination -k1 - k2 - k3 + c1 + 2 * κ * ((α p).im * e1r - (α p).re * e1i +
      (β p).im * e2r - (β p).re * e2i)
  · simp only [Fin.sum_univ_four, Fin.mk_one, hd, hs 2 1, hs 3 1]
    have k1 := h1 0
    have k2 := h2 3
    have k3 := h3 2
    simp [fieldTerm] at k1 k2 k3 ⊢
    linear_combination k1 + k2 - k3 - c2 + 2 * κ * ((α p).re * e1r + (α p).im * e1i -
      (β p).re * e2r - (β p).im * e2i)
  · simp only [Fin.sum_univ_four, Fin.reduceFinMk, hd, hs 3 2]
    have k1 := h1 3
    have k2 := h2 0
    have k3 := h3 1
    simp [fieldTerm] at k1 k2 k3 ⊢
    linear_combination -k1 + k2 + k3 + c3 + 2 * κ * ((α p).im * e2r - (α p).re * e2i -
      (β p).im * e1r + (β p).re * e1i)
  · simp only [Fin.sum_univ_four, Fin.reduceFinMk, hd]
    have k1 := h1 2
    have k2 := h2 1
    have k3 := h3 0
    simp [fieldTerm] at k1 k2 k3 ⊢
    linear_combination k1 - k2 + k3 - c4 + 2 * κ * ((α p).re * e2r + (α p).im * e2i +
      (β p).re * e1r + (β p).im * e1i)

private theorem abs_add_two_mul_re_le {a x : ℝ} {b d y z : ℂ} (ha : |a| ≤ 1) (hb : ‖b‖ ≤ 1)
    (hd : ‖d‖ ≤ 1) : |a * x + 2 * (b * y + d * z).re| ≤ |x| + 2 * (‖y‖ + ‖z‖) := by
  have h1 := (abs_re_le_norm (b * y + d * z)).trans (norm_add_le _ _)
  rw [norm_mul, norm_mul] at h1
  have h2 := mul_le_of_le_one_left (norm_nonneg y) hb
  have h3 := mul_le_of_le_one_left (norm_nonneg z) hd
  have h4 := mul_le_of_le_one_left (abs_nonneg x) ha
  have h5 := abs_add_le (a * x) (2 * (b * y + d * z).re)
  rw [abs_mul, abs_mul, abs_two] at h5
  linarith

private theorem abs_fieldTerm_le (j : Fin 4) :
    |fieldTerm c w j p| ≤ ‖fderiv ℝ c p‖ + 4 * ‖fderiv ℝ w p‖ := by
  have h1 : ∀ i, |fderiv ℝ c p (axis i)| ≤ ‖fderiv ℝ c p‖ := fun i => by
    simpa [norm_axis] using (fderiv ℝ c p).le_opNorm (axis i)
  have h2 : ∀ i, ‖fderiv ℝ w p (axis i)‖ ≤ ‖fderiv ℝ w p‖ := fun i => by
    simpa [norm_axis] using (fderiv ℝ w p).le_opNorm (axis i)
  refine (abs_add_two_mul_re_le ?_ ?_ ?_).trans ?_
  · fin_cases j <;> simp
  · fin_cases j <;> simp
  · fin_cases j <;> simp
  · linarith [h1 (![1, 0, 3, 2] j), h2 (![2, 2, 0, 0] j), h2 (![3, 3, 1, 1] j)]

private theorem abs_fderiv_fieldTerm_le (hc : ContDiffAt ℝ ∞ c p) (hw : ContDiffAt ℝ ∞ w p)
    (j i : Fin 4) : DifferentiableAt ℝ (fieldTerm c w j) p ∧
    |fderiv ℝ (fieldTerm c w j) p (axis i)| ≤
      ‖fderiv ℝ (fderiv ℝ c) p‖ + 4 * ‖fderiv ℝ (fderiv ℝ w) p‖ := by
  have h1 := fun i => (((hc.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const (axis i) p))
  have h2 := fun i => (((hw.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const (axis i) p))
  have h3 : HasFDerivAt (fieldTerm c w j) _ p := ((h1 (![1, 0, 3, 2] j)).const_mul
    (![1, -1, 1, -1] j)).add ((reCLM.hasFDerivAt.comp p (((h2 (![2, 2, 0, 0] j)).const_mul
      (![I, 1, -I, -1] j)).add ((h2 (![3, 3, 1, 1] j)).const_mul (![1, -I, -1, I] j)))).const_mul 2)
  refine ⟨h3.differentiableAt, ?_⟩
  have h4 : ∀ k, |fderiv ℝ (fderiv ℝ c) p (axis i) (axis k)| ≤ ‖fderiv ℝ (fderiv ℝ c) p‖ :=
    fun k => by simpa [norm_axis] using (fderiv ℝ (fderiv ℝ c) p).le_opNorm₂ (axis i) (axis k)
  have h5 : ∀ k, ‖fderiv ℝ (fderiv ℝ w) p (axis i) (axis k)‖ ≤ ‖fderiv ℝ (fderiv ℝ w) p‖ :=
    fun k => by simpa [norm_axis] using (fderiv ℝ (fderiv ℝ w) p).le_opNorm₂ (axis i) (axis k)
  have h6 : fderiv ℝ (fieldTerm c w j) p (axis i) = ![1, -1, 1, -1] j *
      fderiv ℝ (fderiv ℝ c) p (axis i) (axis (![1, 0, 3, 2] j)) + 2 * (![I, 1, -I, -1] j *
        fderiv ℝ (fderiv ℝ w) p (axis i) (axis (![2, 2, 0, 0] j)) + ![1, -I, -1, I] j *
          fderiv ℝ (fderiv ℝ w) p (axis i) (axis (![3, 3, 1, 1] j))).re := by
    rw [h3.fderiv]
    simp
    ring
  rw [h6]
  refine (abs_add_two_mul_re_le ?_ ?_ ?_).trans ?_
  · fin_cases j <;> simp
  · fin_cases j <;> simp
  · fin_cases j <;> simp
  · linarith [h4 (![1, 0, 3, 2] j), h5 (![2, 2, 0, 0] j), h5 (![3, 3, 1, 1] j)]

/-- **The Laplacian of the curvature** of a solution. -/
private theorem flatLaplacian_curvature_eq (hU : IsOpen U) (hc : ContDiffOn ℝ ∞ c U)
    (hw : ContDiffOn ℝ ∞ w U) (h : IsSolutionOn κ c w U A α β) (hp : p ∈ U) (j k : Fin 4) :
    flatLaplacian (curvature A j k) p =
      2 * κ * ((‖α p‖ ^ 2 + ‖β p‖ ^ 2) * curvature A j k p +
        2 * ((conj (covariantDeriv A α p (axis j)) * covariantDeriv A α p (axis k)).im +
          (conj (covariantDeriv A β p (axis j)) * covariantDeriv A β p (axis k)).im)) +
        κ * (fderiv ℝ (fieldTerm c w k) p (axis j) - fderiv ℝ (fieldTerm c w j) p (axis k)) := by
  have hU' := hU.mem_nhds hp
  have hA := h.contDiffOn_form.contDiffAt hU'
  have hα := h.contDiffOn_first.contDiffAt hU'
  have hβ := h.contDiffOn_second.contDiffAt hU'
  have h1 : ∀ j k, fderiv ℝ (fun q => ∑ i, fderiv ℝ (curvature A i j) q (axis i)) p (axis k) =
      2 * κ * (fderiv ℝ (fun q => (conj (α q) * covariantDeriv A α q (axis j)).im) p (axis k) +
        fderiv ℝ (fun q => (conj (β q) * covariantDeriv A β q (axis j)).im) p (axis k)) +
          κ * fderiv ℝ (fieldTerm c w j) p (axis k) := by
    intro j k
    have h2 := eventuallyEq_of_mem hU' fun q hq => sum_fderiv_curvature hU hc hw h hq j
    have h3 := ((((fderiv_im_conj_mul hA hα (axis k) (axis j)).1.hasFDerivAt.add
      (fderiv_im_conj_mul hA hβ (axis k) (axis j)).1.hasFDerivAt).const_mul (2 * κ)).add
        ((abs_fderiv_fieldTerm_le (hc.contDiffAt hU') (hw.contDiffAt hU')
          j k).1.hasFDerivAt.const_mul κ)).congr_of_eventuallyEq h2
    simp only [h3.fderiv, add_apply, smul_apply, smul_eq_mul]
  have h4 := fderiv_im_conj_mul_sub hA hα (axis j) (axis k)
  have h5 := fderiv_im_conj_mul_sub hA hβ (axis j) (axis k)
  rw [flatLaplacian_curvature hU h.contDiffOn_form hp, h1, h1, curvature]
  linear_combination 2 * κ * (h4 + h5)

/-- **The Laplacian of a length** is at least the component of the Laplacian of the vector. -/
private theorem sum_mul_flatLaplacian_le {f : Fin 3 → ℂ × ℂ → ℝ}
    (hf : ∀ k, ContDiffAt ℝ 2 (f k) p) : ∑ k, f k p * flatLaplacian (f k) p ≤
      √(1 + ∑ k, f k p ^ 2) * flatLaplacian (fun q => √(1 + ∑ k, f k q ^ 2)) p := by
  set S := fun q => √(1 + ∑ k, f k q ^ 2) with hS
  have h0 : ∀ q, 0 < 1 + ∑ k, f k q ^ 2 := fun q => by positivity
  have hSS : ∀ q, S q * S q = 1 + (f 0 q * f 0 q + (f 1 q * f 1 q + f 2 q * f 2 q)) := fun q => by
    rw [hS, Real.mul_self_sqrt (h0 q).le, Fin.sum_univ_three]
    ring
  have hSd : ContDiffAt ℝ 2 S p :=
    ContDiffAt.sqrt (contDiffAt_const.add (ContDiffAt.sum fun k _ => (hf k).pow 2)) (h0 p).ne'
  have hm := fun k => (hf k).mul (hf k)
  have h1 : flatLaplacian (fun q => S q * S q) p =
      flatLaplacian (fun q => 1 + (f 0 q * f 0 q + (f 1 q * f 1 q + f 2 q * f 2 q))) p :=
    congrArg (flatLaplacian · p) (funext hSS)
  rw [flatLaplacian_mul hSd hSd,
    flatLaplacian_add contDiffAt_const ((hm 0).add ((hm 1).add (hm 2))),
    flatLaplacian_add (hm 0) ((hm 1).add (hm 2)), flatLaplacian_add (hm 1) (hm 2),
    flatLaplacian_const, flatLaplacian_mul (hf 0) (hf 0), flatLaplacian_mul (hf 1) (hf 1),
    flatLaplacian_mul (hf 2) (hf 2)] at h1
  have h2 : ∀ i, fderiv ℝ S p (axis i) * fderiv ℝ S p (axis i) ≤
      fderiv ℝ (f 0) p (axis i) * fderiv ℝ (f 0) p (axis i) +
        fderiv ℝ (f 1) p (axis i) * fderiv ℝ (f 1) p (axis i) +
          fderiv ℝ (f 2) p (axis i) * fderiv ℝ (f 2) p (axis i) := by
    intro i
    have hd := fun k => ((hf k).differentiableAt two_ne_zero).hasFDerivAt
    have hSd' := (hSd.differentiableAt two_ne_zero).hasFDerivAt
    have h3 := (hSd'.mul hSd').unique (((((hd 0).mul (hd 0)).add (((hd 1).mul (hd 1)).add
      ((hd 2).mul (hd 2)))).const_add 1).congr_of_eventuallyEq (.of_forall hSS))
    have h4 := DFunLike.congr_fun h3 (axis i)
    simp only [add_apply, smul_apply, smul_eq_mul] at h4
    have h5 := hSS p
    have h6 : 0 < S p := Real.sqrt_pos.2 (h0 p)
    set a := fderiv ℝ S p (axis i)
    set x := fderiv ℝ (f 0) p (axis i)
    set y := fderiv ℝ (f 1) p (axis i)
    set z := fderiv ℝ (f 2) p (axis i)
    have h7 : S p * a = f 0 p * x + f 1 p * y + f 2 p * z := by linarith
    refine le_of_mul_le_mul_left (a := S p * S p) ?_ (mul_pos h6 h6)
    have h8 : S p * S p * (a * a) = (f 0 p * x + f 1 p * y + f 2 p * z) ^ 2 := by
      rw [← h7]
      ring
    rw [h8, h5]
    nlinarith [sq_nonneg (f 0 p * y - f 1 p * x), sq_nonneg (f 0 p * z - f 2 p * x),
      sq_nonneg (f 1 p * z - f 2 p * y), sq_nonneg x, sq_nonneg y, sq_nonneg z]
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h3
  rw [Fin.sum_univ_three]
  linarith

/-- The part of `x ∧ y` that is not selfdual, for the real and imaginary parts `x` and `y`. -/
private theorem abs_sum_mul_le (f : Fin 3 → ℝ) (d : Fin 4 → ℂ) {S : ℝ} (hS : 0 ≤ S)
    (hf : ∑ k, f k ^ 2 ≤ S ^ 2) : |∑ k, f k * ((conj (d 0) * d k.succ).im +
      (conj (d (![3, 1, 2] k)) * d (![2, 3, 1] k)).im)| ≤ S * ∑ i, ‖d i‖ ^ 2 / 2 := by
  have h1 : ∀ i, ‖d i‖ ^ 2 = (d i).re ^ 2 + (d i).im ^ 2 := fun i => by
    rw [← normSq_eq_norm_sq, normSq_apply]
    ring
  have h2 : ∀ i j, (conj (d i) * d j).im = (d i).re * (d j).im - (d i).im * (d j).re := by
    intro i j
    simp
    exact rfl
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  set g := fun i j => (conj (d i) * d j).im
  have h3 : (g 0 1 + g 3 2) ^ 2 + (g 0 2 + g 1 3) ^ 2 + (g 0 3 + g 2 1) ^ 2 ≤
      (∑ i, ‖d i‖ ^ 2 / 2) ^ 2 := by
    simp only [g, Fin.sum_univ_four, h1, h2]
    linarith [sq_nonneg ((d 0).re ^ 2 + (d 1).re ^ 2 + (d 2).re ^ 2 + (d 3).re ^ 2 -
      ((d 0).im ^ 2 + (d 1).im ^ 2 + (d 2).im ^ 2 + (d 3).im ^ 2)), sq_nonneg ((d 0).re * (d 0).im +
      (d 1).re * (d 1).im + (d 2).re * (d 2).im + (d 3).re * (d 3).im)]
  refine le_trans ?_ (mul_le_mul hf h3 (by positivity) (by positivity))
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  change (f 0 * (g 0 1 + g 3 2) + f 1 * (g 0 2 + g 1 3) + f 2 * (g 0 3 + g 2 1)) ^ 2 ≤ _
  linarith [sq_nonneg (f 0 * (g 0 2 + g 1 3) - f 1 * (g 0 1 + g 3 2)),
    sq_nonneg (f 0 * (g 0 3 + g 2 1) - f 2 * (g 0 1 + g 3 2)),
    sq_nonneg (f 1 * (g 0 3 + g 2 1) - f 2 * (g 0 2 + g 1 3))]

/-- The components of the curvature that the equations do not determine. -/
private theorem antiSelfDual_eq (q : ℂ × ℂ) (k : Fin 3) :
    antiSelfDual A q k = curvature A 0 k.succ q + curvature A (![3, 1, 2] k) (![2, 3, 1] k) q := by
  have h : ∀ i j, curvature A i j q = -curvature A j i q := fun i j => by
    simp only [curvature, connectionCurvature]
    ring
  fin_cases k
  · simp [antiSelfDual, h 3 2]
    exact rfl
  · simp [antiSelfDual]
  · simp [antiSelfDual, h 2 1]
    exact rfl

/-- The components of the curvature that the equations do not determine are smooth. -/
theorem contDiffAt_antiSelfDual (hA : ContDiffAt ℝ ∞ A p) (k : Fin 3) :
    ContDiffAt ℝ ∞ (fun q => antiSelfDual A q k) p := by
  simp only [antiSelfDual_eq]
  exact (contDiffAt_curvature hA _ _).add (contDiffAt_curvature hA _ _)

/-- **The Laplacian of the curvature**, for any field with bounded derivatives. -/
theorem exists_le_flatLaplacian_antiSelfDual (D : ℝ) : ∃ K : ℝ, 0 < K ∧
    ∀ {κ : ℝ} {U : Set (ℂ × ℂ)} {c : ℂ × ℂ → ℝ} {w α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ},
      0 < κ → IsOpen U → ContDiffOn ℝ ∞ c U → ContDiffOn ℝ ∞ w U → IsSolutionOn κ c w U A α β →
      ∀ p ∈ U, ‖iteratedFDeriv ℝ 2 c p‖ ≤ D → ‖iteratedFDeriv ℝ 2 w p‖ ≤ D →
      2 * κ * (‖α p‖ ^ 2 + ‖β p‖ ^ 2) * √(1 + ∑ k, antiSelfDual A p k ^ 2) -
        2 * κ * (gradientSq A α p + gradientSq A β p) - K * κ * (1 + ‖α p‖ ^ 2 + ‖β p‖ ^ 2) ≤
          flatLaplacian (fun q => √(1 + ∑ k, antiSelfDual A q k ^ 2)) p := by
  refine ⟨2 + 60 * |D|, by positivity, fun {κ U c w α β A} hκ hU hc hw h p hp hcD hwD => ?_⟩
  have hU' := hU.mem_nhds hp
  have hA := h.contDiffOn_form.contDiffAt hU'
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at hcD hwD
  have hF := fun i j => (contDiffAt_curvature hA i j).of_le (by norm_cast : (2 : ℕ∞ω) ≤ ∞)
  set f : Fin 3 → ℂ × ℂ → ℝ := fun k q => antiSelfDual A q k with hf
  have hf' : ∀ k, f k = fun q => curvature A 0 k.succ q +
      curvature A (![3, 1, 2] k) (![2, 3, 1] k) q := fun k => funext fun q => antiSelfDual_eq q k
  have h1 := sum_mul_flatLaplacian_le (f := f) fun k =>
    (contDiffAt_antiSelfDual hA k).of_le (by norm_cast)
  have h2 := fun k => (congrArg (flatLaplacian · p) (hf' k)).trans
    (flatLaplacian_add (hF 0 k.succ) (hF (![3, 1, 2] k) (![2, 3, 1] k)))
  have h3 := flatLaplacian_curvature_eq hU hc hw h hp
  have h4 : ∀ i j, |fderiv ℝ (fieldTerm c w j) p (axis i)| ≤ 5 * |D| := fun i j => by
    linarith [(abs_fderiv_fieldTerm_le (hc.contDiffAt hU') (hw.contDiffAt hU') j i).2,
      le_abs_self D]
  set S := √(1 + ∑ k, f k p ^ 2) with hS
  have hS2 : S ^ 2 = 1 + ∑ k, f k p ^ 2 := Real.sq_sqrt (by positivity)
  have hS1 : 1 ≤ S := Real.one_le_sqrt.2 (le_add_of_nonneg_right (by positivity))
  have hS3 : ∑ k, f k p ^ 2 ≤ S ^ 2 := (le_add_of_nonneg_left zero_le_one).trans_eq hS2.symm
  have h5 := neg_le_of_abs_le (abs_sum_mul_le (fun k => f k p)
    (fun i => covariantDeriv A α p (axis i)) (zero_le_one.trans hS1) hS3)
  have h6 := neg_le_of_abs_le (abs_sum_mul_le (fun k => f k p)
    (fun i => covariantDeriv A β p (axis i)) (zero_le_one.trans hS1) hS3)
  rw [← Finset.sum_div] at h5 h6
  change -(S * (gradientSq A α p / 2)) ≤ _ at h5
  change -(S * (gradientSq A β p / 2)) ≤ _ at h6
  have h7 : ∀ k, f k p * (2 * κ * ((‖α p‖ ^ 2 + ‖β p‖ ^ 2) * f k p) + 2 * κ * 2 *
      (((conj (covariantDeriv A α p (axis 0)) * covariantDeriv A α p (axis k.succ)).im +
        (conj (covariantDeriv A α p (axis (![3, 1, 2] k))) *
          covariantDeriv A α p (axis (![2, 3, 1] k))).im) +
      ((conj (covariantDeriv A β p (axis 0)) * covariantDeriv A β p (axis k.succ)).im +
        (conj (covariantDeriv A β p (axis (![3, 1, 2] k))) *
          covariantDeriv A β p (axis (![2, 3, 1] k))).im))) - κ * (20 * |D| * S) ≤
            f k p * flatLaplacian (f k) p := by
    intro k
    have h8 : |f k p| ≤ S := Real.abs_le_sqrt ((Finset.single_le_sum (f := fun k => f k p ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ k)).trans (by linarith))
    have h9 : f k p = _ := antiSelfDual_eq (A := A) p k
    set e := fun i j => fderiv ℝ (fieldTerm c w j) p (axis i) with he
    have h10 : -(20 * |D| * S) ≤ f k p * (e 0 k.succ - e k.succ 0 +
        (e (![3, 1, 2] k) (![2, 3, 1] k) - e (![2, 3, 1] k) (![3, 1, 2] k))) := by
      refine neg_le_of_abs_le ?_
      rw [abs_mul, mul_comm]
      refine mul_le_mul ?_ h8 (abs_nonneg _) (by positivity)
      refine (abs_add_le _ _).trans ?_
      linarith [abs_sub (e 0 k.succ) (e k.succ 0), abs_sub (e (![3, 1, 2] k) (![2, 3, 1] k))
        (e (![2, 3, 1] k) (![3, 1, 2] k)), h4 0 k.succ, h4 k.succ 0,
        h4 (![3, 1, 2] k) (![2, 3, 1] k), h4 (![2, 3, 1] k) (![3, 1, 2] k)]
    rw [h2 k, h3, h3]
    refine le_of_sub_nonneg ((mul_nonneg hκ.le (neg_le_iff_add_nonneg.1 h10)).trans_eq ?_)
    simp only [he]
    linear_combination (2 * κ * (‖α p‖ ^ 2 + ‖β p‖ ^ 2) * f k p) * h9
  replace h7 := (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h7 k).trans h1
  have h8 : 0 ≤ κ * (‖α p‖ ^ 2 + ‖β p‖ ^ 2) * (S - 1) :=
    mul_nonneg (by positivity) (sub_nonneg.2 hS1)
  have h9 : 0 ≤ κ * S * (2 + 60 * |D| * (‖α p‖ ^ 2 + ‖β p‖ ^ 2)) := by positivity
  have h10 : S ^ 2 * (κ * (‖α p‖ ^ 2 + ‖β p‖ ^ 2)) = _ := congrArg (· * _) hS2
  refine le_of_mul_le_mul_left (a := S) ?_ (zero_lt_one.trans_le hS1)
  refine le_trans ?_ h7
  replace h5 := mul_le_mul_of_nonneg_left h5 hκ.le
  replace h6 := mul_le_mul_of_nonneg_left h6 hκ.le
  simp only [Fin.sum_univ_three] at h5 h6 h10 ⊢
  linarith


/-- The field of a vacuum has bounded derivatives. -/
theorem exists_norm_iteratedFDeriv_field_le (D : ℝ) : ∃ C : ℝ, ∀ {U : Set (ℂ × ℂ)}
    {s t : ℂ × ℂ → ℂ}, IsVacuumOn D U s t → ContDiffOn ℝ ∞ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2) U ∧
      ContDiffOn ℝ ∞ (fun p => conj (s p) * t p) U ∧ ∀ p ∈ U, ∀ n ≤ 3,
        ‖iteratedFDeriv ℝ n (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2) p‖ ≤ C ∧
          ‖iteratedFDeriv ℝ n (fun p => conj (s p) * t p) p‖ ≤ C := by
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2 :=
    (ContDiff.norm_sq ℝ contDiff_fst).sub (ContDiff.norm_sq ℝ contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun p : ℂ × ℂ => conj p.1 * p.2 :=
    (conjCLE.contDiff.comp contDiff_fst).mul contDiff_snd
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_le h1.contDiffOn D
  obtain ⟨C', hC'⟩ := exists_norm_iteratedFDeriv_le h2.contDiffOn D
  exact ⟨max C C', fun hs => ⟨(hC hs).1, (hC' hs).1, fun p hp n hn =>
    ⟨((hC hs).2 p hp n hn).trans (le_max_left _ _),
      ((hC' hs).2 p hp n hn).trans (le_max_right _ _)⟩⟩⟩

/-- **The divergence of the curvature** of a solution, up to the derivatives of the field. -/
theorem abs_sum_fderiv_curvature_sub_le (hκ : 0 ≤ κ) (hU : IsOpen U) (hc : ContDiffOn ℝ ∞ c U)
    (hw : ContDiffOn ℝ ∞ w U) (h : IsSolutionOn κ c w U A α β) (hp : p ∈ U) (j : Fin 4) :
    |∑ i, fderiv ℝ (curvature A i j) p (axis i) - 2 * κ * (conj (α p) *
      covariantDeriv A α p (axis j) + conj (β p) * covariantDeriv A β p (axis j)).im| ≤
        κ * (‖fderiv ℝ c p‖ + 4 * ‖fderiv ℝ w p‖) := by
  rw [sum_fderiv_curvature hU hc hw h hp, add_im, add_sub_cancel_left, abs_mul, abs_of_nonneg hκ]
  exact mul_le_mul_of_nonneg_left (abs_fieldTerm_le j) hκ

/-- **The Laplacian of a component of the curvature.** -/
theorem le_flatLaplacian_curvature (hκ : 0 ≤ κ) (hU : IsOpen U) (hc : ContDiffOn ℝ ∞ c U)
    (hw : ContDiffOn ℝ ∞ w U) (h : IsSolutionOn κ c w U A α β) (hp : p ∈ U) {D : ℝ}
    (hcD : ‖iteratedFDeriv ℝ 2 c p‖ ≤ D) (hwD : ‖iteratedFDeriv ℝ 2 w p‖ ≤ D) (j k : Fin 4) :
    2 * κ * (‖α p‖ ^ 2 + ‖β p‖ ^ 2) * (|curvature A j k p| - 1) - 4 * κ *
      (‖covariantDeriv A α p (axis j)‖ * ‖covariantDeriv A α p (axis k)‖ +
        ‖covariantDeriv A β p (axis j)‖ * ‖covariantDeriv A β p (axis k)‖) - 10 * D * κ ≤
          flatLaplacian (fun q => √(1 + curvature A j k q ^ 2)) p := by
  have hU' := hU.mem_nhds hp
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at hcD hwD
  have h1 := sum_mul_flatLaplacian_le (f := ![curvature A j k, 0, 0]) (p := p) (by
    intro i
    fin_cases i
    exacts [(contDiffAt_curvature (h.contDiffOn_form.contDiffAt hU') j k).of_le (by norm_cast),
      contDiffAt_const, contDiffAt_const])
  have h2 (i l : Fin 4) : |fderiv ℝ (fieldTerm c w i) p (axis l)| ≤ 5 * D := by
    linarith [(abs_fderiv_fieldTerm_le (hc.contDiffAt hU') (hw.contDiffAt hU') i l).2]
  have h3 (x y : ℂ) : |(conj x * y).im| ≤ ‖x‖ * ‖y‖ := by
    simpa using abs_im_le_norm (conj x * y)
  replace h1 : curvature A j k p * flatLaplacian (curvature A j k) p ≤
      √(1 + curvature A j k p ^ 2) * flatLaplacian (fun q => √(1 + curvature A j k q ^ 2)) p := by
    simpa [Fin.sum_univ_three] using h1
  rw [flatLaplacian_curvature_eq hU hc hw h hp] at h1
  set E := curvature A j k p
  set S := √(1 + E ^ 2)
  set a := (conj (covariantDeriv A α p (axis j)) * covariantDeriv A α p (axis k)).im
  set b := (conj (covariantDeriv A β p (axis j)) * covariantDeriv A β p (axis k)).im
  set G := ‖covariantDeriv A α p (axis j)‖ * ‖covariantDeriv A α p (axis k)‖ +
    ‖covariantDeriv A β p (axis j)‖ * ‖covariantDeriv A β p (axis k)‖ with hG
  have hS : 0 < S := Real.sqrt_pos.2 (by positivity)
  have hS2 : S ^ 2 = 1 + E ^ 2 := Real.sq_sqrt (by positivity)
  have hSE : |E| ≤ S := Real.abs_le_sqrt (le_add_of_nonneg_left zero_le_one)
  have h4 : |a + b| ≤ G := (abs_add_le a b).trans (add_le_add (h3 _ _) (h3 _ _))
  have h5 : |fderiv ℝ (fieldTerm c w k) p (axis j) - fderiv ℝ (fieldTerm c w j) p (axis k)| ≤
      10 * D := (abs_sub _ _).trans (by linarith [h2 k j, h2 j k])
  have h6 : S * (|E| - 1) ≤ E ^ 2 := by
    nlinarith [sq_abs E, abs_nonneg E]
  have h7 {x y : ℝ} (hx : |x| ≤ y) : -(S * y) ≤ E * x := by
    refine neg_le_of_abs_le ((abs_mul E x).trans_le ?_)
    exact mul_le_mul hSE hx (abs_nonneg x) hS.le
  refine le_of_mul_le_mul_left (le_trans ?_ h1) hS
  have h8 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2 * κ * (‖α p‖ ^ 2 + ‖β p‖ ^ 2) by positivity)
  have h9 := mul_le_mul_of_nonneg_left (h7 h4) (show 0 ≤ 4 * κ by positivity)
  have h10 := mul_le_mul_of_nonneg_left (h7 h5) hκ
  linarith

end SeibergWitten.MovingField

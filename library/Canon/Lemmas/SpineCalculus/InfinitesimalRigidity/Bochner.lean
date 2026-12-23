/-
The integrated positivity inequality against the averaging kernel.
-/
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Mollify
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The positivity against a kernel

Against the kernel at a point, a closed field has squared norm plus the pairing of its flux with
the gradient of the kernel at most the pairing of its codifferential with its symmetric trace.
The average of a field is a field of class one whose codifferential is small with the field.

## Main results

* `SpineCalculus.InfinitesimalRigidity.kernelDefect_le`
* `SpineCalculus.InfinitesimalRigidity.IsWeight.contDiffOn_averagedField`
-/

noncomputable section

open MeasureTheory Set Filter Topology Function

namespace SpineCalculus.InfinitesimalRigidity

/-- The squared norm of a triple. -/
def tripleNormSq (a : Fin 3 → Fin 3 → ℂ) : ℝ :=
  ∑ j, frobInner (a j) (a j)

/-- The squared norm in coordinates. -/
theorem frobInner_self (v : Fin 3 → ℂ) :
    frobInner v v = ‖v 0‖ ^ 2 + 2 * ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 := by
  simp only [frobInner, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The squared norm is non-negative. -/
theorem frobInner_self_nonneg (v : Fin 3 → ℂ) : 0 ≤ frobInner v v := by
  rw [frobInner_self]; positivity

/-- The Cauchy–Schwarz inequality of the inner product. -/
theorem frobInner_sq_le (v w : Fin 3 → ℂ) :
    frobInner v w ^ 2 ≤ frobInner v v * frobInner w w := by
  have h : ∀ x : ℝ, 0 ≤ frobInner w w * (x * x) + 2 * frobInner v w * x + frobInner v v := by
    intro x
    have := frobInner_self_nonneg (v + x • w)
    simp only [frobInner_add_left, frobInner_add_right, frobInner_smul_left, frobInner_smul_right]
      at this
    rw [frobInner_comm w v] at this
    linarith
  have := discrim_le_zero h
  simp only [discrim] at this
  linarith

/-- The squared norm of a triple is non-negative. -/
theorem tripleNormSq_nonneg (a : Fin 3 → Fin 3 → ℂ) : 0 ≤ tripleNormSq a :=
  Finset.sum_nonneg fun _ _ => frobInner_self_nonneg _

/-- The supremum norm of a triple is bounded by its norm. -/
theorem norm_sq_le_tripleNormSq (a : Fin 3 → Fin 3 → ℂ) : ‖a‖ ^ 2 ≤ tripleNormSq a := by
  have h : ∀ j l, ‖a j l‖ ^ 2 ≤ tripleNormSq a := fun j l => by
    refine le_trans ?_ (Finset.single_le_sum (fun k _ => frobInner_self_nonneg (a k))
      (Finset.mem_univ j))
    rw [frobInner_self]
    fin_cases l <;> simp <;> nlinarith [sq_nonneg ‖a j 0‖, sq_nonneg ‖a j 1‖, sq_nonneg ‖a j 2‖]
  rw [← Real.sqrt_le_sqrt_iff (tripleNormSq_nonneg a), Real.sqrt_sq (norm_nonneg a)]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j =>
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun l => ?_
  exact Real.le_sqrt_of_sq_le (h j l)

/-- A bilinear form on spaces of finite dimension is bounded. -/
theorem exists_bilin_bound {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) : ∃ C, 0 ≤ C ∧ ∀ v w, |B v w| ≤ C * ‖v‖ * ‖w‖ := by
  let Bc := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (W →ₗ[ℝ] ℝ) ≃ₗ[ℝ] W →L[ℝ] ℝ).toLinearMap.comp B)
  exact ⟨‖Bc‖, norm_nonneg Bc, fun v w => by simpa [Bc] using Bc.le_opNorm₂ v w⟩

/-- The flux is bilinear. -/
theorem frobInner_flux_linear (i : Fin 3) :
    ∃ B : (Fin 3 → Fin 3 → ℂ) →ₗ[ℝ] (Fin 3 → Fin 3 → ℂ) →ₗ[ℝ] ℝ, ∀ a b, B a b = flux a b i := by
  let S : (Fin 3 → Fin 3 → ℂ) →ₗ[ℝ] (Fin 3 → ℂ) :=
    ∑ j, (symActL (tangentBasis j)).comp (LinearMap.proj j)
  refine ⟨frobInnerL.compl₁₂ (LinearMap.proj i) S - (1 / 2 : ℝ) • ∑ j, frobInnerL.compl₁₂
    ((symActL (tangentBasis i)).comp (LinearMap.proj j)) (LinearMap.proj j), fun a b => ?_⟩
  have hS : S b = symTrace b := by simp [S, symTrace, symActL]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.compl₁₂_apply, LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul, hS]
  rfl

/-- The flux of a triple with itself is continuous. -/
theorem continuous_flux (i : Fin 3) : Continuous fun a => flux a a i := by
  simp only [flux, fluxForm, symTrace, frobInner, symAct, bracket, Fin.sum_univ_three]
  fun_prop

/-- The squared norm of a triple is continuous. -/
theorem continuous_tripleNormSq : Continuous tripleNormSq := by
  unfold tripleNormSq frobInner
  fun_prop

/-- The flux of two fields differs by at most their difference times their sum. -/
theorem exists_abs_flux_sub_le :
    ∃ C, 0 ≤ C ∧ ∀ a b i, |flux a a i - flux b b i| ≤ C * ‖a - b‖ * (‖a‖ + ‖b‖) ∧
      |flux a a i| ≤ C * ‖a‖ ^ 2 := by
  choose B hB using frobInner_flux_linear
  choose C hC0 hC using fun i => exists_bilin_bound (B i)
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC0 i, fun a b i => ?_⟩
  have hle : C i ≤ ∑ i, C i := Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_univ i)
  constructor
  · have : flux a a i - flux b b i = B i (a - b) a + B i b (a - b) := by
      rw [← hB i, ← hB i, map_sub, map_sub, LinearMap.sub_apply]; ring
    rw [this]
    calc |B i (a - b) a + B i b (a - b)| ≤ C i * ‖a - b‖ * ‖a‖ + C i * ‖b‖ * ‖a - b‖ :=
          (abs_add_le _ _).trans (add_le_add (hC i _ _) (hC i _ _))
      _ = C i * ‖a - b‖ * (‖a‖ + ‖b‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
          (add_nonneg (norm_nonneg _) (norm_nonneg _))
  · rw [← hB i]
    calc |B i a a| ≤ C i * ‖a‖ * ‖a‖ := hC i _ _
      _ = C i * ‖a‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- The pairing of the flux of a field with the gradient of a function. -/
def fluxGrad (a : ℂ × ℝ → Fin 3 → Fin 3 → ℂ) (φ : ℂ × ℝ → ℝ) (y : ℂ × ℝ) : ℝ :=
  ∑ i, flux (a y) (a y) i * fderiv ℝ φ y (y.2 • tangentBasis i)

/-- The pairing of the flux of a map agrees with that of its framed differential. -/
theorem fluxPair_eq_fluxGrad (f : ℂ × ℝ → Fin 3 → ℂ) (φ : ℂ × ℝ → ℝ) :
    fluxPair f φ = fluxGrad (frameField f) φ :=
  rfl

/-- The squared norm against the kernel plus the flux against its gradient, integrated. -/
def kernelDefect (a : ℂ × ℝ → Fin 3 → Fin 3 → ℂ) (o : ℂ × ℝ) : ℝ :=
  ∫ y in {y : ℂ × ℝ | 0 < y.2},
    (pairKernel o y * tripleNormSq (a y) + fluxGrad a (pairKernel o) y) / y.2 ^ 3

variable {a : ℂ × ℝ → Fin 3 → Fin 3 → ℂ}

/-- The kernel is flat off its box. -/
theorem fderiv_pairKernel_eq_zero {o y : ℂ × ℝ} (h : y ∉ kernelBox o) :
    fderiv ℝ (pairKernel o) y = 0 :=
  fderiv_eq_zero_of_notMem (isCompact_kernelBox o).isClosed
    (fun _ => pairKernel_eq_zero_of_notMem) h

/-- The integrand of the defect is integrable for a continuous field. -/
theorem integrableOn_kernelDefect (ha : ContinuousOn a {y | 0 < y.2}) {o : ℂ × ℝ}
    (ho : 0 < o.2) :
    IntegrableOn (fun y => (pairKernel o y * tripleNormSq (a y) + fluxGrad a (pairKernel o) y) /
      y.2 ^ 3) {y | 0 < y.2} := by
  refine IntegrableOn.of_forall_sdiff_eq_zero ?_
    (isOpen_lt continuous_const continuous_snd).measurableSet (s := kernelBox o)
    fun y hy => by simp [pairKernel_eq_zero_of_notMem hy.2, fluxGrad,
      fderiv_pairKernel_eq_zero hy.2]
  have hsub := kernelBox_subset ho
  have ha' := ha.mono hsub
  have hk := (contDiff_pairKernel ho).continuous
  have hdk := (contDiff_pairKernel ho).continuous_fderiv (by simp)
  refine ContinuousOn.integrableOn_compact (isCompact_kernelBox o) (ContinuousOn.div ?_
    (by fun_prop) fun y hy => pow_ne_zero 3 (ne_of_gt (show (0 : ℝ) < y.2 from hsub hy)))
  exact (hk.continuousOn.mul (continuous_tripleNormSq.comp_continuousOn ha')).add
    (continuousOn_finsetSum _ fun i _ => ((continuous_flux i).comp_continuousOn ha').mul
      (hdk.clm_apply (show Continuous fun y : ℂ × ℝ => y.2 • tangentBasis i by fun_prop)
        ).continuousOn)

/-- The flux field of a field of class one is of class one. -/
theorem contDiffOn_fluxField (ha : ContDiffOn ℝ 1 a {y | 0 < y.2}) (i : Fin 3) :
    ContDiffOn ℝ 1 (fluxField a i) {y | 0 < y.2} := by
  obtain ⟨B, hB⟩ := frobInner_flux_linear i
  let Bc := LinearMap.toContinuousLinearMap ((LinearMap.toContinuousLinearMap :
    ((Fin 3 → Fin 3 → ℂ) →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Fin 3 → Fin 3 → ℂ) →L[ℝ] ℝ).toLinearMap.comp B)
  have hBc : ∀ u, Bc u u = flux u u i := fun u => hB u u
  have hf : ContDiffOn ℝ 1 (fun y => Bc (a y) (a y)) {y | 0 < y.2} :=
    (Bc.contDiff.comp_contDiffOn ha).clm_apply ha
  refine ContDiffOn.div ?_ (contDiff_snd.pow 2).contDiffOn fun y hy =>
    pow_ne_zero 2 (ne_of_gt (show (0 : ℝ) < y.2 from hy))
  exact hf.congr fun y _ => (hBc (a y)).symm

/-- The pairing of the codifferential with the symmetric trace against the kernel is
integrable. -/
theorem integrableOn_kernel_codiff (ha : ContDiffOn ℝ 1 a {y | 0 < y.2}) {o : ℂ × ℝ}
    (ho : 0 < o.2) :
    IntegrableOn (fun y => pairKernel o y *
      frobInner (codiff (a y) (scaledDeriv a y)) (symTrace (a y)) / y.2 ^ 3) {y | 0 < y.2} := by
  refine IntegrableOn.of_forall_sdiff_eq_zero ?_
    (isOpen_lt continuous_const continuous_snd).measurableSet (s := kernelBox o)
    fun y hy => by simp [pairKernel_eq_zero_of_notMem hy.2]
  have hsub := kernelBox_subset ho
  have hs : Continuous fun u : (Fin 3 → ℂ) × (Fin 3 → Fin 3 → ℂ) =>
      frobInner u.1 (symTrace u.2) := by
    unfold frobInner
    simp only [symTrace_apply]
    fun_prop
  have hL : ∀ u, codiffL u = codiff u.1 u.2 := fun u => rfl
  have hc : ContinuousOn (fun y => codiff (a y) (scaledDeriv a y)) (kernelBox o) :=
    (codiffL.continuous.comp_continuousOn ((continuousOn_fieldJet ha).mono hsub)).congr
      fun y _ => (hL (fieldJet a y)).symm
  have h1 : ContinuousOn (fun y => (codiff (a y) (scaledDeriv a y), a y)) (kernelBox o) :=
    hc.prodMk (ha.continuousOn.mono hsub)
  have h2 := Continuous.comp_continuousOn (g := fun u : (Fin 3 → ℂ) × (Fin 3 → Fin 3 → ℂ) =>
    frobInner u.1 (symTrace u.2)) hs h1
  have h3 : ContinuousOn (fun y => pairKernel o y *
      frobInner (codiff (a y) (scaledDeriv a y)) (symTrace (a y))) (kernelBox o) :=
    (contDiff_pairKernel ho).continuous.continuousOn.mul h2
  have h4 : ContinuousOn (fun y : ℂ × ℝ => y.2 ^ 3) (kernelBox o) := by fun_prop
  exact ContinuousOn.integrableOn_compact (isCompact_kernelBox o) (h3.div h4 fun y hy =>
    pow_ne_zero 3 (ne_of_gt (show (0 : ℝ) < y.2 from hsub hy)))

/-- **Positivity against the kernel**: the defect of a closed field is at most the pairing of its
codifferential with its symmetric trace. -/
theorem kernelDefect_le (ha : ContDiffOn ℝ 1 a {y | 0 < y.2})
    (hcl : ∀ y : ℂ × ℝ, 0 < y.2 → IsClosedJet (a y) (scaledDeriv a y)) {o : ℂ × ℝ}
    (ho : 0 < o.2) :
    kernelDefect a o ≤ ∫ y in {y : ℂ × ℝ | 0 < y.2},
      pairKernel o y * frobInner (codiff (a y) (scaledDeriv a y)) (symTrace (a y)) / y.2 ^ 3 := by
  have hU : IsOpen {y : ℂ × ℝ | 0 < y.2} := isOpen_lt continuous_const continuous_snd
  set G : Fin 3 → ℂ × ℝ → ℝ := fun i y => pairKernel o y * fluxField a i y
  have hk := contDiff_pairKernel ho
  have hsub := kernelBox_subset ho
  have hG : ∀ i, ContDiff ℝ 1 (G i) ∧ HasCompactSupport (G i) := fun i => by
    refine contDiff_of_eq_zero (isCompact_kernelBox o) hsub ?_ fun y hy => by
      simp [G, pairKernel_eq_zero_of_notMem hy]
    exact (hk.of_le (by simp)).contDiffOn.mul (contDiffOn_fluxField ha i)
  have hint : ∀ i, IntegrableOn (fun y => fderiv ℝ (G i) y (tangentBasis i)) {y | 0 < y.2} :=
    fun i => ((((hG i).1.continuous_fderiv one_ne_zero).clm_apply continuous_const
      ).integrable_of_hasCompactSupport ((hG i).2.fderiv_apply ℝ _)).integrableOn
  have hzero : ∀ i, ∫ y in {y : ℂ × ℝ | 0 < y.2}, fderiv ℝ (G i) y (tangentBasis i) = 0 := by
    intro i
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_]
    · exact integral_fderiv_eq_zero (hG i).1 (hG i).2 _
    · have hyK : y ∉ kernelBox o := fun h => hy (hsub h)
      rw [fderiv_eq_zero_of_notMem (isCompact_kernelBox o).isClosed
        (fun z hz => by simp [G, pairKernel_eq_zero_of_notMem hz]) hyK]
      simp
  have hpt : ∀ y ∈ {y : ℂ × ℝ | 0 < y.2},
      (pairKernel o y * tripleNormSq (a y) + fluxGrad a (pairKernel o) y) / y.2 ^ 3 ≤
        pairKernel o y * frobInner (codiff (a y) (scaledDeriv a y)) (symTrace (a y)) / y.2 ^ 3 +
          ∑ i, fderiv ℝ (G i) y (tangentBasis i) := by
    intro y hy
    have hy' : (0 : ℝ) < y.2 := hy
    have had := (ha.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
    have hdiv := mul_le_mul_of_nonneg_left (normSq_le_div_flux hy' had (hcl y hy'))
      (pairKernel_nonneg o y)
    have hd : ∀ i, fderiv ℝ (G i) y (tangentBasis i) =
        pairKernel o y * fderiv ℝ (fluxField a i) y (tangentBasis i) +
          flux (a y) (a y) i * fderiv ℝ (pairKernel o) y (y.2 • tangentBasis i) / y.2 ^ 3 := by
      intro i
      have hf : DifferentiableAt ℝ (fluxField a i) y :=
        ((contDiffOn_fluxField ha i).contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
      rw [show G i = fun y => pairKernel o y * fluxField a i y from rfl,
        fderiv_fun_mul ((hk.differentiable (by simp)).differentiableAt) hf]
      simp [fluxField, map_smul]
      field_simp
    simp only [hd, Finset.sum_add_distrib, ← Finset.mul_sum, fluxGrad, ← Finset.sum_div]
    simp only [tripleNormSq, add_div, mul_div_assoc, sub_div, mul_sub] at hdiv ⊢
    linarith
  have hR := integrableOn_kernel_codiff ha ho
  refine (setIntegral_mono_on (integrableOn_kernelDefect ha.continuousOn ho)
    (hR.add (integrable_finsetSum _ fun i _ => hint i)) hU.measurableSet hpt).trans_eq ?_
  rw [integral_add' hR (integrable_finsetSum _ fun i _ => hint i),
    integral_finsetSum _ fun i _ => hint i, Finset.sum_eq_zero fun i _ => hzero i, add_zero]

variable {ρ : ℂ × ℝ → ℝ}

/-- The average of a field of class one is of class one. -/
theorem IsWeight.contDiffOn_averagedField (hρ : IsWeight ρ)
    (ha : ContDiffOn ℝ 1 a {y | 0 < y.2}) : ContDiffOn ℝ 1 (averagedField ρ a) {y | 0 < y.2} := by
  have hU : IsOpen {y : ℂ × ℝ | 0 < y.2} := isOpen_lt continuous_const continuous_snd
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add _).symm,
    contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun y hy => (differentiableAt_averagedField hρ ha hy).differentiableWithinAt, by simp,
    contDiffOn_zero.2 ?_⟩
  have hc : ContinuousOn (fun y => ∫ b, ρ b • (b.2 • fderiv ℝ a (affineMove b y)))
      {y : ℂ × ℝ | 0 < y.2} := by
    refine continuousOn_integral_of_compact_support hρ.hasCompactSupport ?_
      fun y b _ hb => by
        rw [image_eq_zero_of_notMem_tsupport hb]
        exact ContinuousLinearMap.ext fun v => by simp
    rintro ⟨y, b⟩ ⟨hy, -⟩
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hb : b ∈ tsupport ρ
    · have h1 : ContinuousAt (fun u : (ℂ × ℝ) × (ℂ × ℝ) => fderiv ℝ a (affineMove u.2 u.1))
          (y, b) :=
        ((ha.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt
          (hU.mem_nhds (affineMove_pos (hρ.tsupport_subset hb) hy))).comp
          (f := fun u : (ℂ × ℝ) × (ℂ × ℝ) => affineMove u.2 u.1)
          (continuous_affineMove.comp continuous_swap).continuousAt
      exact (hρ.contDiff.continuous.continuousAt.comp continuousAt_snd).smul
        ((continuousAt_snd.comp continuousAt_snd).smul h1)
    · refine (continuousAt_const (y := (0 : ℂ × ℝ →L[ℝ] Fin 3 → Fin 3 → ℂ))).congr ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds
        ((isClosed_tsupport ρ).isOpen_compl.mem_nhds hb)] with u hu
      show (0 : ℂ × ℝ →L[ℝ] Fin 3 → Fin 3 → ℂ) = ρ u.2 • (u.2.2 • fderiv ℝ a (affineMove u.2 u.1))
      rw [image_eq_zero_of_notMem_tsupport hu]
      exact ContinuousLinearMap.ext fun v => by simp
  exact hc.congr fun y hy => (hρ.hasFDerivAt_average ha hy).fderiv

end SpineCalculus.InfinitesimalRigidity

end

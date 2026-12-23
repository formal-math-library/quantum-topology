/-
The kernel defect along a minimising sequence.
-/
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Minimising

/-!
# The defect against the kernel along a minimising sequence

Averages of the framed differentials of a minimising sequence are closed fields whose
codifferential tends to zero, and they are near the differentials in square mean.  So positivity
against the kernel holds in the limit at every centre.

## Main results

* `SpineCalculus.InfinitesimalRigidity.IsMinimising.eventually_kernelDefect_le`
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal MatrixGroups

namespace SpineCalculus.InfinitesimalRigidity

open Hyperbolic Hyperbolic.UpperHalfSpace

/-- The kernel is at most one. -/
theorem pairKernel_le_one (o y : ℂ × ℝ) : pairKernel o y ≤ 1 := by
  unfold pairKernel
  split_ifs
  exacts [kernelBump.le_one, zero_le_one]

/-- The squared norm of a triple is Lipschitz on bounded sets. -/
theorem exists_abs_tripleNormSq_sub_le : ∃ C, 0 ≤ C ∧ ∀ a b,
    |tripleNormSq a - tripleNormSq b| ≤ C * ‖a - b‖ * (‖a‖ + ‖b‖) := by
  let B : (Fin 3 → Fin 3 → ℂ) →ₗ[ℝ] (Fin 3 → Fin 3 → ℂ) →ₗ[ℝ] ℝ :=
    ∑ j, frobInnerL.compl₁₂ (LinearMap.proj j) (LinearMap.proj j)
  have hB : ∀ a, B a a = tripleNormSq a := fun a => by
    simp only [B, LinearMap.sum_apply, LinearMap.compl₁₂_apply, LinearMap.proj_apply]
    rfl
  obtain ⟨C, hC0, hC⟩ := exists_bilin_bound B
  refine ⟨C, hC0, fun a b => ?_⟩
  have : tripleNormSq a - tripleNormSq b = B (a - b) a + B b (a - b) := by
    rw [← hB, ← hB, map_sub, map_sub, LinearMap.sub_apply]; ring
  rw [this]
  calc _ ≤ C * ‖a - b‖ * ‖a‖ + C * ‖b‖ * ‖a - b‖ :=
        (abs_add_le _ _).trans (add_le_add (hC _ _) (hC _ _))
    _ = _ := by ring

/-- The symmetric trace is bounded. -/
theorem exists_norm_symTrace_le : ∃ C, 0 ≤ C ∧ ∀ a, ‖symTrace a‖ ≤ C * ‖a‖ := by
  let S : (Fin 3 → Fin 3 → ℂ) →ₗ[ℝ] (Fin 3 → ℂ) :=
    ∑ j, (symActL (tangentBasis j)).comp (LinearMap.proj j)
  refine ⟨‖LinearMap.toContinuousLinearMap S‖, norm_nonneg _, fun a => ?_⟩
  have := (LinearMap.toContinuousLinearMap S).le_opNorm a
  simpa [S, symTrace, symActL] using this

/-- The integrands of the defect of two triples at a point differ by little when the triples are
near, the bound being split by a free parameter. -/
theorem exists_abs_defect_sub_le : ∃ C, 0 ≤ C ∧ ∀ o y : ℂ × ℝ, 0 < o.2 → 0 < y.2 →
    ∀ a b : Fin 3 → Fin 3 → ℂ, ∀ l : ℝ, 0 < l →
      |pairKernel o y * (tripleNormSq a - tripleNormSq b) + ∑ i, (flux a a i - flux b b i) *
          fderiv ℝ (pairKernel o) y (y.2 • tangentBasis i)| ≤
        C * (l * ‖a - b‖ ^ 2 + (‖a‖ ^ 2 + ‖b‖ ^ 2) / l) := by
  obtain ⟨D, hD⟩ := exists_bound_fderiv_pairKernel
  obtain ⟨N, hN0, hN⟩ := exists_abs_tripleNormSq_sub_le
  obtain ⟨Q, hQ0, hQ⟩ := exists_abs_flux_sub_le
  refine ⟨N + 3 * Q * |D|, by positivity, fun o y ho hy a b l hl => ?_⟩
  have h1 : |pairKernel o y * (tripleNormSq a - tripleNormSq b)| ≤
      N * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
    rw [abs_mul, abs_of_nonneg (pairKernel_nonneg o y), ← mul_assoc]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pairKernel_le_one o y)).trans (hN a b)
  have h2 : |∑ i, (flux a a i - flux b b i) * fderiv ℝ (pairKernel o) y (y.2 • tangentBasis i)| ≤
      3 * Q * |D| * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans_eq
      (b := ∑ _i : Fin 3, Q * ‖a - b‖ * (‖a‖ + ‖b‖) * |D|) (by simp; ring))
    rw [abs_mul]
    exact mul_le_mul (hQ a b i).1 ((hD o y ho hy i).trans (le_abs_self _)) (abs_nonneg _)
      (by positivity)
  have hsplit : ‖a - b‖ * (‖a‖ + ‖b‖) ≤ l * ‖a - b‖ ^ 2 + (‖a‖ ^ 2 + ‖b‖ ^ 2) / l := by
    rw [← mul_le_mul_iff_right₀ hl, mul_add l (l * _), mul_div_cancel₀ _ hl.ne']
    nlinarith [sq_nonneg (2 * l * ‖a - b‖ - (‖a‖ + ‖b‖)), sq_nonneg (‖a‖ - ‖b‖)]
  calc _ ≤ (N + 3 * Q * |D|) * (‖a - b‖ * (‖a‖ + ‖b‖)) :=
        (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    _ ≤ _ := mul_le_mul_of_nonneg_left hsplit (by positivity)

/-- The defects of two fields differ by little when the fields are near in square mean, the bound
being split by a free parameter. -/
theorem exists_abs_kernelDefect_sub_le {o : ℂ × ℝ} (ho : 0 < o.2) :
    ∃ C, 0 ≤ C ∧ ∀ a b : ℂ × ℝ → Fin 3 → Fin 3 → ℂ, ContinuousOn a {y | 0 < y.2} →
      ContinuousOn b {y | 0 < y.2} → ∀ l : ℝ, 0 < l →
        |kernelDefect a o - kernelDefect b o| ≤
          C * (l * (∫ y in kernelBox o, ‖a y - b y‖ ^ 2) +
            ((∫ y in kernelBox o, ‖a y‖ ^ 2) + ∫ y in kernelBox o, ‖b y‖ ^ 2) / l) := by
  obtain ⟨P, hP0, hP⟩ := exists_abs_defect_sub_le
  have hK := isCompact_kernelBox o
  have hKU := kernelBox_subset ho
  obtain ⟨T, hT⟩ := hK.exists_bound_of_continuousOn (f := fun y : ℂ × ℝ => 1 / y.2 ^ 3)
    (continuousOn_const.div (by fun_prop) fun y hy =>
      pow_ne_zero 3 (ne_of_gt (show (0 : ℝ) < y.2 from hKU hy)))
  refine ⟨P * |T|, by positivity, fun a b ha hb l hl => ?_⟩
  have ia := integrableOn_kernelDefect ha ho
  have ib := integrableOn_kernelDefect hb ho
  have i1 : IntegrableOn (fun y => ‖a y - b y‖ ^ 2) (kernelBox o) :=
    (((ha.mono hKU).sub (hb.mono hKU)).norm.pow 2).integrableOn_compact hK
  have i2 : IntegrableOn (fun y => ‖a y‖ ^ 2) (kernelBox o) :=
    ((ha.mono hKU).norm.pow 2).integrableOn_compact hK
  have i3 : IntegrableOn (fun y => ‖b y‖ ^ 2) (kernelBox o) :=
    ((hb.mono hKU).norm.pow 2).integrableOn_compact hK
  have i23 : IntegrableOn (fun y => ‖a y‖ ^ 2 + ‖b y‖ ^ 2) (kernelBox o) := i2.add i3
  have i : IntegrableOn (fun y => P * |T| *
      (l * ‖a y - b y‖ ^ 2 + (‖a y‖ ^ 2 + ‖b y‖ ^ 2) / l)) (kernelBox o) :=
    ((i1.const_mul l).add (i23.div_const l)).const_mul _
  set g : (ℂ × ℝ → Fin 3 → Fin 3 → ℂ) → ℂ × ℝ → ℝ := fun a y =>
    (pairKernel o y * tripleNormSq (a y) + fluxGrad a (pairKernel o) y) / y.2 ^ 3
  have hzero : ∀ a, ∀ y ∈ {y : ℂ × ℝ | 0 < y.2} \ kernelBox o, g a y = 0 := fun a y hy => by
    simp [g, pairKernel_eq_zero_of_notMem hy.2, fluxGrad, fderiv_pairKernel_eq_zero hy.2]
  rw [kernelDefect, kernelDefect, ← integral_sub ia ib,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (isOpen_lt continuous_const continuous_snd).measurableSet hKU
      fun y hy => show g a y - g b y = 0 by rw [hzero a y hy, hzero b y hy, sub_zero],
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le i ?_).trans_eq ?_
  · refine (ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun y hy => ?_)
    have hy0 : (0 : ℝ) < y.2 := hKU hy
    have hpt : |pairKernel o y * tripleNormSq (a y) + fluxGrad a (pairKernel o) y -
        (pairKernel o y * tripleNormSq (b y) + fluxGrad b (pairKernel o) y)| ≤
          P * (l * ‖a y - b y‖ ^ 2 + (‖a y‖ ^ 2 + ‖b y‖ ^ 2) / l) := by
      refine (le_of_eq (congrArg _ ?_)).trans (hP o y ho hy0 (a y) (b y) l hl)
      simp only [fluxGrad, sub_mul, Finset.sum_sub_distrib]
      ring
    rw [Real.norm_eq_abs, ← sub_div, div_eq_mul_one_div, abs_mul]
    calc _ ≤ P * (l * ‖a y - b y‖ ^ 2 + (‖a y‖ ^ 2 + ‖b y‖ ^ 2) / l) * |T| :=
          mul_le_mul hpt
            ((hT y hy).trans (le_abs_self _)) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [integral_const_mul, integral_add (i1.const_mul l) (i23.div_const l), integral_const_mul,
      integral_div, integral_add i2 i3]

/-- Averages are additive, compared on the half-space. -/
theorem averagedField_sub {ρ : ℂ × ℝ → ℝ} (hρ : IsWeight ρ)
    {a b d : ℂ × ℝ → Fin 3 → Fin 3 → ℂ} (ha : ContinuousOn a {y | 0 < y.2})
    (hb : ContinuousOn b {y | 0 < y.2}) (hd : ∀ y : ℂ × ℝ, 0 < y.2 → d y = a y - b y)
    {y : ℂ × ℝ} (hy : 0 < y.2) :
    averagedField ρ d y = averagedField ρ a y - averagedField ρ b y := by
  simp only [averagedField]
  rw [← integral_sub (hρ.integrable_smul_comp ha hy) (hρ.integrable_smul_comp hb hy)]
  refine integral_congr_ae (Eventually.of_forall fun b' => ?_)
  by_cases hb' : b' ∈ tsupport ρ
  · show ρ b' • d (affineMove b' y) = _
    rw [hd _ (affineMove_pos (hρ.tsupport_subset hb') hy), smul_sub]
  · simp [image_eq_zero_of_notMem_tsupport hb']

namespace IsMinimising

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {F : Set UpperHalfSpace}
  {L : Γ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} {c : Γ → Fin 3 → ℂ}
  {u : ℕ → ℂ × ℝ → Fin 3 → ℂ} (hu : IsMinimising F L c u) (hL : IsLift L) (h : IsUnfolding Γ F)
include hu hL h

/-- Against the kernel, the codifferential of an average tends to zero with its pairing. -/
theorem tendsto_integral_kernel_codiff {ρ : ℂ × ℝ → ℝ} (hρ : IsWeight ρ)
    (hsupp : tsupport ρ ⊆ moveBall) {o : ℂ × ℝ} (ho : 0 < o.2) :
    Tendsto (fun n => ∫ y in {y : ℂ × ℝ | 0 < y.2}, pairKernel o y *
      frobInner (codiff (averagedField ρ (frameField (u n)) y)
          (scaledDeriv (averagedField ρ (frameField (u n))) y))
        (symTrace (averagedField ρ (frameField (u n)) y)) / y.2 ^ 3) atTop (𝓝 0) := by
  set b : ℕ → ℂ × ℝ → Fin 3 → Fin 3 → ℂ := fun n => averagedField ρ (frameField (u n))
  have hK := isCompact_kernelBox o
  have hKU := kernelBox_subset ho
  have hK' := isCompact_enlarge hK
  have hK'U := enlarge_subset hKU
  obtain ⟨C, hC0, hC⟩ := exists_averaged_bounds hρ hsupp hK hKU
  obtain ⟨S, hS0, hS⟩ := exists_norm_symTrace_le
  obtain ⟨Q, hQ0, hQ⟩ := exists_abs_frobInner_le
  obtain ⟨G, hG0, hG⟩ := exists_setIntegral_norm_sq_frameField_le hL h hK' hK'U
  obtain ⟨T, hT⟩ := hK.exists_bound_of_continuousOn (f := fun y : ℂ × ℝ => 1 / y.2 ^ 3)
    (continuousOn_const.div (by fun_prop) fun y hy =>
      pow_ne_zero 3 (ne_of_gt (show (0 : ℝ) < y.2 from hKU hy)))
  set I : ℝ := (∫ _ in enlarge (kernelBox o), (1 : ℝ)) + G * ((energy F (u 0)).toReal + 1)
  have hI0 : 0 ≤ I := add_nonneg (integral_nonneg fun _ => zero_le_one) (by positivity)
  have hI : ∀ n, ∫ x in enlarge (kernelBox o), ‖frameField (u n) x‖ ≤ I := by
    intro n
    have hc := ((contDiffOn_frameField (hu.isEquivariant n).contDiffOn).continuousOn.mono hK'U).norm
    have h2 : IntegrableOn (fun x => ‖frameField (u n) x‖ ^ 2) (enlarge (kernelBox o)) :=
      (hc.pow 2).integrableOn_compact hK'
    have h1 : IntegrableOn (fun _ : ℂ × ℝ => (1 : ℝ)) (enlarge (kernelBox o)) :=
      continuousOn_const.integrableOn_compact hK'
    refine (setIntegral_mono_on (hc.integrableOn_compact hK') (h1.add h2) hK'.measurableSet
      fun x _ => ?_).trans ?_
    · show ‖_‖ ≤ 1 + ‖_‖ ^ 2
      nlinarith [sq_nonneg (‖frameField (u n) x‖ - 1), norm_nonneg (frameField (u n) x)]
    · rw [integral_add' h1 h2]
      exact add_le_add le_rfl ((hG c (u n) (hu.isEquivariant n) (hu.energy_ne_top n)).trans
        (mul_le_mul_of_nonneg_left (hu.energy_le_succ n) hG0))
  have hbd : ∀ n, ∀ y ∈ kernelBox o, ‖symTrace (b n y)‖ ≤ S * (C * I) := fun n y hy =>
    (hS _).trans (mul_le_mul_of_nonneg_left (((hC _ (contDiffOn_frameField
      (hu.isEquivariant n).contDiffOn) y hy).1).trans (mul_le_mul_of_nonneg_left (hI n) hC0)) hS0)
  refine Tendsto.congr (fun n => (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (isOpen_lt continuous_const continuous_snd).measurableSet hKU fun y hy => by
      simp [pairKernel_eq_zero_of_notMem hy.2]).symm) ?_
  rw [← integral_zero (ℂ × ℝ) ℝ (μ := volume.restrict (kernelBox o))]
  refine tendsto_integral_of_dominated_convergence
    (fun _ => C * (S * (C * I)) * I * |T|) (fun n => ?_) ?_ (fun n => ?_) ?_
  · exact ((integrableOn_kernel_codiff (hρ.contDiffOn_averagedField
      (contDiffOn_frameField (hu.isEquivariant n).contDiffOn)) ho).mono_set
        hKU).aestronglyMeasurable
  · exact continuousOn_const.integrableOn_compact hK
  · refine (ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun y hy => ?_)
    have hfr : |frobInner (codiff (b n y) (scaledDeriv (b n) y)) (symTrace (b n y))| ≤
        C * (S * (C * I)) * I := by
      refine ((hC _ (contDiffOn_frameField (hu.isEquivariant n).contDiffOn) y hy).2 _).trans ?_
      refine mul_le_mul (mul_le_mul_of_nonneg_left (hbd n y hy) hC0) (hI n)
        (integral_nonneg fun _ => norm_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, div_eq_mul_one_div, abs_mul, abs_mul,
      abs_of_nonneg (pairKernel_nonneg o y)]
    exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) (pairKernel_le_one o y)).trans hfr)
      ((hT y hy).trans (le_abs_self _)) (abs_nonneg _) (by positivity)
  · refine (ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun y hy => ?_)
    have hc := hu.tendsto_codiff_averagedField hL h hρ (hKU hy)
    refine squeeze_zero_norm (a := fun n =>
      Q * ‖codiff (b n y) (scaledDeriv (b n) y)‖ * (S * (C * I)) * |T|) (fun n => ?_) ?_
    · rw [Real.norm_eq_abs, div_eq_mul_one_div, abs_mul, abs_mul,
        abs_of_nonneg (pairKernel_nonneg o y)]
      exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) (pairKernel_le_one o y)).trans
        ((hQ _ _).trans (mul_le_mul_of_nonneg_left (hbd n y hy) (by positivity))))
        ((hT y hy).trans (le_abs_self _)) (abs_nonneg _) (by positivity)
    · simpa using ((hc.norm.const_mul Q).mul_const (S * (C * I))).mul_const |T|

/-- **Positivity in the limit**: the defect against the kernel is eventually at most any positive
number. -/
theorem eventually_kernelDefect_le {o : ℂ × ℝ} (ho : 0 < o.2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, kernelDefect (frameField (u n)) o ≤ ε := by
  set a : ℕ → ℂ × ℝ → Fin 3 → Fin 3 → ℂ := fun n => frameField (u n)
  have ha : ∀ n, ContDiffOn ℝ 1 (a n) {y | 0 < y.2} := fun n =>
    contDiffOn_frameField (hu.isEquivariant n).contDiffOn
  have hK := isCompact_kernelBox o
  have hKU := kernelBox_subset ho
  have hK' := isCompact_enlarge hK
  have hK'U := enlarge_subset hKU
  obtain ⟨C, hC0, hC⟩ := exists_abs_kernelDefect_sub_le ho
  obtain ⟨G, hG0, hG⟩ := exists_setIntegral_norm_sq_frameField_le hL h hK hKU
  obtain ⟨G', hG'0, hG'⟩ := exists_setIntegral_norm_sq_frameField_le hL h hK' hK'U
  set M : ℝ := (energy F (u 0)).toReal + 1
  set A : ℝ := G + 8 * G'
  set V : ℝ := ∫ _ in kernelBox o, (1 : ℝ)
  have hM0 : 0 ≤ M := by positivity
  have hA0 : 0 ≤ A := by positivity
  have hV0 : 0 ≤ V := integral_nonneg fun _ => zero_le_one
  -- the free parameter, the index of comparison and the accuracy of the average
  set l : ℝ := (4 * C * A * M + 1) / ε
  have hl : 0 < l := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (48 * C * l * A / ε)
  set η : ℝ := min 1 (ε / (24 * C * l * V + 1))
  have hη : 0 < η := lt_min one_pos (by positivity)
  obtain ⟨ρ, hρ, hsupp, happrox⟩ := exists_weight_approximating hK hKU (ha m).continuousOn hη
  set b : ℕ → ℂ × ℝ → Fin 3 → Fin 3 → ℂ := fun n => averagedField ρ (a n)
  have hb : ∀ n, ContDiffOn ℝ 1 (b n) {y | 0 < y.2} := fun n =>
    hρ.contDiffOn_averagedField (ha n)
  obtain ⟨N, hN⟩ := exists_nat_gt (48 * C * l * A / ε)
  filter_upwards [(hu.tendsto_integral_kernel_codiff hL h hρ hsupp ho).eventually
    (gt_mem_nhds (show (0 : ℝ) < ε / 8 by positivity)), eventually_ge_atTop N] with n hn hnN
  have hcod : kernelDefect (b n) o ≤ ε / 8 :=
    (kernelDefect_le (hb n) (fun y hy => isClosedJet_averagedField hρ (ha n)
      (fun x hx => isClosedJet_frameField hx ((hu.isEquivariant n).contDiffAt hx)) hy) ho).trans
      hn.le
  have hY : (∫ y in kernelBox o, ‖a n y‖ ^ 2) + (∫ y in kernelBox o, ‖b n y‖ ^ 2) ≤ A * M := by
    refine le_trans (add_le_add (hG c (u n) (hu.isEquivariant n) (hu.energy_ne_top n))
      ((setIntegral_norm_sq_averagedField_le hρ hsupp hK hKU (ha n)).trans
        (mul_le_mul_of_nonneg_left (hG' c (u n) (hu.isEquivariant n) (hu.energy_ne_top n))
          (by norm_num)))) ?_
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_left (hu.energy_le_succ n) hA0
  have hX : (∫ y in kernelBox o, ‖a n y - b n y‖ ^ 2) ≤
      3 * (A * (2 / (n + 1) + 2 / (m + 1)) + η * V) := by
    set w := u n + (-1 : ℝ) • u m
    obtain ⟨hwE, hwle⟩ := hu.energy_sub_le n m
    have hw := (hu.isEquivariant n).add_smul (hu.isEquivariant m) (-1)
    set d := frameField w
    have hd : ∀ y : ℂ × ℝ, 0 < y.2 → d y = a n y - a m y := fun y hy => by
      show frameField (u n + (-1 : ℝ) • u m) y = _
      rw [frameField_add_smul ((hu.isEquivariant n).differentiableAt hy)
        ((hu.isEquivariant m).differentiableAt hy), neg_one_smul, ← sub_eq_add_neg]
    have hdC : ContDiffOn ℝ 1 d {y | 0 < y.2} := contDiffOn_frameField hw.contDiffOn
    have hdb := hρ.contDiffOn_averagedField hdC
    have j1 : IntegrableOn (fun y => ‖d y‖ ^ 2) (kernelBox o) :=
      ((hdC.continuousOn.mono hKU).norm.pow 2).integrableOn_compact hK
    have j2 : IntegrableOn (fun y => ‖averagedField ρ d y‖ ^ 2) (kernelBox o) :=
      ((hdb.continuousOn.mono hKU).norm.pow 2).integrableOn_compact hK
    have j3 : IntegrableOn (fun _ : ℂ × ℝ => η * (1 : ℝ)) (kernelBox o) :=
      continuousOn_const.integrableOn_compact hK
    have j12 : IntegrableOn (fun y => ‖d y‖ ^ 2 + ‖averagedField ρ d y‖ ^ 2) (kernelBox o) :=
      j1.add j2
    refine (setIntegral_mono_on ((((ha n).continuousOn.mono hKU).sub
      ((hb n).continuousOn.mono hKU)).norm.pow 2 |>.integrableOn_compact hK)
      ((j12.add j3).const_mul 3) hK.measurableSet fun y hy => ?_).trans ?_
    · show ‖a n y - b n y‖ ^ 2 ≤ 3 * (‖d y‖ ^ 2 + ‖averagedField ρ d y‖ ^ 2 + η * 1)
      have hsub : averagedField ρ d y = b n y - b m y :=
        averagedField_sub hρ (ha n).continuousOn (ha m).continuousOn hd (hKU hy)
      have heq : a n y - b n y = d y + -averagedField ρ d y + (a m y - b m y) := by
        rw [hd y (hKU hy), hsub]; abel
      have h3 := norm_add₃_le (a := d y) (b := -averagedField ρ d y) (c := a m y - b m y)
      rw [← heq, norm_neg] at h3
      have hη1 : ‖a m y - b m y‖ ^ 2 ≤ η := by
        have : ‖a m y - b m y‖ ≤ η := by rw [norm_sub_rev]; exact happrox y hy
        calc ‖a m y - b m y‖ ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
          _ ≤ η := by nlinarith [min_le_left (1 : ℝ) (ε / (24 * C * l * V + 1))]
      nlinarith [norm_nonneg (a n y - b n y), sq_nonneg (‖d y‖ - ‖averagedField ρ d y‖),
        sq_nonneg (‖d y‖ - ‖a m y - b m y‖), sq_nonneg (‖averagedField ρ d y‖ - ‖a m y - b m y‖)]
    · rw [integral_const_mul, integral_add' j12 j3, integral_add j1 j2, integral_const_mul]
      refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by norm_num)
      refine le_trans (add_le_add (hG _ w hw hwE)
        ((setIntegral_norm_sq_averagedField_le hρ hsupp hK hKU hdC).trans
          (mul_le_mul_of_nonneg_left (hG' _ w hw hwE) (by norm_num)))) ?_
      rw [← mul_assoc, ← add_mul]
      exact mul_le_mul_of_nonneg_left hwle hA0
  have hdiff := (abs_le.1 (hC (a n) (b n) (ha n).continuousOn (hb n).continuousOn l hl)).2
  have e1 : C * (A * M) / l ≤ ε / 4 := by
    rw [div_le_iff₀ hl]
    calc C * (A * M) ≤ (4 * C * A * M + 1) / 4 := by linarith
      _ = ε / 4 * l := by simp only [l]; field_simp
  have e2 : ∀ k : ℕ, 48 * C * l * A / ε < k → C * l * (3 * (A * (2 / (k + 1)))) ≤ ε / 8 := by
    intro k hk
    rw [div_lt_iff₀ hε] at hk
    rw [show C * l * (3 * (A * (2 / ((k : ℝ) + 1)))) = 6 * C * l * A / (k + 1) by ring,
      div_le_iff₀ (by positivity)]
    nlinarith
  have e3 : C * l * (3 * (η * V)) ≤ ε / 8 := by
    have : η * (24 * C * l * V + 1) ≤ ε := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    nlinarith
  have hX' := mul_le_mul_of_nonneg_left hX (mul_nonneg hC0 hl.le)
  have hY' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hY hC0) hl.le
  have f1 := e2 n (lt_of_lt_of_le hN (by exact_mod_cast hnN))
  have f2 := e2 m hm
  have : kernelDefect (a n) o - kernelDefect (b n) o ≤
      C * l * (∫ y in kernelBox o, ‖a n y - b n y‖ ^ 2) +
        C * ((∫ y in kernelBox o, ‖a n y‖ ^ 2) + ∫ y in kernelBox o, ‖b n y‖ ^ 2) / l :=
    hdiff.trans_eq (by ring)
  linarith

end IsMinimising

end SpineCalculus.InfinitesimalRigidity

end

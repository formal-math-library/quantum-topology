/-
The Sobolev inequality on the pieces of a periodic neck.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Group.Pointwise
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Fourth powers on a periodic neck

A function on three-space with periods the first two coordinate vectors lives on a neck
`T² × ℝ`.  Its fourth power over a piece of length one is bounded by the square of the integral of
the squares of the function and its derivative over that piece and its two neighbours, with a
constant which does not depend on the piece.

## Main definitions

* `SeibergWitten.Cylinder.neckBox a b`: one period over `[a, b]`.

## Main results

* `SeibergWitten.Cylinder.exists_setIntegral_norm_pow_four_le`: the inequality.
-/

open MeasureTheory Set Metric Module
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace SeibergWitten.Cylinder

/-- One period of a neck over the interval `[a, b]` of the third coordinate. -/
def neckBox (a b : ℝ) : Set (Fin 3 → ℝ) := Icc ![0, 0, a] ![1, 1, b]

/-- The points of a period over an interval. -/
theorem mem_neckBox {a b : ℝ} {y : Fin 3 → ℝ} :
    y ∈ neckBox a b ↔ y 0 ∈ Icc 0 1 ∧ y 1 ∈ Icc 0 1 ∧ y 2 ∈ Icc a b := by
  simp only [neckBox, mem_Icc, Pi.le_def, Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.forall_iff, and_true]
  simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  tauto

/-- Integrals over periods are carried along the neck. -/
theorem setIntegral_neckBox_comp_add (g : (Fin 3 → ℝ) → ℝ) (p q t : ℝ) :
    ∫ y in neckBox p q, g (y + Pi.single 2 t) = ∫ y in neckBox (p + t) (q + t), g y := by
  have h : (fun y => y + Pi.single 2 t) '' neckBox p q = neckBox (p + t) (q + t) := by
    have h0 : ∀ r s : ℝ, (![s, s, r] : Fin 3 → ℝ) + Pi.single 2 t = ![s, s, r + t] := fun r s => by
      funext i
      fin_cases i <;> simp
    rw [neckBox, image_add_const_Icc, h0, h0, neckBox]
  rw [← h, (measurePreserving_add_right volume _).setIntegral_image_emb
    (measurableEmbedding_addRight _)]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The integral of a nonnegative periodic function over three periods in each direction of the
torus is at most nine times that over one period. -/
theorem setIntegral_periods_le {g : (Fin 3 → ℝ) → ℝ} (hg : Continuous g) (h0 : ∀ y, 0 ≤ g y)
    (hper : ∀ i : Fin 3, i ≠ 2 → ∀ y, g (y + Pi.single i 1) = g y) (t : ℝ) :
    ∫ y in Icc ![-1, -1, t - 1] ![2, 2, t + 2], g y ≤
      9 * ∫ y in neckBox (t - 1) (t + 2), g y := by
  let v : Fin 3 × Fin 3 → Fin 3 → ℝ := fun p => ![(p.1 : ℝ) - 1, (p.2 : ℝ) - 1, 0]
  have hint : ∀ a b : Fin 3 → ℝ, IntegrableOn g (Icc a b) := fun a b =>
    hg.continuousOn.integrableOn_compact isCompact_Icc
  have hz : ∀ (i : Fin 3), i ≠ 2 → ∀ (j : Fin 3) y,
      g (y + ((j : ℝ) - 1) • Pi.single i 1) = g y := fun i hi j y => by
    fin_cases j
    · have h := hper i hi (y - Pi.single i 1)
      simp only [sub_add_cancel] at h
      simpa [sub_eq_add_neg] using h.symm
    · simp
    · simpa [show (2 : ℝ) - 1 = 1 by norm_num] using hper i hi y
  have hv : ∀ p y, g (y + v p) = g y := fun p y => by
    have hvp : v p = ((p.1 : ℝ) - 1) • Pi.single 0 1 + ((p.2 : ℝ) - 1) • Pi.single 1 1 := by
      funext i
      fin_cases i <;> simp [v]
    rw [hvp, ← add_assoc, hz 1 (by decide), hz 0 (by decide)]
  let S : Fin 3 × Fin 3 → Set (Fin 3 → ℝ) := fun p =>
    (fun y => y + v p) '' neckBox (t - 1) (t + 2)
  have hcover : Icc ![-1, -1, t - 1] ![2, 2, t + 2] ⊆ ⋃ p, S p := by
    intro y hy
    have h1 : ∀ s : ℝ, s ∈ Icc (-1) 2 → ∃ j : Fin 3, s - ((j : ℝ) - 1) ∈ Icc (0 : ℝ) 1 := by
      intro s hs
      rcases le_or_gt s 0 with h | h
      · exact ⟨0, by simp; constructor <;> linarith [hs.1]⟩
      rcases le_or_gt s 1 with h' | h'
      · exact ⟨1, by simp; constructor <;> linarith⟩
      · exact ⟨2, by norm_num; constructor <;> linarith [hs.2]⟩
    simp only [mem_Icc, Pi.le_def, Fin.forall_fin_succ] at hy
    obtain ⟨i, hi⟩ := h1 (y 0) ⟨by simpa using hy.1.1, by simpa using hy.2.1⟩
    obtain ⟨j, hj⟩ := h1 (y 1) ⟨by simpa using hy.1.2.1, by simpa using hy.2.2.1⟩
    refine mem_iUnion.2 ⟨(i, j), y - v (i, j), mem_neckBox.2 ⟨?_, ?_, ?_⟩, sub_add_cancel _ _⟩
    · simpa [v] using hi
    · simpa [v] using hj
    · simpa [v] using And.intro hy.1.2.2 hy.2.2.2
  have hS : ∀ p, ∫ y in S p, g y = ∫ y in neckBox (t - 1) (t + 2), g y := fun p => by
    rw [(measurePreserving_add_right volume (v p)).setIntegral_image_emb
      (measurableEmbedding_addRight (v p))]
    simp only [hv]
  have hSi : ∀ p, IntegrableOn g (S p) := fun p =>
    hg.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := ![0, 0, t - 1]) (b := ![1, 1, t + 2])).image (by fun_prop))
  refine (setIntegral_mono_set (integrableOn_finite_iUnion.2 hSi) (ae_of_all _ h0)
    hcover.eventuallyLE).trans ?_
  calc ∫ y in ⋃ p, S p, g y ≤ ∑ p, ∫ y in S p, g y := by
        have hle : ∀ y, (⋃ p, S p).indicator g y ≤ ∑ p, (S p).indicator g y := fun y => by
          by_cases hy : y ∈ ⋃ p, S p
          · obtain ⟨p, hp⟩ := mem_iUnion.1 hy
            rw [indicator_of_mem hy, ← indicator_of_mem hp g]
            exact Finset.single_le_sum (f := fun q => (S q).indicator g y)
              (fun q _ => indicator_nonneg (fun z _ => h0 z) y) (Finset.mem_univ p)
          · rw [indicator_of_notMem hy]
            exact Finset.sum_nonneg fun q _ => indicator_nonneg (fun z _ => h0 z) y
        have hm : ∀ p, MeasurableSet (S p) := fun p =>
          ((isCompact_Icc (a := ![0, 0, t - 1]) (b := ![1, 1, t + 2])).image
            (by fun_prop)).isClosed.measurableSet
        rw [← integral_indicator (MeasurableSet.iUnion hm),
          Finset.sum_congr rfl fun p _ => (integral_indicator (hm p)).symm,
          ← integral_finsetSum _ fun p _ => (integrable_indicator_iff (hm p)).2 (hSi p)]
        exact integral_mono
          ((integrable_indicator_iff (MeasurableSet.iUnion hm)).2
            (integrableOn_finite_iUnion.2 hSi))
          (integrable_finsetSum _ fun p _ => (integrable_indicator_iff (hm p)).2 (hSi p)) hle
    _ = _ := by simp [hS]

/-- A positive power of a continuous function with compact support, as an integral. -/
private theorem eLpNorm_toReal_pow {F : Type*} [NormedAddCommGroup F] {f : (Fin 3 → ℝ) → F}
    (hf : Continuous f) (hs : HasCompactSupport f) {q : ℕ} (hq : q ≠ 0) :
    (eLpNorm f (q : ℝ≥0∞) volume).toReal ^ q = ∫ x, ‖f x‖ ^ q := by
  have hm : MemLp f (q : ℝ≥0∞) volume := hf.memLp_of_hasCompactSupport hs
  rw [hm.eLpNorm_eq_integral_rpow_norm (by exact_mod_cast hq) (ENNReal.natCast_ne_top q),
    ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul
      (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _)]
  simp only [ENNReal.toReal_natCast]
  rw [inv_mul_cancel₀ (by exact_mod_cast hq), Real.rpow_one]
  simp only [Real.rpow_natCast]

/-- The fourth power of a function with support in a bounded set through its derivative. -/
private theorem integral_norm_pow_four_le [FiniteDimensional ℝ W] {f : (Fin 3 → ℝ) → W}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) {K : Set (Fin 3 → ℝ)}
    (hfs : Function.support f ⊆ K) (hb : Bornology.IsBounded K) :
    ∫ y, ‖f y‖ ^ 4 ≤ ((eLpNormLESNormFDerivOfLeConst W (volume : Measure (Fin 3 → ℝ)) K 2 4 :
      ℝ≥0) : ℝ) ^ 4 * (∫ y, ‖fderiv ℝ f y‖ ^ 2) ^ 2 := by
  have hdc := hfc.fderiv ℝ
  have h := eLpNorm_le_eLpNorm_fderiv_of_le (μ := (volume : Measure (Fin 3 → ℝ))) hf hfs
    (p := 2) (q := 4) (by norm_num) (by simp; norm_num) (by simp; norm_num) hb
  have hd2 : MemLp (fderiv ℝ f) ((2 : ℝ≥0) : ℝ≥0∞) volume :=
    (hf.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport hdc
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hd2.eLpNorm_ne_top) h
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at h'
  have h'' := pow_le_pow_left₀ ENNReal.toReal_nonneg h' 4
  have e4 := eLpNorm_toReal_pow hf.continuous hfc (q := 4) (by norm_num)
  have e2 := eLpNorm_toReal_pow (hf.continuous_fderiv one_ne_zero) hdc (q := 2) (by norm_num)
  push_cast at e4 e2 h''
  rw [e4, mul_pow] at h''
  refine h''.trans_eq ?_
  rw [← e2, ← pow_mul]

/-- A cut-off equal to one on the unit cube, with support in the cube three times as large. -/
private theorem exists_neckCutoff : ∃ (φ : (Fin 3 → ℝ) → ℝ) (M : ℝ), ContDiff ℝ 1 φ ∧
    (∀ y ∈ neckBox 0 1, φ y = 1) ∧ tsupport φ ⊆ Icc ![-1, -1, -1] ![2, 2, 2] ∧
      (∀ y, φ y ≤ 1) ∧ (∀ y, 0 ≤ φ y) ∧
        ∀ y ∈ Icc ![-1, -1, -1] ![2, 2, 2], ‖fderiv ℝ φ y‖ ≤ M := by
  set K₀ : Set (Fin 3 → ℝ) := Icc ![-1, -1, -1] ![2, 2, 2]
  set z : Fin 3 → ℝ := fun _ => 1 / 2
  let ζ : ContDiffBump z := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hζ1 : ∀ y ∈ neckBox 0 1, ζ y = 1 := fun y hy => by
    refine ζ.one_of_mem_closedBall (mem_closedBall.2 ?_)
    rw [mem_neckBox] at hy
    refine (dist_pi_le_iff (by norm_num)).2 fun i => ?_
    rw [Real.dist_eq, abs_le]
    fin_cases i <;> simp [z, ζ] <;>
      constructor <;> linarith [hy.1.1, hy.1.2, hy.2.1.1, hy.2.1.2, hy.2.2.1, hy.2.2.2]
  have hζ0 : tsupport ζ ⊆ K₀ := by
    rw [ζ.tsupport_eq]
    intro y hy
    have h := (dist_pi_le_iff (by norm_num [ζ])).1 (mem_closedBall.1 hy)
    simp only [Real.dist_eq, abs_le, z, ζ] at h
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;>
      simp <;> linarith [(h 0).1, (h 0).2, (h 1).1, (h 1).2, (h 2).1, (h 2).2]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (![-1, -1, -1] : Fin 3 → ℝ))
    (b := ![2, 2, 2])).exists_bound_of_continuousOn
      (ζ.contDiff.continuous_fderiv (n := 1) one_ne_zero).continuousOn
  exact ⟨ζ, M, ζ.contDiff, hζ1, hζ0, fun _ => ζ.le_one, fun _ => ζ.nonneg, hM⟩

/-- The derivative of a product with a cut-off, in square mean. -/
private theorem integral_norm_fderiv_smul_sq_le {φ : (Fin 3 → ℝ) → ℝ} {u : (Fin 3 → ℝ) → W}
    {p q : Fin 3 → ℝ} {M : ℝ} (hφ : ContDiff ℝ 1 φ) (hu : ContDiff ℝ 1 u)
    (hfs : (Function.support fun y => φ y • u y) ⊆ Icc p q) (h0 : ∀ y, 0 ≤ φ y)
    (h1 : ∀ y, φ y ≤ 1) (hM : ∀ y ∈ Icc p q, ‖fderiv ℝ φ y‖ ≤ M) :
    ∫ y, ‖fderiv ℝ (fun y => φ y • u y) y‖ ^ 2 ≤
      2 * (1 + M ^ 2) * ∫ y in Icc p q, (‖u y‖ ^ 2 + ‖fderiv ℝ u y‖ ^ 2) := by
  have hf : ContDiff ℝ 1 fun y => φ y • u y := hφ.smul hu
  have hg : Continuous fun y => ‖u y‖ ^ 2 + ‖fderiv ℝ u y‖ ^ 2 :=
    (hu.continuous.norm.pow 2).add ((hu.continuous_fderiv one_ne_zero).norm.pow 2)
  have h0' : ∀ y ∉ Icc p q, fderiv ℝ (fun y => φ y • u y) y = 0 := fun y hy =>
    fderiv_of_notMem_tsupport ℝ fun h => hy (closure_minimal hfs isClosed_Icc h)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc p q) fun y hy => by
    simp [h0' y hy], ← integral_const_mul]
  refine setIntegral_mono_on
    (((hf.continuous_fderiv one_ne_zero).norm.pow 2).continuousOn.integrableOn_compact
      isCompact_Icc) ((hg.const_mul _).continuousOn.integrableOn_compact isCompact_Icc)
    measurableSet_Icc fun y hy => ?_
  have h2 : ‖fderiv ℝ (fun y => φ y • u y) y‖ ≤ ‖fderiv ℝ u y‖ + M * ‖u y‖ := by
    rw [fderiv_fun_smul (hφ.differentiable one_ne_zero y) (hu.differentiable one_ne_zero y)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h0 y)]
      exact mul_le_of_le_one_left (norm_nonneg _) (h1 y)
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right (hM y hy) (norm_nonneg _)
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  nlinarith [sq_nonneg (‖fderiv ℝ u y‖ - M * ‖u y‖), sq_nonneg ‖u y‖,
    sq_nonneg (‖fderiv ℝ u y‖ * M)]

variable (W) in
/-- **The Sobolev inequality on the pieces of a periodic neck.** -/
theorem exists_setIntegral_norm_pow_four_le [FiniteDimensional ℝ W] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : (Fin 3 → ℝ) → W, ContDiff ℝ 1 v →
      (∀ i : Fin 3, i ≠ 2 → ∀ y, v (y + Pi.single i 1) = v y) → ∀ t : ℝ,
        ∫ y in neckBox t (t + 1), ‖v y‖ ^ 4 ≤
          C * (∫ y in neckBox (t - 1) (t + 2), (‖v y‖ ^ 2 + ‖fderiv ℝ v y‖ ^ 2)) ^ 2 := by
  obtain ⟨ζ, M, hζc, hζ1, hζ0, hζle, hζn, hM⟩ := exists_neckCutoff
  set K₀ : Set (Fin 3 → ℝ) := Icc ![-1, -1, -1] ![2, 2, 2]
  set c : ℝ := ((eLpNormLESNormFDerivOfLeConst W (volume : Measure (Fin 3 → ℝ)) K₀ 2 4 : ℝ≥0) : ℝ)
  refine ⟨c ^ 4 * (2 * (1 + M ^ 2) * 9) ^ 2, by positivity, fun v hv hper t => ?_⟩
  set a : Fin 3 → ℝ := Pi.single 2 t
  set u : (Fin 3 → ℝ) → W := fun y => v (y + a)
  have hu : ContDiff ℝ 1 u := hv.comp (contDiff_id.add contDiff_const)
  have hup : ∀ i : Fin 3, i ≠ 2 → ∀ y, u (y + Pi.single i 1) = u y := fun i hi y => by
    simp only [u, add_right_comm y _ a, hper i hi]
  set f : (Fin 3 → ℝ) → W := fun y => ζ y • u y
  have hf : ContDiff ℝ 1 f := hζc.smul hu
  have hfs : Function.support f ⊆ K₀ := fun y hy =>
    hζ0 (subset_tsupport _ fun h => hy (by simp [f, h]))
  have hfc : HasCompactSupport f := HasCompactSupport.intro isCompact_Icc fun y hy => by
    by_contra h
    exact hy (hfs h)
  have hdc : HasCompactSupport (fderiv ℝ f) := hfc.fderiv ℝ
  have hg : Continuous fun y => ‖u y‖ ^ 2 + ‖fderiv ℝ u y‖ ^ 2 :=
    (hu.continuous.norm.pow 2).add ((hu.continuous_fderiv one_ne_zero).norm.pow 2)
  have hgp : ∀ i : Fin 3, i ≠ 2 → ∀ y, ‖u (y + Pi.single i 1)‖ ^ 2 +
      ‖fderiv ℝ u (y + Pi.single i 1)‖ ^ 2 = ‖u y‖ ^ 2 + ‖fderiv ℝ u y‖ ^ 2 := fun i hi y => by
    rw [hup i hi, ← fderiv_comp_add_right, funext (hup i hi)]
  have hd := integral_norm_fderiv_smul_sq_le hζc hu hfs hζn hζle hM
  have h4 := integral_norm_pow_four_le hf hfc hfs isCompact_Icc.isBounded
  have hK : K₀ = Icc ![-1, -1, (0 : ℝ) - 1] ![2, 2, 0 + 2] := by norm_num [K₀]
  have h9 := setIntegral_periods_le hg (fun y => by positivity) hgp 0
  rw [← hK] at h9
  have htr : ∀ (g : (Fin 3 → ℝ) → ℝ) (p q : ℝ),
      ∫ y in neckBox p q, g (y + a) = ∫ y in neckBox (p + t) (q + t), g y := fun g p q => by
    rw [← setIntegral_neckBox_comp_add]
  have hfi : Integrable fun y => ‖f y‖ ^ 4 :=
    (hf.continuous.norm.pow 4).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (K := K₀) isCompact_Icc fun y hy => by
        simp [Function.notMem_support.1 fun h => hy (hfs h)])
  calc ∫ y in neckBox t (t + 1), ‖v y‖ ^ 4 = ∫ y in neckBox 0 1, ‖f y‖ ^ 4 := by
        rw [show neckBox t (t + 1) = neckBox (0 + t) (1 + t) by simp [add_comm],
          ← htr fun y => ‖v y‖ ^ 4]
        exact setIntegral_congr_fun measurableSet_Icc fun y hy => by simp [f, hζ1 y hy, u]
    _ ≤ ∫ y, ‖f y‖ ^ 4 := setIntegral_le_integral hfi (ae_of_all _ fun y => by positivity)
    _ ≤ c ^ 4 * (2 * (1 + M ^ 2) *
          (9 * ∫ y in neckBox (0 - 1) (0 + 2), (‖u y‖ ^ 2 + ‖fderiv ℝ u y‖ ^ 2))) ^ 2 := by
        refine h4.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (integral_nonneg fun y => by positivity) (hd.trans ?_) 2) (by positivity))
        exact mul_le_mul_of_nonneg_left h9 (by positivity)
    _ = _ := by
        simp only [u, fderiv_comp_add_right]
        rw [htr fun y => ‖v y‖ ^ 2 + ‖fderiv ℝ v y‖ ^ 2]
        rw [show (0 : ℝ) - 1 + t = t - 1 by ring, show (0 : ℝ) + 2 + t = t + 2 by ring]
        ring

end SeibergWitten.Cylinder

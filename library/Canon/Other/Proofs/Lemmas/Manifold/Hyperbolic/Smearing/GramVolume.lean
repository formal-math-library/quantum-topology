import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.SheetLift
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The signed volume of a straight simplex through its Gram matrix

The hyperbolic measure of a cone of forms is twice the Lebesgue measure of its part below the
shell `⟨x, x⟩ = 1`. So the signed volume of a straight simplex is the determinant of its forms
times a function of their Gram matrix alone, which is continuous where the entries are positive.

## Main results

* `Canon.UpperHalfSpace3.hyperbolicMeasure_coneRegion`
* `Canon.UpperHalfSpace3.straightVolume_eq_det_mul`
* `Canon.UpperHalfSpace3.continuousAt_straightVolume`
-/

noncomputable section

open MeasureTheory Matrix Set Topology Filter
open scoped ENNReal MatrixGroups Pointwise

namespace Canon.UpperHalfSpace3

/-- The bilinear form whose quadratic form is the determinant of the forms. -/
def formInner (x y : Fin 4 → ℝ) : ℝ :=
  (x 0 * y 1 + x 1 * y 0) / 2 - x 2 * y 2 - x 3 * y 3

/-- The matrix of the bilinear form. -/
def formMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1 / 2, 0, 0; 1 / 2, 0, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

/-- The Gram matrix of four forms. -/
def formGram (w : Fin 4 → Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun k l => formInner (w k) (w l)

/-- The Gram matrix is the congruence of the matrix of the form by the forms. -/
theorem formGram_eq (w : Fin 4 → Fin 4 → ℝ) :
    formGram w = Matrix.of w * formMatrix * (Matrix.of w)ᵀ := by
  ext k l
  simp [formGram, formInner, formMatrix, Matrix.mul_apply, Fin.sum_univ_four]
  ring

/-- The determinant of the Gram matrix. -/
theorem det_formGram (w : Fin 4 → Fin 4 → ℝ) :
    (formGram w).det = -((Matrix.of w).det ^ 2 / 4) := by
  have h : formMatrix.det = -(1 / 4) := by
    simp [formMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    norm_num
  rw [formGram_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h]
  ring

/-- Forms of the cone have non-negative products. -/
theorem formInner_nonneg {x y : Fin 4 → ℝ} (hx : IsConeForm x) (hy : IsConeForm y) :
    0 ≤ formInner x y := by
  have := cross_nonneg ⟨hx.1, hx.2.1, hx.2.2.1⟩ ⟨hy.1, hy.2.1, hy.2.2.1⟩
  simp only [formInner]
  linarith

/-- A form of the interior has a positive product with every form of the cone. -/
theorem formInner_pos {x y : Fin 4 → ℝ} (hx : x ∈ timelike) (hy : IsConeForm y) :
    0 < formInner x y := by
  obtain ⟨hy0, hy1, hy2, hy3⟩ := hy
  obtain ⟨hx1, hx2⟩ := hx
  have hx0 : 0 < x 0 := pos_of_mul_pos_left
    (lt_of_le_of_lt (add_nonneg (sq_nonneg _) (sq_nonneg _)) hx2) hx1.le
  have hy3' : 0 < y 0 + y 1 := hy3
  have hlin : 0 < x 0 * y 1 + x 1 * y 0 := by
    rcases hy0.lt_or_eq with h | h
    · nlinarith [mul_pos hx1 h, mul_nonneg hx0.le hy1]
    · rw [← h, zero_add] at hy3'
      nlinarith [mul_pos hx0 hy3']
  have hcs : (x 2 * y 2 + x 3 * y 3) ^ 2 ≤
      (x 2 ^ 2 + x 3 ^ 2) * (y 2 ^ 2 + y 3 ^ 2) := by
    nlinarith [sq_nonneg (x 2 * y 3 - x 3 * y 2)]
  have hlt : (2 * (x 2 * y 2 + x 3 * y 3)) ^ 2 < (x 0 * y 1 + x 1 * y 0) ^ 2 := by
    rcases (mul_nonneg hy0 hy1).lt_or_eq with hP | hP
    · nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0), mul_lt_mul_of_pos_right hx2 hP,
        mul_le_mul_of_nonneg_left hy2 (add_nonneg (sq_nonneg (x 2)) (sq_nonneg (x 3)))]
    · rw [← hP] at hy2
      have : y 2 ^ 2 + y 3 ^ 2 = 0 :=
        le_antisymm hy2 (add_nonneg (sq_nonneg _) (sq_nonneg _))
      rw [this, mul_zero] at hcs
      nlinarith [sq_nonneg (x 2 * y 2 + x 3 * y 3), pow_pos hlin 2]
  simp only [formInner]
  nlinarith [abs_lt_of_sq_lt_sq hlt hlin.le, le_abs_self (2 * (x 2 * y 2 + x 3 * y 3))]

/-- The product of a combination with itself. -/
theorem formInner_sum_self (w : Fin 4 → Fin 4 → ℝ) (s : Fin 4 → ℝ) :
    formInner (∑ k, s k • w k) (∑ k, s k • w k) = ∑ k, ∑ l, s k * s l * formGram w k l := by
  simp only [formInner, formGram, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_four]
  ring

/-- The forms of the interior below the shell. -/
def belowShell : Set (Fin 4 → ℝ) := timelike ∩ {x | formInner x x < 1}

/-- The forms below the shell are measurable. -/
theorem measurableSet_belowShell : MeasurableSet belowShell :=
  isOpen_timelike.measurableSet.inter
    (measurableSet_lt (by unfold formInner; fun_prop) measurable_const)

/-- The hyperbolic measure of a cone of forms is twice the Lebesgue measure of its part below the
shell. -/
theorem hyperbolicMeasure_coneRegion {C : Set (Fin 4 → ℝ)} (hC : MeasurableSet C)
    (hsmul : ∀ x ∈ C, ∀ c : ℝ, 0 < c → c • x ∈ C) :
    hyperbolicMeasure (coneRegion C) = 2 * volume (C ∩ belowShell) := by
  let L : (Fin 4 → ℝ) → Fin 4 → ℝ :=
    fun u => ![u 3 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2), u 3, u 3 * u 0, u 3 * u 1]
  let M : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := fun u =>
    !![u 3 * (2 * u 0), u 3 * (2 * u 1), u 3 * (2 * u 2), u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2;
      0, 0, 0, 1; u 3, 0, 0, u 0; 0, u 3, 0, u 1]
  let L' : (Fin 4 → ℝ) → (Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ :=
    fun u => (Matrix.toLin' (M u)).toContinuousLinearMap
  have hL : ∀ u, HasFDerivAt L (L' u) u := by
    intro u
    have h := fun i : Fin 4 => hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) i u
    refine hasFDerivAt_pi'' fun i => ?_
    fin_cases i
    · refine ((h 3).mul ((((h 0).pow 2).add ((h 1).pow 2)).add ((h 2).pow 2))).congr_fderiv ?_
      ext v
      simp [L', M, dotProduct, Fin.sum_univ_four]
      ring
    · refine (h 3).congr_fderiv ?_
      ext v
      simp [L', M, dotProduct, Fin.sum_univ_four]
    · refine ((h 3).mul (h 0)).congr_fderiv ?_
      ext v
      simp [L', M, dotProduct, Fin.sum_univ_four]
    · refine ((h 3).mul (h 1)).congr_fderiv ?_
      ext v
      simp [L', M, dotProduct, Fin.sum_univ_four]
  have hdet : ∀ u, (L' u).det = 2 * u 2 * u 3 ^ 3 ∨ (L' u).det = -(2 * u 2 * u 3 ^ 3) := by
    intro u
    simp [L', M, ContinuousLinearMap.det, LinearMap.det_toLin', Matrix.det_succ_row_zero,
      Fin.sum_univ_succ, Fin.succAbove]
    left
    ring
  let D : Set (Fin 4 → ℝ) := {u | 0 < u 2 ∧ 0 < u 3 ∧ u 3 * u 2 < 1 ∧
    (![u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2, 1, u 0, u 1] : Fin 4 → ℝ) ∈ C}
  have hD : MeasurableSet D := by
    refine (measurableSet_lt measurable_const (measurable_pi_apply 2)).inter
      ((measurableSet_lt measurable_const (measurable_pi_apply 3)).inter
        ((measurableSet_lt ((measurable_pi_apply 3).mul (measurable_pi_apply 2))
          measurable_const).inter ?_))
    refine hC.preimage (Continuous.measurable (continuous_pi fun i => ?_))
    fin_cases i <;> simp <;> fun_prop
  have hLs : ∀ u, L u = u 3 • ![u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2, 1, u 0, u 1] := fun u => by
    ext i
    fin_cases i <;> simp [L]
  have hinj : InjOn L D := by
    rintro u ⟨hu2, hu3, -, -⟩ v ⟨hv2, hv3, -, -⟩ h
    have e3 : u 3 = v 3 := by simpa [L] using congrFun h 1
    have e0 : u 0 = v 0 := by simpa [L, e3, hv3.ne'] using congrFun h 2
    have e1 : u 1 = v 1 := by simpa [L, e3, hv3.ne'] using congrFun h 3
    have e2 : u 2 = v 2 := by
      have e := congrFun h 0
      simp [L, e3, e0, e1, hv3.ne'] at e
      nlinarith [sq_nonneg (u 2 - v 2),
        mul_self_eq_mul_self_iff.1 (by linarith : u 2 * u 2 = v 2 * v 2)]
    ext i
    fin_cases i <;> assumption
  have himage : L '' D = C ∩ belowShell := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, ⟨h2, h3, h23, hu⟩, rfl⟩
      refine ⟨by rw [hLs]; exact hsmul _ hu _ h3, ⟨by simpa [L] using h3, ?_⟩, ?_⟩
      · simp [L]
        nlinarith [pow_pos (mul_pos h3 h2) 2]
      · show formInner _ _ < 1
        have : (u 3 * u 2) ^ 2 < 1 := by nlinarith [mul_pos h3 h2]
        simp [formInner, L]
        nlinarith
    · rintro x ⟨hx, ⟨hx1, hx2⟩, hxq : formInner x x < 1⟩
      simp only [formInner] at hxq
      set Q := x 0 * x 1 - x 2 ^ 2 - x 3 ^ 2 with hQ
      have hQ0 : 0 < Q := by linarith
      let u : Fin 4 → ℝ := ![x 2 / x 1, x 3 / x 1, √Q / x 1, x 1]
      have hu : L u = x := by
        ext i
        fin_cases i
        · simp [L, u, div_pow, Real.sq_sqrt hQ0.le]
          field_simp
          ring
        all_goals simp [L, u] <;> field_simp
      refine ⟨u, ⟨by simp [u]; positivity, by simpa [u] using hx1, ?_, ?_⟩, hu⟩
      · simp [u]
        field_simp
        rw [Real.sqrt_lt' one_pos]
        linarith [hxq]
      · have h := hsmul x hx (x 1)⁻¹ (inv_pos.2 hx1)
        rw [← hu, hLs, smul_smul] at h
        simpa [u, hx1.ne'] using h
  rw [← himage, ← lintegral_abs_det_fderiv_eq_addHaar_image volume hD
    (fun u _ => (hL u).hasFDerivWithinAt) hinj]
  -- the last coordinate is integrated out
  let A : Set (Fin 3 → ℝ) :=
    {v | 0 < v 2 ∧ (![v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2, 1, v 0, v 1] : Fin 4 → ℝ) ∈ C}
  have hA : MeasurableSet A := by
    refine (measurableSet_lt measurable_const (measurable_pi_apply 2)).inter
      (hC.preimage (Continuous.measurable (continuous_pi fun i => ?_)))
    fin_cases i <;> simp <;> fun_prop
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 3
  have hsplit : ∫⁻ u in D, ENNReal.ofReal |(L' u).det| =
      ∫⁻ v in A, ENNReal.ofReal ((v 2 ^ 3)⁻¹ / 2) := by
    rw [← lintegral_indicator hD,
      ← (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 3).symm.lintegral_comp_emb
        e.symm.measurableEmbedding]
    rw [Measure.volume_eq_prod, lintegral_prod_symm' _ ?_, ← lintegral_indicator hA]
    swap
    · refine ((Measurable.indicator ?_ hD).comp e.symm.measurable)
      refine ENNReal.measurable_ofReal.comp ?_
      rw [show (fun u => |(L' u).det|) = fun u : Fin 4 → ℝ => |2 * u 2 * u 3 ^ 3| from
        funext fun u => by rcases hdet u with h | h <;> simp [h]]
      fun_prop
    refine lintegral_congr fun v => ?_
    have hv : ∀ s : ℝ, e.symm (s, v) = ![v 0, v 1, v 2, s] := fun s => by
      ext i
      fin_cases i <;> rfl
    have hmem : ∀ s : ℝ, e.symm (s, v) ∈ D ↔ v ∈ A ∧ s ∈ Ioo 0 (v 2)⁻¹ := fun s => by
      rw [hv]
      simp only [D, A, mem_ofPred_eq, mem_Ioo]
      simp
      constructor
      · rintro ⟨h2, h3, h4, h5⟩
        exact ⟨⟨h2, h5⟩, h3, by rw [← one_div, lt_div_iff₀ h2]; linarith⟩
      · rintro ⟨⟨h2, h5⟩, h3, h4⟩
        exact ⟨h2, h3, (lt_div_iff₀ h2).1 (by rwa [one_div]), h5⟩
    by_cases hvA : v ∈ A
    · have h2 : 0 < v 2 := hvA.1
      rw [indicator_of_mem hvA]
      have : ∀ s, D.indicator (fun u => ENNReal.ofReal |(L' u).det|) (e.symm (s, v)) =
          (Ioo 0 (v 2)⁻¹).indicator (fun s => ENNReal.ofReal (2 * v 2 * s ^ 3)) s := fun s => by
        by_cases hs : s ∈ Ioo 0 (v 2)⁻¹
        · rw [indicator_of_mem hs, indicator_of_mem ((hmem s).2 ⟨hvA, hs⟩), hv]
          have hd : |(L' ![v 0, v 1, v 2, s]).det| = |2 * v 2 * s ^ 3| := by
            rcases hdet ![v 0, v 1, v 2, s] with h | h <;> rw [h]
            · rfl
            · exact abs_neg _
          rw [hd, abs_of_pos (by have := hs.1; positivity)]
        · rw [indicator_of_notMem hs, indicator_of_notMem fun h => hs ((hmem s).1 h).2]
      rw [show _ = _ from lintegral_congr this, lintegral_indicator measurableSet_Ioo,
        ← ofReal_integral_eq_lintegral_ofReal,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (inv_pos.2 h2).le,
        intervalIntegral.integral_const_mul, integral_pow]
      · congr 1
        field_simp
        ring_nf
        field_simp
      · exact ((continuous_const.mul (continuous_pow 3)).integrableOn_Icc).mono_set
          Ioo_subset_Icc_self
      · exact (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun s hs => by
          have := hs.1; positivity)
    · rw [indicator_of_notMem hvA]
      exact (lintegral_congr fun s => indicator_of_notMem (fun h => hvA ((hmem s).1 h).1) _).trans
        lintegral_zero
  rw [hsplit]
  have hregion : MeasurableSet (coneRegion C) := hC.preimage continuous_lorentzPoint.measurable
  have himg : toEuclidean '' coneRegion C = WithLp.toLp 2 '' A := by
    ext x
    simp only [coneRegion, mem_image, mem_ofPred_eq, A]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h := hsmul _ hp p.height p.height_pos
      rw [lorentzPoint_eq, smul_smul, mul_inv_cancel₀ p.height_pos.ne', one_smul] at h
      exact ⟨WithLp.ofLp p.toEuclidean, ⟨p.height_pos, by
        simpa [toEuclidean, Complex.normSq_apply, sq, add_assoc] using h⟩, rfl⟩
    · rintro ⟨v, ⟨h2, hv⟩, rfl⟩
      refine ⟨⟨⟨v 0, v 1⟩, v 2, h2⟩, ?_, by ext i; fin_cases i <;> rfl⟩
      rw [lorentzPoint_eq]
      refine hsmul _ ?_ _ (inv_pos.2 h2)
      simpa [Complex.normSq_apply, sq, add_assoc] using hv
  rw [hyperbolicMeasure_apply hregion, himg,
    ← (PiLp.volume_preserving_toLp (Fin 3)).setLIntegral_comp_emb
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding,
    ← lintegral_const_mul' 2 _ (by simp)]
  refine setLIntegral_congr_fun hA fun v hv => ?_
  have h2 : 0 < v 2 := hv.1
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul two_pos.le]
  congr 1
  simp
  ring

/-- The weights below the shell for a Gram matrix. -/
def gramBody (B : Matrix (Fin 4) (Fin 4) ℝ) : Set (Fin 4 → ℝ) :=
  {s | (∀ k, 0 < s k) ∧ ∑ k, ∑ l, s k * s l * B k l < 1}

/-- The Lebesgue measure of the weights below the shell. -/
def gramVolume (B : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := volume.real (gramBody B)

/-- The open cone of positive combinations of four forms. -/
def posCone (w : Fin 4 → Fin 4 → ℝ) : Set (Fin 4 → ℝ) :=
  {x | ∃ s : Fin 4 → ℝ, (∀ k, 0 < s k) ∧ ∑ k, s k • w k = x}

/-- Positive combinations of independent forms of the cone are forms of the interior. -/
theorem timelike_sum {w : Fin 4 → Fin 4 → ℝ} (hw : ∀ k, IsConeForm (w k))
    (hdet : (Matrix.of w).det ≠ 0) {s : Fin 4 → ℝ} (hs : ∀ k, 0 < s k) :
    ∑ k, s k • w k ∈ timelike := by
  obtain ⟨h0, h1, h2⟩ := IsConeForm.sum hw (fun l => (hs l).le) Finset.univ
  have hpos : 0 < formInner (∑ l, s l • w l) (∑ l, s l • w l) := by
    rw [formInner_sum_self, ← Finset.sum_product']
    have hne : ∃ p : Fin 4 × Fin 4, formGram w p.1 p.2 ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : formGram w = 0 := by ext k l; exact h (k, l)
      have h1 := det_formGram w
      rw [h0, Matrix.det_zero] at h1
      nlinarith [pow_pos (abs_pos.2 hdet) 2, sq_abs (Matrix.of w).det]
    obtain ⟨p, hp⟩ := hne
    exact Finset.sum_pos' (fun q _ => mul_nonneg (mul_pos (hs _) (hs _)).le
      (formInner_nonneg (hw _) (hw _)))
      ⟨p, by simp, mul_pos (mul_pos (hs _) (hs _))
        (lt_of_le_of_ne (formInner_nonneg (hw _) (hw _)) hp.symm)⟩
  simp only [formInner] at hpos
  refine ⟨h1.lt_of_ne fun h => ?_, by linarith⟩
  rw [← h] at hpos
  nlinarith

/-- The Lebesgue measure of the positive combinations below the shell. -/
theorem volume_posCone_inter_belowShell {w : Fin 4 → Fin 4 → ℝ} (hw : ∀ k, IsConeForm (w k))
    (hdet : (Matrix.of w).det ≠ 0) :
    volume (posCone w ∩ belowShell) =
      ENNReal.ofReal |(Matrix.of w).det| * volume (gramBody (formGram w)) := by
  let T : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ := Matrix.toLin' (Matrix.of w)ᵀ
  have hT : ∀ s, T s = ∑ l, s l • w l := fun s => by
    ext i
    simp [T, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have himage : posCone w ∩ belowShell = T '' gramBody (formGram w) := by
    ext x
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, -, hq : formInner _ _ < 1⟩
      exact ⟨s, ⟨hs, by rwa [← formInner_sum_self]⟩, hT s⟩
    · rintro ⟨s, ⟨hs, hq⟩, rfl⟩
      rw [hT]
      exact ⟨⟨s, hs, rfl⟩, timelike_sum hw hdet hs,
        show formInner _ _ < 1 by rwa [formInner_sum_self]⟩
  rw [himage, Measure.addHaar_image_linearMap, LinearMap.det_toLin', Matrix.det_transpose]

/-- The signed volume of four forms of the cone is twice their determinant times the volume of
the weights below the shell. -/
theorem straightVolume_eq_det_mul {w : Fin 4 → Fin 4 → ℝ} (hw : ∀ k, IsConeForm (w k)) :
    straightVolume w = 2 * (Matrix.of w).det * gramVolume (formGram w) := by
  by_cases hdet : (Matrix.of w).det = 0
  · simp [straightVolume, coneSign_eq_zero_of_det_eq_zero hdet, hdet]
  set P : (Fin 4 → ℝ) → Prop :=
    fun x => ∀ k, 0 < (Matrix.of w).det * coneMinor w x k with hP
  have hPm : MeasurableSet {x | P x} := by
    simp only [hP, Set.ofPred_forall]
    refine MeasurableSet.iInter fun k =>
      measurableSet_lt measurable_const (Continuous.measurable ?_)
    exact continuous_const.mul
      ((continuous_const.matrix_updateRow k continuous_id).matrix_det)
  have hsum : ∀ s : Fin 4 → ℝ, P (∑ l, s l • w l) ↔ ∀ k, 0 < s k := fun s =>
    forall_congr' fun k => by
    rw [coneMinor_sum, mul_left_comm]
    exact mul_pos_iff_of_pos_right (mul_self_pos.2 hdet)
  have hval : straightVolume w =
      ((SignType.sign (Matrix.of w).det : ℤ) : ℝ) *
        hyperbolicMeasure.real (coneRegion {x | P x}) := by
    rw [straightVolume, mul_comm, ← smul_eq_mul]
    change _ = hyperbolicMeasure.real (lorentzPoint ⁻¹' {x | P x}) • _
    rw [← integral_indicator_const _ (hPm.preimage continuous_lorentzPoint.measurable)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases h : P (lorentzPoint p)
    · rw [indicator_of_mem (show p ∈ lorentzPoint ⁻¹' {x | P x} from h)]
      simp only [coneSign, if_pos (show ∀ k, _ from h)]
    · rw [indicator_of_notMem (show p ∉ lorentzPoint ⁻¹' {x | P x} from h)]
      simp only [coneSign, if_neg (show ¬∀ k, _ from h), Int.cast_zero]
  have hsmul : ∀ x ∈ {x | P x}, ∀ c : ℝ, 0 < c → c • x ∈ {x | P x} := by
    intro x hx c hc
    obtain ⟨s, rfl⟩ := exists_coords hdet x
    rw [mem_ofPred_eq, hsum] at hx
    rw [mem_ofPred_eq, Finset.smul_sum]
    simp only [smul_smul]
    exact (hsum _).2 fun k => mul_pos hc (hx k)
  have hPcone : {x | P x} = posCone w := by
    ext x
    refine ⟨fun hx => ?_, fun ⟨s, hs, hx⟩ => hx ▸ (hsum s).2 hs⟩
    obtain ⟨s, rfl⟩ := exists_coords hdet x
    exact ⟨s, (hsum s).1 hx, rfl⟩
  rw [hval, measureReal_def, hyperbolicMeasure_coneRegion hPm hsmul, hPcone,
    volume_posCone_inter_belowShell hw hdet, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), gramVolume, measureReal_def]
  rcases lt_or_gt_of_ne hdet with h | h
  · simp [sign_neg h, abs_of_neg h]; ring
  · simp [sign_pos h, abs_of_pos h]; ring

/-- Larger entries leave less volume. -/
theorem gramBody_anti {A B : Matrix (Fin 4) (Fin 4) ℝ} (h : ∀ k l, A k l ≤ B k l) :
    gramBody B ⊆ gramBody A := fun s ⟨hs, hq⟩ => by
  refine ⟨hs, lt_of_le_of_lt (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_) hq⟩
  exact mul_le_mul_of_nonneg_left (h k l) (mul_pos (hs k) (hs l)).le

/-- Scaling the Gram matrix scales the volume by the inverse square. -/
theorem volume_gramBody_smul {c : ℝ} (hc : 0 < c) (B : Matrix (Fin 4) (Fin 4) ℝ) :
    volume (gramBody ((c ^ 2) • B)) = ENNReal.ofReal (c ^ 4)⁻¹ * volume (gramBody B) := by
  have h : gramBody ((c ^ 2) • B) = c⁻¹ • gramBody B := by
    ext s
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hc.ne'), inv_inv]
    simp only [gramBody, mem_ofPred_eq, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    refine and_congr (forall_congr' fun k => (mul_pos_iff_of_pos_left hc).symm) (Iff.of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [h, Measure.addHaar_smul_of_nonneg _ (inv_pos.2 hc).le, Module.finrank_fin_fun, inv_pow]

/-- Positive diagonal entries bound the weights. -/
theorem gramBody_subset {B : Matrix (Fin 4) (Fin 4) ℝ} (hB : ∀ k l, 0 ≤ B k l)
    (hdiag : ∀ k, 0 < B k k) :
    gramBody B ⊆ Set.pi univ fun k => Icc 0 ((B k k)⁻¹ + 1) := by
  rintro s ⟨hs, hq⟩ k -
  have h1 : s k * s k * B k k < 1 := by
    refine lt_of_le_of_lt ?_ hq
    refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ l, s a * s l * B a l)
      (fun a _ => Finset.sum_nonneg fun l _ => mul_nonneg (mul_pos (hs a) (hs l)).le (hB a l))
      (Finset.mem_univ k))
    exact Finset.single_le_sum (f := fun l => s k * s l * B k l)
      (fun l _ => mul_nonneg (mul_pos (hs k) (hs l)).le (hB k l)) (Finset.mem_univ k)
  have h2 : s k * s k < (B k k)⁻¹ := by rw [← one_div, lt_div_iff₀ (hdiag k)]; linarith
  refine ⟨(hs k).le, ?_⟩
  nlinarith [mul_self_nonneg (s k - 1), inv_pos.2 (hdiag k)]

/-- The volume of the weights is continuous at Gram matrices with positive entries. -/
theorem continuousAt_gramVolume {B : Matrix (Fin 4) (Fin 4) ℝ} (hB : ∀ k l, 0 < B k l) :
    ContinuousAt gramVolume B := by
  have hfin : volume (gramBody B) ≠ ⊤ :=
    ((isCompact_univ_pi fun k => isCompact_Icc).measure_lt_top.trans_le' (measure_mono
      (gramBody_subset (fun k l => (hB k l).le) fun k => hB k k))).ne
  set g := gramVolume B
  -- the volume of a multiple
  have hmul : ∀ c : ℝ, 0 < c → gramVolume ((c ^ 2) • B) = (c ^ 4)⁻¹ * g := fun c hc => by
    rw [gramVolume, measureReal_def, volume_gramBody_smul hc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  all_goals
    have hlim : Tendsto (fun c : ℝ => (c ^ 4)⁻¹ * g) (𝓝 1) (𝓝 g) := by
      have h : ContinuousAt (fun c : ℝ => (c ^ 4)⁻¹ * g) 1 :=
        ((continuousAt_id.pow 4).inv₀ (by norm_num)).mul continuousAt_const
      simpa [ContinuousAt] using h
  · obtain ⟨δ, hδ, hδa⟩ := Metric.eventually_nhds_iff.1 (hlim.eventually_const_lt ha)
    set c := 1 + δ / 2
    have hc : 1 < c := by simp only [c]; linarith
    have hc' := hδa (y := c) (by simp [c, abs_of_pos hδ]; linarith)
    have hev : ∀ᶠ A in 𝓝 B, ∀ k l, A k l ∈ Ioo 0 (c ^ 2 * B k l) :=
      eventually_all.2 fun k => eventually_all.2 fun l =>
        (Continuous.matrix_elem continuous_id k l).continuousAt.preimage_mem_nhds
          (Ioo_mem_nhds (hB k l) (by
            simp only [id]; nlinarith [hB k l, one_lt_pow₀ hc two_ne_zero]))
    filter_upwards [hev] with A hA
    refine lt_of_lt_of_le hc' ?_
    rw [← hmul c (by linarith)]
    refine ENNReal.toReal_mono ?_ (measure_mono (gramBody_anti fun k l => ?_))
    · exact ((isCompact_univ_pi fun k => isCompact_Icc).measure_lt_top.trans_le'
        (measure_mono (gramBody_subset (fun k l => (hA k l).1.le) fun k => (hA k k).1))).ne
    · simpa using (hA k l).2.le
  · obtain ⟨δ, hδ, hδa⟩ := Metric.eventually_nhds_iff.1 (hlim.eventually_lt_const ha)
    set c := 1 - min δ 1 / 2
    have hm : 0 < min δ 1 := lt_min hδ one_pos
    have hc : c < 1 ∧ 0 < c := by
      constructor <;> simp only [c] <;> linarith [min_le_right δ 1]
    have hc' := hδa (y := c) (by
      simp [c, abs_of_pos hm]; linarith [min_le_left δ 1])
    have hev : ∀ᶠ A in 𝓝 B, ∀ k l, c ^ 2 * B k l < A k l :=
      eventually_all.2 fun k => eventually_all.2 fun l =>
        (Continuous.matrix_elem continuous_id k l).continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds (by
            simp only [id]; nlinarith [hB k l, pow_lt_one₀ hc.2.le hc.1 two_ne_zero]))
    filter_upwards [hev] with A hA
    refine lt_of_le_of_lt ?_ hc'
    rw [← hmul c hc.2]
    refine ENNReal.toReal_mono ?_ (measure_mono (gramBody_anti fun k l => ?_))
    · rw [volume_gramBody_smul hc.2]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
    · simpa using (hA k l).le

/-- The signed volume is continuous at four forms of the interior. -/
theorem continuousAt_straightVolume {w : Fin 4 → Fin 4 → ℝ} (hw : ∀ k, w k ∈ timelike) :
    ContinuousAt straightVolume w := by
  have hpos : ∀ k l, 0 < formGram w k l := fun k l =>
    formInner_pos (hw k) (isConeForm_of_timelike (hw l))
  have hgram : Continuous formGram :=
    continuous_matrix fun k l => by simp [formGram, formInner]; fun_prop
  have hev : ∀ᶠ u in 𝓝 w, straightVolume u = 2 * (Matrix.of u).det * gramVolume (formGram u) := by
    have h : ∀ᶠ u in 𝓝 w, ∀ k, u k ∈ timelike := eventually_all.2 fun k =>
      (continuous_apply k).continuousAt.preimage_mem_nhds (isOpen_timelike.mem_nhds (hw k))
    exact h.mono fun u hu => straightVolume_eq_det_mul fun k => isConeForm_of_timelike (hu k)
  refine ContinuousAt.congr ?_ (EventuallyEq.symm hev)
  exact (continuousAt_const.mul (continuous_id.matrix_det).continuousAt).mul
    ((continuousAt_gramVolume hpos).comp hgram.continuousAt)

end Canon.UpperHalfSpace3

end

/-
Vortex sections for almost complex structures that are near each other.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.Constants
import Canon.Lemmas.SeibergWitten.VortexPosition.WeakCurvature

/-!
# Nearby structures

The properties of vortex sections do not change, up to the constants, if the almost complex
structure changes by at most `K / r`.

## Main results

* `SeibergWitten.VortexPosition.isVortexSection_of_near`, `hasSmallTorsion_of_near`,
  `hasVortexTrace_of_near`
-/

open Complex EmbeddedContact MeasureTheory Metric Set
open scoped ContDiff

namespace SeibergWitten.VortexPosition

variable {J J' L L' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K r : ℝ} {U : Set (ℂ × ℂ)} {w : ℂ × ℂ → ℂ}
  {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}

/-- The curvature on vectors that are near each other. -/
theorem abs_connectionCurvature_sub_le {B : ℝ} {p : ℂ × ℂ}
    (hA : ∀ x y, |connectionCurvature A p x y| ≤ B * ‖x‖ * ‖y‖) (x y x' y' : ℂ × ℂ) :
    |connectionCurvature A p x y - connectionCurvature A p x' y'| ≤
      B * ‖x - x'‖ * ‖y‖ + B * ‖x'‖ * ‖y - y'‖ := by
  have h : connectionCurvature A p x y - connectionCurvature A p x' y' =
      connectionCurvature A p (x - x') y + connectionCurvature A p x' (y - y') := by
    simp only [connectionCurvature, map_sub, sub_apply]
    ring
  rw [h]
  exact (abs_add_le _ _).trans (add_le_add (hA _ _) (hA _ _))

section Structure

variable (hK : 1 ≤ K) (hr : 1 ≤ r) (hJ : ∀ p ∈ U, ∀ x, ‖J p x‖ ≤ 2 * ‖x‖ ∧ ‖J' p x‖ ≤ 2 * ‖x‖ ∧
  r * ‖J p x - J' p x‖ ≤ K * ‖x‖)

include hK hJ in
/-- The curvature on vectors multiplied by structures that are near each other. -/
private theorem abs_apply_sub_le (h : IsVortexSection J' K r U w A) {p : ℂ × ℂ} (hp : p ∈ U)
    (x y : ℂ × ℂ) : |connectionCurvature A p (J p x) (J p y) -
      connectionCurvature A p (J' p x) (J' p y)| ≤ 4 * K ^ 2 * ‖x‖ * ‖y‖ := by
  refine (abs_connectionCurvature_sub_le (h.abs_curvature_le p hp) _ _ _ _).trans ?_
  have h1 := mul_le_mul (hJ p hp x).2.2 (hJ p hp y).1 (norm_nonneg _) (by positivity)
  have h2 := mul_le_mul (hJ p hp y).2.2 (hJ p hp x).2.1 (norm_nonneg _) (by positivity)
  nlinarith

include hK hr hJ

/-- **Vortex sections** for a structure nearby. -/
theorem isVortexSection_of_near (h : IsVortexSection J' K r U w A) :
    IsVortexSection J (16 * K ^ 2) r U w A := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have hs : 1 ≤ √r := Real.one_le_sqrt.2 hr
  have hK2 : K ≤ K ^ 2 := le_self_pow₀ hK two_ne_zero
  have hK3 : K ≤ 16 * K ^ 2 := by linarith
  have hsr : √r ≤ r := by nlinarith [Real.mul_self_sqrt hr0.le]
  have h1 {p : ℂ × ℂ} (hp : p ∈ U) (x : ℂ × ℂ) : √r * ‖J p x - J' p x‖ ≤ K * ‖x‖ :=
    (mul_le_mul_of_nonneg_right hsr (norm_nonneg _)).trans (hJ p hp x).2.2
  have h3 {p : ℂ × ℂ} (hp : p ∈ U) (x : ℂ × ℂ) :
      |connectionCurvature A p x (J p x) - connectionCurvature A p x (J' p x)| ≤
        K ^ 2 * ‖x‖ ^ 2 := by
    refine (abs_connectionCurvature_sub_le (h.abs_curvature_le p hp) _ _ _ _).trans ?_
    have h4 := mul_le_mul_of_nonneg_left (hJ p hp x).2.2 (by positivity : 0 ≤ K * ‖x‖)
    rw [sub_self, norm_zero]
    linarith
  refine ⟨h.contDiffOn, h.contDiffOn_form, h.norm_le, fun p hp x => ?_, fun p hp x => ?_,
    fun p hp x y => ?_, fun p hp x => ?_, fun p hp x y => ?_, fun p hp => ?_, fun p hp hw => ?_⟩
  · exact (h.norm_covariantDeriv_le p hp x).trans (by gcongr)
  · have h4 : covariantDeriv A w p (J p x) - I * covariantDeriv A w p x =
        covariantDeriv A w p (J' p x) - I * covariantDeriv A w p x +
          covariantDeriv A w p (J p x - J' p x) := by
      simp only [covariantDeriv, map_sub, ofReal_sub]
      ring
    rw [h4]
    refine (norm_add_le _ _).trans ((add_le_add (h.norm_sub_le p hp x)
      (h.norm_covariantDeriv_le p hp _)).trans ?_)
    have h5 := mul_le_mul_of_nonneg_left (h1 hp x) (by positivity : 0 ≤ K)
    have h6 := mul_le_mul_of_nonneg_right hK2 (norm_nonneg x)
    nlinarith [norm_nonneg x]
  · exact (h.abs_curvature_le p hp x y).trans (by gcongr)
  · have h4 := le_of_abs_le (h3 hp x)
    have h5 := h.curvature_le p hp x
    have h6 : K * √r * ‖x‖ ^ 2 ≤ K ^ 2 * √r * ‖x‖ ^ 2 := by gcongr
    have h7 : K ^ 2 * 1 * ‖x‖ ^ 2 ≤ K ^ 2 * √r * ‖x‖ ^ 2 := by gcongr
    have h8 : 0 ≤ K ^ 2 * √r * ‖x‖ ^ 2 := by positivity
    linarith
  · have h4 := abs_le.1 (abs_apply_sub_le hK hJ h hp x y)
    have h5 := abs_le.1 (h.abs_curvature_sub_le p hp x y)
    have h6 : K * √r * ‖x‖ * ‖y‖ ≤ K ^ 2 * √r * ‖x‖ * ‖y‖ := by gcongr
    have h7 : K ^ 2 * 1 * ‖x‖ * ‖y‖ ≤ K ^ 2 * √r * ‖x‖ * ‖y‖ := by gcongr
    have h8 : 0 ≤ K ^ 2 * √r * ‖x‖ * ‖y‖ := by positivity
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have e1 : ‖((1 : ℂ), (0 : ℂ))‖ = 1 := by simp
    have e2 : ‖((0 : ℂ), (1 : ℂ))‖ = 1 := by simp
    have h4 := abs_le.1 (h3 hp (1, 0))
    have h5 := abs_le.1 (h3 hp (0, 1))
    have h6 := h.curvature_le p hp (1, 0)
    have h7 := h.curvature_le p hp (0, 1)
    rw [e1, one_pow, mul_one] at h4 h6
    rw [e2, one_pow, mul_one] at h5 h7
    refine (h.le_neg_curvature p hp).trans ?_
    set a := connectionCurvature A p (1, 0) (J p (1, 0))
    set b := connectionCurvature A p (0, 1) (J p (0, 1))
    have h8 : K * √r ≤ K ^ 2 * √r := by gcongr
    have h9 : K ^ 2 * 1 ≤ K ^ 2 * √r := by gcongr
    have h10 : 0 ≤ 4 * K ^ 2 * √r - a - b := by linarith
    have h11 := mul_le_mul_of_nonneg_right hK3 h10
    have h12 : K * (K * √r - connectionCurvature A p (1, 0) (J' p (1, 0)) -
        connectionCurvature A p (0, 1) (J' p (0, 1))) ≤ K * (4 * K ^ 2 * √r - a - b) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h13 : 0 ≤ K ^ 2 * (K ^ 2 * √r) := by positivity
    linarith
  · have h4 : K / √r ≤ 16 * K ^ 2 / √r := by gcongr
    obtain ⟨q, hq, hwq⟩ := h.exists_norm_sq_lt p ((closedBall_subset_closedBall h4).trans hp) hw
    exact ⟨q, closedBall_subset_closedBall h4 hq, hwq⟩

/-- **The part of type `(0, 2)` of the curvature** for a structure nearby. -/
theorem hasSmallTorsion_of_near (hU : IsOpen U) (hJc : ContinuousOn J U) (hJc' : ContinuousOn J' U)
    (h : IsVortexSection J' K r U w A) (ht : HasSmallTorsion J' K r U w A) :
    HasSmallTorsion J (5 * K ^ 2) r U w A := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have hK2 : K ≤ K ^ 2 := le_self_pow₀ hK two_ne_zero
  have h1 := ht.of_le h.contDiffOn.continuousOn hr0 (by linarith) (by nlinarith : K ≤ 5 * K ^ 2)
  refine ⟨h1.le_one_sub, h1.le_exp, fun f hf hc hs x y => ?_⟩
  have hA := h.contDiffOn_form.continuousOn_fderiv_of_isOpen hU (by simp)
  have hFc {S T : ℂ × ℂ → ℂ × ℂ} (hS : ContinuousOn S U) (hT : ContinuousOn T U) :
      ContinuousOn (fun p => connectionCurvature A p (S p) (T p)) U :=
    ((hA.clm_apply hS).clm_apply hT).sub ((hA.clm_apply hT).clm_apply hS)
  have hFJ {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (hJ : ContinuousOn J U) :=
    hFc (hJ.clm_apply (continuousOn_const (c := x))) (hJ.clm_apply (continuousOn_const (c := y)))
  have hi := integrable_mul_of_tsupport_subset (μ := volume) hf.continuous hc hs
    ((hFJ hJc').sub (hFc (continuousOn_const (c := x)) (continuousOn_const (c := y))))
  have hi' := integrable_mul_of_tsupport_subset (μ := volume) hf.continuous hc hs
    ((hFJ hJc).sub (hFJ hJc'))
  let M (c : ℝ) (p : ℂ × ℂ) :=
    |f p| + (‖fderiv ℝ f p‖ + ‖fderiv ℝ (fderiv ℝ f) p‖) * (1 - ‖w p‖ ^ 2 + c / r)
  have hM (c : ℝ) : Integrable (M c) := integrable_add_mul hf hc (((continuousOn_const.sub
    (h.contDiffOn.continuousOn.norm.pow 2)).add continuousOn_const).mono hs)
  have hfM (p : ℂ × ℂ) : |f p| ≤ M (5 * K ^ 2) p := by
    by_cases hp : p ∈ tsupport f
    · have h2 := h1.le_one_sub p (hs hp)
      exact le_add_of_nonneg_right (by positivity)
    · have h2 : M (5 * K ^ 2) p = 0 := abs_add_mul_eq_zero hp _
      rw [h2, image_eq_zero_of_notMem_tsupport hp, abs_zero]
  have h2 : |∫ p, f p * (connectionCurvature A p (J' p x) (J' p y) -
      connectionCurvature A p x y)| ≤ K * ‖x‖ * ‖y‖ * ∫ p, M (5 * K ^ 2) p := by
    refine (ht.abs_integral_le f hf hc hs x y).trans (mul_le_mul_of_nonneg_left
      (integral_mono (hM K) (hM _) fun p => ?_) (by positivity))
    dsimp only [M]
    gcongr
    linarith
  have h3 : |∫ p, f p * (connectionCurvature A p (J p x) (J p y) - connectionCurvature A p (J' p x)
      (J' p y))| ≤ 4 * K ^ 2 * ‖x‖ * ‖y‖ * ∫ p, M (5 * K ^ 2) p := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hM _).const_mul _) (.of_forall fun p => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm |f p|]
    by_cases hp : p ∈ tsupport f
    · exact mul_le_mul (abs_apply_sub_le hK hJ h (hs hp) x y) (hfM p) (abs_nonneg _) (by positivity)
    · have h3 := (abs_nonneg _).trans (hfM p)
      rw [image_eq_zero_of_notMem_tsupport hp, abs_zero, mul_zero]
      positivity
  have h4 : ∫ p, f p * (connectionCurvature A p (J p x) (J p y) - connectionCurvature A p x y) =
      (∫ p, f p * (connectionCurvature A p (J' p x) (J' p y) - connectionCurvature A p x y)) +
      ∫ p, f p * (connectionCurvature A p (J p x) (J p y) -
        connectionCurvature A p (J' p x) (J' p y)) := by
    refine Eq.trans (integral_congr_ae (.of_forall fun p => ?_)) (integral_add hi hi')
    dsimp only
    ring
  rw [h4]
  refine (abs_add_le _ _).trans ((add_le_add h2 h3).trans ?_)
  rw [← add_mul, ← add_mul, ← add_mul]
  gcongr
  · exact integral_nonneg fun p => (abs_nonneg _).trans (hfM p)
  · linarith

end Structure

/-- **The trace of the curvature** in bases nearby. -/
theorem hasVortexTrace_of_near (hK : 1 ≤ K) (hr : 2 * K ^ 2 ≤ r)
    (hL : ∀ p ∈ U, ∀ x, r * ‖L p x - L' p x‖ ≤ K * ‖x‖) (h : HasVortexTrace L' K r U w A)
    (hA : ∀ p ∈ U, ∀ x y, |connectionCurvature A p x y| ≤ K * r * ‖x‖ * ‖y‖) :
    HasVortexTrace L (7 * K ^ 3) r U w A := by
  have hK2 : K ≤ K ^ 2 := le_self_pow₀ hK two_ne_zero
  have hK3 : K ≤ K ^ 3 := le_self_pow₀ hK three_ne_zero
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hs : 1 ≤ √r := Real.one_le_sqrt.2 hr1
  intro p hp
  obtain ⟨h1, h2⟩ := h p hp
  have h3 (x : ℂ × ℂ) : 2 * K * ‖L p x - L' p x‖ ≤ ‖x‖ := by
    have h4 := (mul_le_mul_of_nonneg_right hr (norm_nonneg (L p x - L' p x))).trans (hL p hp x)
    exact le_of_mul_le_mul_left (by linarith) (one_pos.trans_le hK)
  have h4 (x : ℂ × ℂ) : ‖L p x‖ ≤ 2 * K * ‖x‖ := by
    have h5 := norm_le_norm_add_norm_sub' (L p x) (L' p x)
    nlinarith [(h1 x).2, h3 x, norm_nonneg x, norm_nonneg (L p x - L' p x)]
  have h5 {q : ℂ × ℂ} (hq : q ∈ U) {x y : ℂ × ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
      |connectionCurvature A q (L p x) (L p y) - connectionCurvature A q (L' p x) (L' p y)| ≤
        3 * K ^ 3 := by
    refine (abs_connectionCurvature_sub_le (hA q hq) _ _ _ _).trans ?_
    have h6 := mul_le_mul (hL p hp x) (h4 y) (norm_nonneg _) (by positivity)
    have h7 := mul_le_mul (hL p hp y) (h1 x).2 (norm_nonneg _) (by positivity)
    rw [hx, hy] at h6 h7
    nlinarith
  refine ⟨fun x => ⟨?_, (h4 x).trans ?_⟩, fun q hq => ?_⟩
  · have h6 := norm_le_norm_add_norm_sub (L p x) (L' p x)
    have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ K)
    have h8 := mul_le_mul_of_nonneg_right hK3 (norm_nonneg (L p x))
    have h9 : 0 ≤ K ^ 3 * ‖L p x‖ := by positivity
    linarith [(h1 x).1, h3 x]
  · gcongr
    linarith
  · have h6 := abs_le.1 (h2 q hq)
    have h7 := abs_le.1 (h5 hq (x := (1, 0)) (y := (I, 0)) (by simp) (by simp))
    have h8 := abs_le.1 (h5 hq (x := (0, 1)) (y := (0, I)) (by simp) (by simp))
    have h9 : K * (√r + r * ‖q - p‖) ≤ K ^ 3 * (√r + r * ‖q - p‖) := by gcongr
    have h10 : K ^ 3 * 1 ≤ K ^ 3 * (√r + r * ‖q - p‖) := by
      gcongr
      exact hs.trans (le_add_of_nonneg_right (by positivity))
    exact abs_le.2 ⟨by linarith, by linarith⟩

end SeibergWitten.VortexPosition

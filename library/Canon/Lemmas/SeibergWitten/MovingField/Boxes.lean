/-
Boxes in which solutions of the Seiberg-Witten equations for a large field are vortex sections.
-/
import Canon.Lemmas.SeibergWitten.MovingField.Turn
import Canon.Lemmas.SeibergWitten.MovingField.VortexSection
import Canon.Lemmas.SeibergWitten.VortexPosition.Constants

/-!
# Boxes for a field without zeros

Near each point there are linear coordinates in which the field points nearly in the direction of
the first factor. So in a box of a fixed size a solution is a vortex section.

## Main results

* `SeibergWitten.MovingField.exists_box`: solutions are vortex sections in boxes.
-/

open Complex EmbeddedContact MeasureTheory Metric
open SeibergWitten.VortexPosition SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

noncomputable section

variable {J L : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K c r : ℝ} {U : Set (ℂ × ℂ)} {w : ℂ × ℂ → ℂ}
  {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}

/-- Vortex sections for a larger parameter. -/
theorem EmbeddedContact.IsVortexSection.of_mul (hr : 0 < r) (hc : 0 < c) (hc1 : c ≤ 1) (hK : 0 ≤ K)
    (h : IsVortexSection J K (c * r) U w A) : IsVortexSection J (2 * K / c) r U w A := by
  have hs : √(c * r) ≤ √r := Real.sqrt_le_sqrt (mul_le_of_le_one_left hr.le hc1)
  have h0 : K ≤ K / c := le_div_self hK hc hc1
  have h1 : K / c ≤ 2 * K / c := by gcongr; linarith
  have h2 : K ≤ 2 * K / c := h0.trans h1
  have h3 : 0 < √r := Real.sqrt_pos.2 hr
  have h4 : K * √(c * r) ≤ 2 * K / c * √r := by gcongr
  refine ⟨h.contDiffOn, h.contDiffOn_form, h.norm_le, fun p hp x => ?_, fun p hp x => ?_,
    fun p hp x y => ?_, fun p hp x => ?_, fun p hp x y => ?_, fun p hp => ?_, fun p hp hw => ?_⟩
  · exact (h.norm_covariantDeriv_le p hp x).trans (by gcongr)
  · exact (h.norm_sub_le p hp x).trans (by gcongr)
  · refine (h.abs_curvature_le p hp x y).trans ?_
    gcongr
    exact mul_le_of_le_one_left hr.le hc1
  · exact (h.curvature_le p hp x).trans (by gcongr)
  · exact (h.abs_curvature_sub_le p hp x y).trans (by gcongr)
  · have e1 := h.curvature_le p hp (1, 0)
    have e2 := h.curvature_le p hp (0, 1)
    have e3 := h.le_neg_curvature p hp
    simp only [Prod.norm_def, norm_one, norm_zero, zero_le_one, sup_of_le_left, sup_of_le_right,
      one_pow, mul_one] at e1 e2
    have e4 : K * √(c * r) ≤ K * √r := by gcongr
    set X := K * √(c * r) - connectionCurvature A p (1, 0) (J p (1, 0)) -
      connectionCurvature A p (0, 1) (J p (0, 1)) with hX
    have e5 : r * (1 - ‖w p‖ ^ 2) ≤ K / c * X := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith
    have e6 : 2 * K / c * √r - K * √(c * r) ≥ K * √(c * r) := by
      have e7 : 2 * K * √r ≤ 2 * K / c * √r := by
        gcongr
        exact le_div_self (by positivity) hc hc1
      linarith
    have e8 : 0 ≤ K / c := by positivity
    have e9 : 2 * K / c = 2 * (K / c) := by ring
    rw [e9] at e6 ⊢
    have e10 : 2 * (K / c) * √r - connectionCurvature A p (1, 0) (J p (1, 0)) -
        connectionCurvature A p (0, 1) (J p (0, 1)) = X + (2 * (K / c) * √r - K * √(c * r)) := by
      rw [hX]
      ring
    rw [e10]
    have e11 : 0 ≤ X + 2 * (2 * (K / c) * √r - K * √(c * r)) := by
      have : 0 ≤ K * √(c * r) := by positivity
      linarith
    linarith [mul_nonneg e8 e11]
  · have e1 : K / √(c * r) ≤ 2 * K / c / √r := by
      rw [Real.sqrt_mul hc.le, ← div_div]
      have : c ≤ √c := Real.le_sqrt_of_sq_le (by nlinarith)
      gcongr
      linarith
    obtain ⟨q, hq, h3⟩ := h.exists_norm_sq_lt p ((closedBall_subset_closedBall e1).trans hp) hw
    exact ⟨q, closedBall_subset_closedBall e1 hq, h3⟩

namespace SeibergWitten.VortexPosition

/-- The part of type `(0, 2)` of the curvature for a larger parameter. -/
theorem HasSmallTorsion.of_mul (hr : 0 < r) (hc : 0 < c) (hc1 : c ≤ 1) (hK : 0 ≤ K)
    (h : HasSmallTorsion J K (c * r) U w A) :
    HasSmallTorsion J (K / c) r U w A := by
  have h0 : K ≤ K / c := le_div_self hK hc hc1
  have h1 : K / (c * r) = K / c / r := by rw [div_div]
  have h2 {s : ℝ} (hs : 0 ≤ s) :
      Real.exp (-(√(c * r) * s / K)) ≤ Real.exp (-(√r * s / (K / c))) := by
    have : c ≤ √c := Real.le_sqrt_of_sq_le (by nlinarith)
    rw [Real.exp_le_exp, neg_le_neg_iff, Real.sqrt_mul hc.le, div_div_eq_mul_div, mul_comm _ c,
      mul_assoc]
    gcongr
  refine ⟨fun p hp => h1 ▸ h.le_one_sub p hp, fun p s hs hp hwp => ?_, fun f hf hc' hs x y => ?_⟩
  · obtain ⟨h3, h4⟩ := h.le_exp p s hs hp hwp
    have h5 := h2 hs
    refine ⟨h3.trans ?_, fun x y => (h4 x y).trans ?_⟩
    · rw [mul_add, mul_add, mul_one_div, mul_one_div, h1]
      gcongr
    · gcongr ?_ * _ * _
      calc K * (c * r * Real.exp (-(√(c * r) * s / K)) + 1)
          ≤ K * (r * Real.exp (-(√r * s / (K / c))) + 1) := by
            gcongr
            exact mul_le_of_le_one_left hr.le hc1
        _ ≤ _ := by gcongr
  · refine (h.abs_integral_le f hf hc' hs x y).trans ?_
    rw [h1]
    gcongr
    refine integral_nonneg fun p => ?_
    by_cases hp : p ∈ tsupport f
    · have := h.le_one_sub p (hs hp)
      rw [h1] at this
      positivity
    · exact (abs_add_mul_eq_zero hp _).ge

/-- The trace of the curvature for a larger parameter. -/
theorem HasVortexTrace.of_mul {l : ℝ} (hr : 0 < r) (hl : 0 < l) (hl1 : l ≤ 1) (hK : 0 ≤ K)
    (h : HasVortexTrace L K (l ^ 2 * r) U w A) :
    HasVortexTrace (fun p => l⁻¹ • L p) (K / l ^ 2) r U w A := by
  have hl2 : l ^ 2 ≤ l := by nlinarith
  refine fun p hp => ⟨fun x => ?_, fun q hq => ?_⟩
  · obtain ⟨h1, h2⟩ := (h p hp).1 x
    have h3 : ‖(l⁻¹ • L p) x‖ = ‖L p x‖ / l := by
      rw [smul_apply, norm_smul, norm_inv, Real.norm_of_nonneg hl.le, inv_mul_eq_div]
    have h4 : ‖L p x‖ ≤ ‖L p x‖ / l := le_div_self (norm_nonneg _) hl hl1
    rw [h3]
    constructor
    · refine h1.trans ?_
      gcongr
      exact le_div_self hK (by positivity) (hl2.trans hl1)
    · rw [div_le_iff₀ hl]
      refine h2.trans ?_
      have : K ≤ K / l ^ 2 * l := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        gcongr
      nlinarith [norm_nonneg x]
  · have h1 := (h p hp).2 q hq
    have h2 : √(l ^ 2 * r) ≤ √r := Real.sqrt_le_sqrt (by nlinarith)
    have h3 {x : ℝ} : |x| * l ^ 2 = |l ^ 2 * x| := by
      rw [abs_mul, abs_of_pos (pow_pos hl 2), mul_comm]
    rw [div_mul_eq_mul_div K, le_div_iff₀ (by positivity), h3]
    refine le_trans (le_of_eq (congrArg abs ?_)) (h1.trans ?_)
    · simp only [connectionCurvature, smul_apply, map_smul, smul_eq_mul]
      field_simp
    · gcongr
      exact mul_le_of_le_one_left hr.le (hl2.trans hl1)

end SeibergWitten.VortexPosition

namespace SeibergWitten.MovingField

variable {D l : ℝ} {s t : ℂ × ℂ → ℂ} {a b : ℂ} {p₀ : ℂ × ℂ}

private theorem norm_add_turn_sub_le (hl : 0 < l) (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) (x : ℂ × ℂ) :
    ‖p₀ + l • turn a b x - p₀‖ ≤ 2 * l * ‖x‖ := by
  have h := (turn a b).le_of_opNorm_le (norm_turn_le hab) x
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hl.le]
  nlinarith

/-- Near each point there are coordinates in which the field points nearly in the direction of the
first factor. -/
theorem IsVacuumOn.exists_turn (h : IsVacuumOn D U s t) (hU : closedBall p₀ r ⊆ U) (hl : 0 < l)
    (hlr : 4 * l ≤ r) (hD : D ≤ K) (hK : 1 ≤ K) (hlK : 84 * l * K ^ 2 ≤ 1) :
    ∃ a b : ℂ, ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 ∧ ∀ x ∈ ball (0 : ℂ × ℂ) 1,
      let p := p₀ + l • turn a b x
      20 * ‖a * t p - b * s p‖ ≤ ‖conj a * s p + conj b * t p‖ := by
  have hr : 0 ≤ r := by linarith
  have hp₀ : p₀ ∈ U := hU (mem_closedBall_self hr)
  set m := ‖s p₀‖ ^ 2 + ‖t p₀‖ ^ 2
  have hm : 1 ≤ D * m := h.one_le p₀ hp₀
  have hD0 : 0 < D := h.pos hp₀
  have hm0 : 0 < m := by
    by_contra! h0
    nlinarith
  have hm1 : 1 ≤ K * √m := by
    have h0 : D * m ≤ K ^ 2 * m := by
      gcongr
      exact hD.trans (le_self_pow₀ hK two_ne_zero)
    rw [← Real.sqrt_sq (show 0 ≤ K by positivity), ← Real.sqrt_mul (by positivity)]
    exact Real.one_le_sqrt.2 (hm.trans h0)
  obtain ⟨a, b, hab, hfst, hsnd⟩ : ∃ a b : ℂ, ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 ∧
      conj a * s p₀ + conj b * t p₀ = √m ∧ a * t p₀ - b * s p₀ = 0 := by
    refine ⟨s p₀ / √m, t p₀ / √m, ?_, ?_, by ring⟩
    · simp only [norm_div, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg m), div_pow,
        Real.sq_sqrt hm0.le]
      rw [← add_div, div_self hm0.ne']
    · have h0 : (√m : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hm0).ne'
      rw [map_div₀, map_div₀, conj_ofReal, div_mul_eq_mul_div, div_mul_eq_mul_div, conj_mul',
        conj_mul', ← add_div, div_eq_iff h0]
      exact_mod_cast (Real.mul_self_sqrt hm0.le).symm
  refine ⟨a, b, hab, fun x hx => ?_⟩
  have h1 := norm_add_turn_sub_le (p₀ := p₀) hl hab x
  rw [mem_ball_zero_iff] at hx
  generalize p₀ + l • turn a b x = p at h1 ⊢
  have hp : ‖p - p₀‖ ≤ 2 * l := h1.trans (by nlinarith)
  have h2 {f : ℂ × ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f U)
      (hf' : ∀ q ∈ U, ‖iteratedFDeriv ℝ 1 f q‖ ≤ D) : ‖f p - f p₀‖ ≤ 2 * l * K := by
    calc _ ≤ D * ‖p - p₀‖ := by
          refine (convex_closedBall p₀ r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
            (fun q hq => ?_) (fun q hq => ?_) (mem_closedBall_self hr)
            (mem_closedBall_iff_norm.2 (hp.trans (by linarith)))
          · exact (hf.contDiffAt (h.isOpen.mem_nhds (hU hq))).differentiableAt (by simp)
          · rw [← norm_iteratedFDeriv_one]
            exact hf' q (hU hq)
      _ ≤ K * (2 * l) := by gcongr
      _ = _ := by ring
  have h3 := h2 h.contDiffOn_fst fun q hq => (h.norm_iteratedFDeriv_le q hq 1 (by norm_num)).1
  have h4 := h2 h.contDiffOn_snd fun q hq => (h.norm_iteratedFDeriv_le q hq 1 (by norm_num)).2
  have ha : ‖a‖ ≤ 1 := by nlinarith [norm_nonneg a, sq_nonneg ‖b‖]
  have hb : ‖b‖ ≤ 1 := by nlinarith [norm_nonneg b, sq_nonneg ‖a‖]
  have h5 {c d : ℂ} (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) {y z : ℂ} (hy : ‖y‖ ≤ 2 * l * K)
      (hz : ‖z‖ ≤ 2 * l * K) : ‖c * y‖ + ‖d * z‖ ≤ 4 * l * K := by
    rw [norm_mul, norm_mul]
    nlinarith [norm_nonneg y, norm_nonneg z]
  have h6 : ‖a * t p - b * s p‖ ≤ 4 * l * K := by
    rw [show a * t p - b * s p = a * (t p - t p₀) - b * (s p - s p₀) by linear_combination hsnd]
    exact (norm_sub_le _ _).trans (h5 ha hb h4 h3)
  have h7 : √m ≤ ‖conj a * s p + conj b * t p‖ + 4 * l * K := by
    have h8 : (√m : ℂ) = conj a * s p + conj b * t p -
        (conj a * (s p - s p₀) + conj b * (t p - t p₀)) := by linear_combination -hfst
    rw [← Real.norm_of_nonneg (Real.sqrt_nonneg m), ← norm_real, h8]
    exact (norm_sub_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans
      (h5 (by simpa using ha) (by simpa using hb) h3 h4)) _)
  have h8 : 84 * l * K ≤ √m := le_of_mul_le_mul_left (by linarith) (show 0 < K by positivity)
  linarith

/-- **Solutions for a large field** that varies are vortex sections in boxes of a fixed size. -/
theorem exists_box (D : ℝ) {r : ℝ} (hr : 0 < r) : ∃ K l : ℝ, 0 < K ∧ 0 < l ∧ ∀ κ, K ≤ κ →
    ∀ {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p₀ : ℂ × ℂ},
      IsThickSolution s t α β A D κ U → closedBall p₀ r ⊆ U → ∃ a b : ℂ, ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 ∧
      ∃ J L : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ,
        let φ := fun x => p₀ + l • turn a b x
        let u := fun x => firstPart s t α β (φ x)
        let A' := fun x => l • (A (φ x)).comp (turn a b)
        Set.MapsTo φ (ball 0 1) (ball p₀ r) ∧
        (∀ x y, turn a b (J x y) = fieldStructure s t (φ x) (turn a b y)) ∧
        (∀ x y, l • turn a b (L x y) = fieldFrame s t (φ x) y) ∧ IsNearlyStandard J K (ball 0 1) ∧
        IsVortexSection J K (2 * κ) (ball 0 1) u A' ∧ HasSmallTorsion J K (2 * κ) (ball 0 1) u A' ∧
        HasVortexTrace L K (2 * κ) (ball 0 1) u A' ∧ ∫ x in ball 0 1, ‖windingForm u A' x‖ ≤ K := by
  have hD := le_max_left 1 D
  obtain ⟨l, hl, hl1, hlr, hlD⟩ :
      ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ 4 * l ≤ r ∧ 84 * l * max 1 D ^ 2 ≤ 1 := by
    have h0 : 0 < 84 * max 1 D ^ 2 := by positivity
    refine ⟨min (min 1 (r / 4)) (1 / (84 * max 1 D ^ 2)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), ?_, ?_⟩
    · linarith [(min_le_left (min 1 (r / 4)) (1 / (84 * max 1 D ^ 2))).trans (min_le_right _ _)]
    · linarith [(le_div_iff₀ h0).1 (min_le_right (min 1 (r / 4)) (1 / (84 * max 1 D ^ 2)))]
  obtain ⟨D', hD'⟩ := exists_isThickSolution_comp_turn D hl
  obtain ⟨K, hK, h⟩ := exists_isVortexSection D' one_pos
  have hl2 : l ^ 2 ≤ 1 := pow_le_one₀ hl.le hl1
  have hK1 : K ≤ K / l ^ 2 := le_div_self hK.le (by positivity) hl2
  have hK2 : K / l ^ 2 ≤ 2 * K / l ^ 2 := by gcongr; linarith
  refine ⟨2 * K / l ^ 2, l, by positivity, hl, fun κ hκ U s t α β A p₀ hs hU => ?_⟩
  have hκ0 : 0 < 2 * κ := by linarith [show 0 < 2 * K / l ^ 2 by positivity]
  obtain ⟨a, b, hab, hst⟩ := hs.isVacuumOn.exists_turn hU hl hlr (le_max_right 1 D) hD hlD
  have h1 := fun x y => firstPart_comp_turn (l := l) (α := α) (β := β) (s := s) (t := t) hab p₀ x y
  have h2 := h (l ^ 2 * κ) ?_ (hD' p₀ hab hs) isOpen_ball isBounded_ball (fun x hx y hy => ?_) hst
  · rw [funext fun x => (h1 x 0).1, mul_left_comm] at h2
    obtain ⟨h3, h4, h5, h6, h7⟩ := h2
    refine ⟨a, b, hab, _, _, fun x hx => ?_, fun x y => (h1 x y).2.1, fun x y => ?_,
      h3.of_le (hK1.trans hK2), h4.of_mul hκ0 (by positivity) hl2 hK.le,
      (h5.of_mul hκ0 (by positivity) hl2 hK.le).of_le h4.contDiffOn.continuousOn hκ0
        (by positivity) hK2, (h6.of_mul hκ0 hl hl1 hK.le).of_le hκ0.le hK2,
      h7.trans (hK1.trans hK2)⟩
    · rw [mem_ball_zero_iff] at hx
      exact mem_ball_iff_norm.2 ((norm_add_turn_sub_le hl hab x).trans_lt (by nlinarith))
    · rw [smul_apply, map_smul, smul_inv_smul₀ hl.ne', (h1 x y).2.2]
  · rw [div_le_iff₀ (by positivity)] at hκ
    linarith
  · rw [mem_ball_zero_iff] at hx
    have h3 : ‖y‖ ≤ 2 := by
      linarith [norm_le_norm_add_norm_sub' y x, mem_closedBall_iff_norm.1 hy]
    exact hU (mem_closedBall_iff_norm.2 ((norm_add_turn_sub_le hl hab y).trans (by nlinarith)))

end SeibergWitten.MovingField

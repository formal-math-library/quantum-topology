import Canon.RepresentationTheory.Smooth.SLTwo.UnramifiedPrincipalSeries
import Canon.RepresentationTheory.Smooth.SLTwo.UnramifiedPrincipalSeries.Sanity
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms

open MeasureTheory Matrix Matrix.SpecialLinearGroup Metric
open scoped MatrixGroups Pointwise ENNReal NNReal

noncomputable section

namespace NT.Witnesses.RepresentationTheory.Smooth.SLTwo.UnramifiedPrincipalSeries

variable (p : ℕ) [Fact p.Prime]

/-- The Borel σ-algebra of `ℚ_p`. -/
instance padicMeasurableSpace : MeasurableSpace ℚ_[p] := borel _

instance padicBorelSpace : BorelSpace ℚ_[p] := ⟨rfl⟩

/-- The additive Haar measure `dx` on `ℚ_p`. -/
def haarQp : Measure ℚ_[p] := Measure.addHaar

instance : (haarQp p).IsAddHaarMeasure := by unfold haarQp; infer_instance

instance : (haarQp p).Regular := by unfold haarQp; infer_instance

theorem one_lt_p : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

theorem haarQp_closedBall_pos (r : ℝ) (hr : 0 < r) : 0 < haarQp p (closedBall 0 r) :=
  (IsUltrametricDist.isOpen_closedBall _ hr.ne').measure_pos _ ⟨0, by simp [hr.le]⟩

theorem haarQp_closedBall_lt_top (r : ℝ) : haarQp p (closedBall 0 r) < ∞ :=
  (isCompact_closedBall _ _).measure_lt_top

/-- `ℤ_p` is the disjoint union of the `p` balls `i + pℤ_p`, `0 ≤ i < p`. -/
theorem haarQp_closedBall_one :
    haarQp p (closedBall 0 1) = p * haarQp p (closedBall 0 (p : ℝ)⁻¹) := by
  have hp := one_lt_p p
  have hcov : closedBall (0 : ℚ_[p]) 1 = ⋃ i : Fin p, closedBall ((i : ℕ) : ℚ_[p]) (p : ℝ)⁻¹ := by
    ext x
    simp only [mem_closedBall, Set.mem_iUnion, dist_eq_norm, sub_zero]
    constructor
    · intro hx
      obtain ⟨n, hn, hm⟩ := PadicInt.exists_mem_range (⟨x, hx⟩ : ℤ_[p])
      refine ⟨⟨n, hn⟩, ?_⟩
      have h1 : ‖(⟨x, hx⟩ - n : ℤ_[p])‖ < 1 := (PadicInt.mem_nonunits).1 hm
      have h1' : ‖x - n‖ < 1 := by
        have e : ((⟨x, hx⟩ - n : ℤ_[p]) : ℚ_[p]) = x - n := by rfl
        rw [← e]; exact h1
      have h2 : ‖x - n‖ < (p : ℝ) ^ ((-1 : ℤ) + 1) := by simpa using h1'
      simpa using (Padic.norm_le_pow_iff_norm_lt_pow_add_one _ _).2 h2
    · rintro ⟨i, hi⟩
      calc ‖x‖ = ‖(x - (i : ℕ)) + ((i : ℕ) : ℚ_[p])‖ := by ring_nf
        _ ≤ max ‖x - (i : ℕ)‖ ‖((i : ℕ) : ℚ_[p])‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ 1 := max_le (hi.trans (inv_le_one_of_one_le₀ hp.le)) (by
            simpa using Padic.norm_int_le_one ((i : ℕ) : ℤ))
  have hdisj : Pairwise fun i j : Fin p =>
      Disjoint (closedBall ((i : ℕ) : ℚ_[p]) (p : ℝ)⁻¹)
        (closedBall ((j : ℕ) : ℚ_[p]) (p : ℝ)⁻¹) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hi hj
    rw [mem_closedBall] at hi hj
    have hle : ‖((i : ℕ) : ℚ_[p]) - (j : ℕ)‖ ≤ (p : ℝ)⁻¹ := by
      rw [← dist_eq_norm]
      exact (IsUltrametricDist.dist_triangle_max _ x _).trans
        (max_le (by rw [dist_comm]; exact hi) hj)
    have hlt : ‖(((i : ℕ) - (j : ℕ) : ℤ) : ℚ_[p])‖ < 1 := by
      push_cast; exact hle.trans_lt (inv_lt_one_of_one_lt₀ hp)
    rw [Padic.norm_intCast_lt_one_iff] at hlt
    have hi' := i.2; have hj' := j.2
    have : ((i : ℕ) : ℤ) - (j : ℕ) = 0 := by
      rcases hlt with ⟨c, hc⟩
      have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      rcases lt_trichotomy c 0 with h | h | h
      · have : c ≤ -1 := by omega
        nlinarith
      · simp [hc, h]
      · have : 1 ≤ c := by omega
        nlinarith
    exact hij (Fin.ext (by omega))
  rw [hcov, measure_iUnion hdisj (fun _ => measurableSet_closedBall), tsum_fintype]
  simp [Measure.addHaar_closedBall_center]

/-- `c • closedBall 0 r = closedBall 0 (|c| r)`. -/
theorem units_smul_closedBall (c : ℚ_[p]ˣ) {r : ℝ} (hr : 0 ≤ r) :
    c • closedBall (0 : ℚ_[p]) r = closedBall 0 (‖(c : ℚ_[p])‖ * r) := by
  have h := smul_closedBall (c : ℚ_[p]) (0 : ℚ_[p]) hr
  rw [smul_zero] at h
  rw [← h]; rfl

open UnramifiedPrincipalSeriesSanity in
/-- `Δ(p) = p⁻¹`. -/
theorem distribHaarChar_pUnit : distribHaarChar ℚ_[p] (pUnit p) = (p : ℝ≥0)⁻¹ := by
  refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := haarQp p) (s := closedBall 0 1)
    (haarQp_closedBall_pos p 1 one_pos).ne' (haarQp_closedBall_lt_top p 1).ne ?_
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [units_smul_closedBall _ _ zero_le_one, norm_pUnit, mul_one, haarQp_closedBall_one,
    ENNReal.coe_inv (by exact_mod_cast (Fact.out : p.Prime).ne_zero), ENNReal.coe_natCast,
    ENNReal.inv_mul_cancel_left hp0 (ENNReal.natCast_ne_top p)]

open UnramifiedPrincipalSeriesSanity in
/-- `vol(closedBall 0 pⁿ) = pⁿ vol(ℤ_p)`. -/
theorem haarQp_closedBall_zpow (n : ℤ) :
    haarQp p (closedBall 0 ((p : ℝ) ^ n)) = ((p : ℝ≥0) ^ n : ℝ≥0) * haarQp p (closedBall 0 1) := by
  have h := distribHaarChar_mul (haarQp p) ((pUnit p) ^ (-n)) (closedBall 0 1)
  have hn : ‖(((pUnit p) ^ (-n) : ℚ_[p]ˣ) : ℚ_[p])‖ = (p : ℝ) ^ n := by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, norm_pUnit, _root_.inv_zpow', neg_neg]
  rw [units_smul_closedBall _ _ zero_le_one, hn, mul_one, map_zpow, distribHaarChar_pUnit,
    _root_.inv_zpow', neg_neg] at h
  exact h.symm

/-- The Haar character of `ℚ_p` is the norm: `vol(c • S) = |c| vol(S)`. -/
theorem distribHaarChar_padic (c : ℚ_[p]ˣ) : distribHaarChar ℚ_[p] c = ‖(c : ℚ_[p])‖₊ := by
  refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := haarQp p) (s := closedBall 0 1)
    (haarQp_closedBall_pos p 1 one_pos).ne' (haarQp_closedBall_lt_top p 1).ne ?_
  have hc := Padic.norm_eq_zpow_neg_valuation c.ne_zero
  have hc' : ‖(c : ℚ_[p])‖₊ = (p : ℝ≥0) ^ (-(c : ℚ_[p]).valuation) := by
    ext; simp [hc]
  rw [units_smul_closedBall _ _ zero_le_one, mul_one, hc, haarQp_closedBall_zpow, hc']

/-- `d(cx) = |c| dx`. -/
theorem map_mul_left_haarQp (c : ℚ_[p]ˣ) :
    Measure.map (Homeomorph.mulLeft₀ (c : ℚ_[p]) c.ne_zero).toMeasurableEquiv (haarQp p) =
      ((‖(c : ℚ_[p])‖₊⁻¹ : ℝ≥0) : ℝ≥0∞) • haarQp p := by
  ext S hS
  rw [MeasurableEquiv.map_apply, Measure.smul_apply, smul_eq_mul]
  have e : (Homeomorph.mulLeft₀ (c : ℚ_[p]) c.ne_zero).toMeasurableEquiv ⁻¹' S = c⁻¹ • S := by
    ext x
    change (c : ℚ_[p]) * x ∈ S ↔ _
    rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv, Units.smul_def, smul_eq_mul]
  rw [e, ← distribHaarChar_mul, map_inv, distribHaarChar_padic]

/-- `∫ h(cx) dx = |c|⁻¹ ∫ h(x) dx`. -/
theorem integral_comp_mul_left_haarQp (c : ℚ_[p]ˣ) (h : ℚ_[p] → ℂ) :
    ∫ x, h (c * x) ∂haarQp p = (‖(c : ℚ_[p])‖⁻¹ : ℝ) • ∫ x, h x ∂haarQp p := by
  have := integral_map_equiv (μ := haarQp p)
    (Homeomorph.mulLeft₀ (c : ℚ_[p]) c.ne_zero).toMeasurableEquiv h
  rw [map_mul_left_haarQp, integral_smul_measure] at this
  refine this.symm.trans ?_
  simp

/-- The ball `|x| ≤ pⁿ`. -/
def ballPow (n : ℕ) : Set ℚ_[p] := closedBall 0 ((p : ℝ) ^ (n : ℤ))

/-- The weight `p^{2-2n}` of `ballPow n` in the majorant. -/
def ballWeight (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((p : ℝ) ^ ((2 : ℤ) - 2 * n))

theorem summable_ballWeight : Summable fun n : ℕ => (p : ℝ) ^ ((2 : ℤ) - n) := by
  have hp := one_lt_p p
  have h := (summable_geometric_of_lt_one (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ p))
    (inv_lt_one_of_one_lt₀ hp)).mul_left ((p : ℝ) ^ 2)
  refine h.congr fun n => ?_
  rw [zpow_sub₀ (by positivity), inv_pow, zpow_natCast, zpow_ofNat, div_eq_mul_inv]

theorem le_tsum_ballWeight (x : ℚ_[p]) :
    ENNReal.ofReal (((max 1 ‖x‖) ^ 2)⁻¹) ≤
      ∑' n, (ballPow p n).indicator (fun _ => ballWeight p n) x := by
  have hp := one_lt_p p
  by_cases hx : ‖x‖ ≤ 1
  · refine le_trans ?_ (ENNReal.le_tsum 0)
    rw [Set.indicator_of_mem (by simpa [ballPow] using hx), ballWeight]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [max_eq_left hx]
    simp only [one_pow, inv_one, CharP.cast_eq_zero, mul_zero, sub_zero]
    exact one_le_zpow₀ hp.le (by norm_num)
  · have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    set m := -x.valuation
    have hm : ‖x‖ = (p : ℝ) ^ m := Padic.norm_eq_zpow_neg_valuation hx0
    have hm0 : 0 < m := (one_lt_zpow_iff_right₀ hp).1 (hm ▸ not_le.1 hx)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = m := ⟨m.toNat, Int.toNat_of_nonneg hm0.le⟩
    refine le_trans ?_ (ENNReal.le_tsum n)
    rw [Set.indicator_of_mem (by simp [ballPow, hn, hm]), ballWeight]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [max_eq_right (not_le.1 hx).le, hm, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_neg, hn]
    exact zpow_le_zpow_right₀ hp.le (by push_cast; linarith)

theorem lintegral_ballWeight (n : ℕ) :
    ∫⁻ x, (ballPow p n).indicator (fun _ => ballWeight p n) x ∂haarQp p =
      ENNReal.ofReal ((p : ℝ) ^ ((2 : ℤ) - n)) * haarQp p (closedBall 0 1) := by
  rw [ballPow, lintegral_indicator_const measurableSet_closedBall, haarQp_closedBall_zpow,
    ballWeight, ← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (zpow_nonneg (Nat.cast_nonneg _) _)]
  congr 1
  push_cast
  rw [← zpow_add₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)]
  ring_nf

/-- `max(1, |x|)⁻²` is integrable on `ℚ_p`. -/
theorem integrable_majorant :
    Integrable (fun x : ℚ_[p] => ((max 1 ‖x‖) ^ 2)⁻¹) (haarQp p) := by
  have hc : Continuous fun x : ℚ_[p] => ((max 1 ‖x‖) ^ 2)⁻¹ :=
    ((continuous_const.max continuous_norm).pow 2).inv₀ fun x =>
      pow_ne_zero _ (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
  refine ⟨hc.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun x => inv_nonneg.2 (sq_nonneg _))]
  calc ∫⁻ x, ENNReal.ofReal (((max 1 ‖x‖) ^ 2)⁻¹) ∂haarQp p
      ≤ ∫⁻ x, ∑' n, (ballPow p n).indicator (fun _ => ballWeight p n) x ∂haarQp p :=
        lintegral_mono fun x => le_tsum_ballWeight p x
    _ = ∑' n : ℕ, ENNReal.ofReal ((p : ℝ) ^ ((2 : ℤ) - n)) * haarQp p (closedBall 0 1) := by
        have hm : ∀ n, AEMeasurable
            (fun x => (ballPow p n).indicator (fun _ => ballWeight p n) x) (haarQp p) :=
          fun n => (measurable_const.indicator measurableSet_closedBall).aemeasurable
        rw [lintegral_tsum hm]
        simp_rw [lintegral_ballWeight]
    _ < ∞ := by
        rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
          (summable_ballWeight p)]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (haarQp_closedBall_lt_top p 1)

open UnramifiedPrincipalSeriesSanity

/-- `n⁻(t) = (1 0; t 1)`. -/
def lowerUnipotent (t : ℚ_[p]) : SL(2, ℚ_[p]) := ⟨!![1, 0; t, 1], by simp⟩

theorem coe_lowerUnipotent (t : ℚ_[p]) :
    ((lowerUnipotent p t : SL(2, ℚ_[p])) : Matrix (Fin 2) (Fin 2) ℚ_[p]) = !![1, 0; t, 1] := rfl

theorem lowerUnipotent_zero : lowerUnipotent p 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [coe_lowerUnipotent]

theorem lowerUnipotent_inv (t : ℚ_[p]) : (lowerUnipotent p t)⁻¹ = lowerUnipotent p (-t) := by
  refine inv_eq_of_mul_eq_one_right ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [coe_lowerUnipotent, mul_apply, Fin.sum_univ_two]

theorem continuous_lowerUnipotent : Continuous (lowerUnipotent p) := by
  refine continuous_induced_rng.2 (continuous_matrix fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

theorem continuous_upperUnipotent :
    Continuous fun x : ℚ_[p] => upperUnipotentHom ℚ_[p] (.ofAdd x) := by
  refine continuous_induced_rng.2 (continuous_matrix fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- `b(x) = w n(x) n⁻(x⁻¹)⁻¹`. -/
def bigCellBorel (x : ℚ_[p]) : SL(2, ℚ_[p]) :=
  casselmanWeylElement ℚ_[p] * upperUnipotentHom ℚ_[p] (.ofAdd x) * (lowerUnipotent p x⁻¹)⁻¹

theorem bigCellBorel_mem (x : ℚ_[p]) (hx : x ≠ 0) : bigCellBorel p x ∈ borelSubgroup ℚ_[p] := by
  show (bigCellBorel p x) 1 0 = 0
  simp [bigCellBorel, lowerUnipotent_inv, mul_apply, Fin.sum_univ_two, coe_casselmanWeylElement,
    coe_upperUnipotentHom, coe_lowerUnipotent, hx]

theorem bigCellBorel_apply_zero_zero (x : ℚ_[p]) : (bigCellBorel p x) 0 0 = -x⁻¹ := by
  simp [bigCellBorel, lowerUnipotent_inv, mul_apply, Fin.sum_univ_two, coe_casselmanWeylElement,
    coe_upperUnipotentHom, coe_lowerUnipotent]

/-- The inducing character of `I_s`, applied. -/
theorem twist_apply (t : ℂ) (b : borelSubgroup ℚ_[p]) (z : ℂ) :
    Representation.twist (Representation.trivial ℂ _ ℂ)
      ((modulusPow ℚ_[p] t).comp (borelTorusPart ℚ_[p])) b z =
      (modulusPow ℚ_[p] t (borelTorusPart ℚ_[p] b) : ℂ) * z := by
  simp [Representation.twist]

theorem cpow_one_add_one (r : ℝ) : ((r : ℂ) ^ ((1 : ℂ) + 1)) = ((r ^ 2 : ℝ) : ℂ) := by
  rw [one_add_one_eq_two, Complex.cpow_ofNat]; push_cast; rfl

/-- The hypotheses on `f` in one piece of `Ind_P^G ν²` (`s = 1`), for a compact open `K₀`. -/
structure InPiece (K₀ : Subgroup SL(2, ℚ_[p])) (f : SL(2, ℚ_[p]) → ℂ) : Prop where
  left : ∀ (b : borelSubgroup ℚ_[p]) g, f (b * g) =
    Representation.twist (Representation.trivial ℂ _ ℂ)
      ((modulusPow ℚ_[p] (1 + 1)).comp (borelTorusPart ℚ_[p])) b (f g)
  right : ∀ g, ∀ k ∈ K₀, f (g * k) = f g

theorem InPiece.continuous {K₀ : Subgroup SL(2, ℚ_[p])} (hK : IsOpen (K₀ : Set SL(2, ℚ_[p])))
    {f : SL(2, ℚ_[p]) → ℂ} (hf : InPiece p K₀ f) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun g => ?_
  have hn : {y | g⁻¹ * y ∈ K₀} ∈ nhds g :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
      (hK.mem_nhds (by simp))
  refine (continuousAt_const (y := f g)).congr (Filter.eventually_of_mem hn fun y hy => ?_)
  have := hf.right g _ hy
  rw [mul_inv_cancel_left] at this
  exact this.symm

/-- `f(w n(x) g) = |x|⁻² f(g)` for `|x|` large. -/
theorem InPiece.eventually {K₀ : Subgroup SL(2, ℚ_[p])} (hK : IsOpen (K₀ : Set SL(2, ℚ_[p])))
    {f : SL(2, ℚ_[p]) → ℂ} (hf : InPiece p K₀ f) (g : SL(2, ℚ_[p])) :
    ∃ R, 1 ≤ R ∧ ∀ x : ℚ_[p], R < ‖x‖ →
      f (casselmanWeylElement ℚ_[p] * upperUnipotentHom ℚ_[p] (.ofAdd x) * g) =
        (((‖x‖ ^ 2)⁻¹ : ℝ) : ℂ) * f g := by
  have hc : Continuous fun t => g⁻¹ * lowerUnipotent p t * g :=
    (continuous_const.mul (continuous_lowerUnipotent p)).mul continuous_const
  have hn : {t | g⁻¹ * lowerUnipotent p t * g ∈ K₀} ∈ nhds (0 : ℚ_[p]) :=
    hc.continuousAt.preimage_mem_nhds (hK.mem_nhds (by simp [lowerUnipotent_zero]))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hn
  refine ⟨max 1 ε⁻¹, le_max_left _ _, fun x hx => ?_⟩
  have hx0 : x ≠ 0 :=
    norm_pos_iff.1 (lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hx.le))
  have hxε : x⁻¹ ∈ ball (0 : ℚ_[p]) ε := by
    rw [mem_ball_zero_iff, norm_inv]
    exact inv_lt_of_inv_lt₀ hε (lt_of_le_of_lt (le_max_right _ _) hx)
  have hk := hball hxε
  have e : casselmanWeylElement ℚ_[p] * upperUnipotentHom ℚ_[p] (.ofAdd x) * g =
      (⟨bigCellBorel p x, bigCellBorel_mem p x hx0⟩ : borelSubgroup ℚ_[p]) *
        (g * (g⁻¹ * lowerUnipotent p x⁻¹ * g)) := by
    simp [bigCellBorel, mul_assoc]
  rw [e, hf.left, hf.right _ _ hk, twist_apply, modulusPow_apply, borelTorusPart_apply]
  simp only [bigCellBorel_apply_zero_zero, norm_neg, norm_inv]
  rw [cpow_one_add_one, inv_pow]

/-- `x ↦ f(w n(x) g)` is integrable for `f` in one piece of `I_1`. -/
theorem InPiece.integrable {K₀ : Subgroup SL(2, ℚ_[p])} (hK : IsOpen (K₀ : Set SL(2, ℚ_[p])))
    {f : SL(2, ℚ_[p]) → ℂ} (hf : InPiece p K₀ f) (g : SL(2, ℚ_[p])) :
    Integrable (fun x => f (casselmanWeylElement ℚ_[p] * upperUnipotentHom ℚ_[p] (.ofAdd x) * g))
      (haarQp p) := by
  obtain ⟨R, hR, hfR⟩ := hf.eventually p hK g
  have hcont : Continuous fun x =>
      f (casselmanWeylElement ℚ_[p] * upperUnipotentHom ℚ_[p] (.ofAdd x) * g) :=
    (hf.continuous p hK).comp ((continuous_const.mul (continuous_upperUnipotent p)).mul
      continuous_const)
  have h1 : IntegrableOn
      (fun x => f (casselmanWeylElement ℚ_[p] * upperUnipotentHom ℚ_[p] (.ofAdd x) * g))
      (closedBall 0 R) (haarQp p) :=
    hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  have h2 : IntegrableOn
      (fun x => f (casselmanWeylElement ℚ_[p] * upperUnipotentHom ℚ_[p] (.ofAdd x) * g))
      (closedBall 0 R)ᶜ (haarQp p) := by
    refine IntegrableOn.congr_fun ((integrable_majorant p).ofReal.mul_const (f g)).integrableOn
      (fun x hx => ?_) measurableSet_closedBall.compl
    have hx' : R < ‖x‖ := by simpa using hx
    rw [hfR x hx', max_eq_right (hR.trans hx'.le)]
    norm_cast
  rw [← integrableOn_univ, ← Set.union_compl_self (closedBall (0 : ℚ_[p]) R)]
  exact h1.union h2

/-- Every `f ∈ I_1` gives an integrable `x ↦ f(w n(x) g)`. -/
theorem integrable_of_mem {f : SL(2, ℚ_[p]) → ℂ} (hf : f ∈ principalSeriesSpace ℚ_[p] 1)
    (g : SL(2, ℚ_[p])) :
    Integrable (fun x => f (casselmanWeylElement ℚ_[p] * upperUnipotentHom ℚ_[p] (.ofAdd x) * g))
      (haarQp p) := by
  refine Submodule.iSup_induction _ (motive := fun f : SL(2, ℚ_[p]) → ℂ => Integrable
    (fun x => f (casselmanWeylElement ℚ_[p] * upperUnipotentHom ℚ_[p] (.ofAdd x) * g))
      (haarQp p)) hf
    (fun K f hf => InPiece.integrable p K.2.2 ⟨hf.1, hf.2⟩ g) ?_ fun f₁ f₂ h₁ h₂ => h₁.add h₂
  simp

/-- `w n(x) b = diag(a⁻¹, a) w n(a⁻²x + a⁻¹β)` for `b = (a β; 0 a⁻¹)`. -/
theorem wn_mul_borel (b : borelSubgroup ℚ_[p]) (x : ℚ_[p]) :
    casselmanWeylElement ℚ_[p] * upperUnipotentHom ℚ_[p] (.ofAdd x) * (b : SL(2, ℚ_[p])) =
      diagUnits ℚ_[p] (borelTorusPart ℚ_[p] b)⁻¹ *
        (casselmanWeylElement ℚ_[p] * upperUnipotentHom ℚ_[p]
        (.ofAdd (((b : SL(2, ℚ_[p])) 0 0)⁻¹ ^ 2 * x +
          ((b : SL(2, ℚ_[p])) 0 0)⁻¹ * (b : SL(2, ℚ_[p])) 0 1))) := by
  have h10 : (b : SL(2, ℚ_[p])) 1 0 = 0 := b.2
  have hd := borel_mul_diag b.2
  have ha : (b : SL(2, ℚ_[p])) 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hd
  have h11 : (b : SL(2, ℚ_[p])) 1 1 = ((b : SL(2, ℚ_[p])) 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hd
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [mul_apply, Fin.sum_univ_two, coe_casselmanWeylElement, coe_upperUnipotentHom,
      coe_diagUnits, h10, h11, borelTorusPart_apply] <;> field_simp <;> ring

/-- `∫ f(w n(x) b g) dx = ∫ f(w n(x) g) dx` for `f ∈ I_1`: `ν²(a⁻¹) |a|² = 1`. -/
theorem integral_borel_mul {f : SL(2, ℚ_[p]) → ℂ} (hf : f ∈ principalSeriesSpace ℚ_[p] 1)
    (b : borelSubgroup ℚ_[p]) (g : SL(2, ℚ_[p])) :
    ∫ x, f (casselmanWeylElement ℚ_[p] * upperUnipotentHom ℚ_[p] (.ofAdd x) * (b * g)) ∂haarQp p =
      ∫ x, f (casselmanWeylElement ℚ_[p] * upperUnipotentHom ℚ_[p] (.ofAdd x) * g) ∂haarQp p := by
  set u := borelTorusPart ℚ_[p] b
  set a := (b : SL(2, ℚ_[p])) 0 0
  set h := fun y : ℚ_[p] => f (casselmanWeylElement ℚ_[p] * upperUnipotentHom ℚ_[p] (.ofAdd y) * g)
  have hu : (u : ℚ_[p]) = a := rfl
  have key : ∀ x, f (casselmanWeylElement ℚ_[p] * upperUnipotentHom ℚ_[p] (.ofAdd x) * (b * g)) =
      (modulusPow ℚ_[p] (1 + 1) u⁻¹ : ℂ) *
        (fun y => h (y + a⁻¹ * (b : SL(2, ℚ_[p])) 0 1)) (((u⁻¹ ^ 2 : ℚ_[p]ˣ) : ℚ_[p]) * x) := by
    intro x
    have e := principalSeriesSpace_apply_mul hf
      ⟨diagUnits ℚ_[p] u⁻¹, diagUnits_mem_borelSubgroup _⟩
      (casselmanWeylElement ℚ_[p] * upperUnipotentHom ℚ_[p] (.ofAdd (a⁻¹ ^ 2 * x +
        a⁻¹ * (b : SL(2, ℚ_[p])) 0 1)) * g)
    rw [borelTorusPart_diagUnits] at e
    rw [← mul_assoc, wn_mul_borel, mul_assoc]
    refine e.trans ?_
    simp only [h, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, hu]
  rw [integral_congr_ae (Filter.Eventually.of_forall key), integral_const_mul,
    integral_comp_mul_left_haarQp p (u⁻¹ ^ 2) (fun y => h (y + a⁻¹ * (b : SL(2, ℚ_[p])) 0 1)),
    integral_add_right_eq_self (μ := haarQp p) h]
  rw [modulusPow_apply, cpow_one_add_one, Complex.real_smul, ← mul_assoc]
  have ha : a ≠ 0 := u.ne_zero
  convert one_mul _ using 2
  simp only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, hu, norm_pow, norm_inv]
  have : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 ha)
  push_cast
  field_simp

/-- `T f(g) = ∫ f(w n(x) g) dx`. -/
def opFun (f : SL(2, ℚ_[p]) → ℂ) (g : SL(2, ℚ_[p])) : ℂ :=
  ∫ x, f (casselmanWeylElement ℚ_[p] * upperUnipotentHom ℚ_[p] (.ofAdd x) * g) ∂haarQp p

theorem opFun_mem {f : SL(2, ℚ_[p]) → ℂ} (hf : f ∈ principalSeriesSpace ℚ_[p] 1) :
    opFun p f ∈ principalSeriesSpace ℚ_[p] (-1) := by
  suffices h : (∀ g, Integrable (fun x => f (casselmanWeylElement ℚ_[p] *
      upperUnipotentHom ℚ_[p] (.ofAdd x) * g)) (haarQp p)) ∧
      opFun p f ∈ principalSeriesSpace ℚ_[p] (-1) from h.2
  refine Submodule.iSup_induction _ (motive := fun f : SL(2, ℚ_[p]) → ℂ =>
    (∀ g, Integrable (fun x => f (casselmanWeylElement ℚ_[p] *
      upperUnipotentHom ℚ_[p] (.ofAdd x) * g)) (haarQp p)) ∧
      opFun p f ∈ principalSeriesSpace ℚ_[p] (-1)) hf (fun K f hf => ?_) ?_ ?_
  · have hI : f ∈ principalSeriesSpace ℚ_[p] 1 := Submodule.mem_iSup_of_mem K hf
    refine ⟨InPiece.integrable p K.2.2 ⟨hf.1, hf.2⟩, Submodule.mem_iSup_of_mem K ⟨fun b g => ?_,
      fun g k hk => ?_⟩⟩
    · rw [twist_apply]
      simp only [opFun]
      rw [integral_borel_mul p hI, neg_add_cancel, modulusPow_apply, Complex.cpow_zero, one_mul]
    · simp only [opFun]
      congr 1; funext x
      rw [← mul_assoc, hf.2 _ k hk]
  · refine ⟨fun g => by simp, ?_⟩
    have : opFun p 0 = 0 := by funext g; simp [opFun]
    rw [this]; exact zero_mem _
  · rintro f₁ f₂ ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩
    refine ⟨fun g => (h₁ g).add (h₂ g), ?_⟩
    have : opFun p (f₁ + f₂) = opFun p f₁ + opFun p f₂ := by
      funext g; exact integral_add (h₁ g) (h₂ g)
    rw [this]; exact add_mem h₁' h₂'

/-- `T_{w,1}` as a linear map `I_1 → I_{-1}`. -/
def opLinear : principalSeriesSpace ℚ_[p] 1 →ₗ[ℂ] principalSeriesSpace ℚ_[p] (-1) where
  toFun f := ⟨opFun p f.1, opFun_mem p f.2⟩
  map_add' f₁ f₂ := Subtype.ext <| funext fun g =>
    integral_add (integrable_of_mem p f₁.2 g) (integrable_of_mem p f₂.2 g)
  map_smul' c _ := Subtype.ext <| funext fun _ => integral_const_mul c _

/-- `T_{w,1}` as a `G`-morphism `I_1 → I_{-1}`. -/
def opIntertwining :
    (principalSeries ℚ_[p] 1).IntertwiningMap (principalSeries ℚ_[p] (-1)) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap (principalSeries ℚ_[p] 1)
    (principalSeries ℚ_[p] (-1)) (opLinear p) fun h f => Subtype.ext <| funext fun g => by
    change ∫ x, (f : SL(2, ℚ_[p]) → ℂ)
      (casselmanWeylElement ℚ_[p] * upperUnipotentHom ℚ_[p] (.ofAdd x) * g * h) ∂haarQp p =
      ∫ x, (f : SL(2, ℚ_[p]) → ℂ) (casselmanWeylElement ℚ_[p] *
        upperUnipotentHom ℚ_[p] (.ofAdd x) * (g * h)) ∂haarQp p
    simp only [mul_assoc]

theorem opIntertwining_apply (f : principalSeriesSpace ℚ_[p] 1) (g : SL(2, ℚ_[p])) :
    (opIntertwining p f : SL(2, ℚ_[p]) → ℂ) g = opFun p f g := rfl

theorem modulusPow_one_ne : modulusPow ℚ_[p] 1 ≠ modulusPow ℚ_[p] (-1) := by
  intro h
  have e := congrArg (fun χ : ℚ_[p]ˣ →* ℂˣ => (χ (pUnit p) : ℂ)) h
  simp only [modulusPow_apply, norm_pUnit, Complex.cpow_one, Complex.cpow_neg_one] at e
  have hp := one_lt_p p
  have e' : ((p : ℝ)⁻¹ : ℝ) = ((p : ℝ)⁻¹)⁻¹ := by exact_mod_cast e
  rw [inv_inv] at e'
  have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  linarith

/-- The standard intertwining operator `T_{w,1} : I_1 → I_{-1}` over `ℚ_p`, `dx` Haar. -/
def standardIntertwiningOperatorQp : StandardIntertwiningOperator ℚ_[p] (haarQp p) 1 where
  regular := modulusPow_one_ne p
  toIntertwiningMap := opIntertwining p
  apply_one f _ := by
    rw [opIntertwining_apply, opFun, bigCellFunctional]
    simp only [mul_one]

theorem continuous_entry (i j : Fin 2) : Continuous fun g : SL(2, ℚ_[p]) => g i j :=
  (continuous_apply_apply i j).comp continuous_subtype_val

theorem isOpen_iwahori : IsOpen (iwahoriSubgroup ℚ_[p] : Set SL(2, ℚ_[p])) := by
  have e : (iwahoriSubgroup ℚ_[p] : Set SL(2, ℚ_[p])) =
      (⋂ i, ⋂ j, (fun g : SL(2, ℚ_[p]) => g i j) ⁻¹' closedBall 0 1) ∩
        (fun g : SL(2, ℚ_[p]) => g 1 0) ⁻¹' ball 0 1 := by
    ext g; simp [iwahoriSubgroup]
  rw [e]
  exact (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (IsUltrametricDist.isOpen_closedBall _ one_ne_zero).preimage (continuous_entry p i j)).inter
    (isOpen_ball.preimage (continuous_entry p 1 0))

theorem isCompact_iwahori : IsCompact (iwahoriSubgroup ℚ_[p] : Set SL(2, ℚ_[p])) := by
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin 2 =>
      Set.pi Set.univ fun _ : Fin 2 => closedBall (0 : ℚ_[p]) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  have hS : IsCompact ({M | ∀ i j, ‖M i j‖ ≤ 1} ∩ (fun M => M 1 0) ⁻¹' ball 0 1 :
      Set (Matrix (Fin 2) (Fin 2) ℚ_[p])) := by
    refine hK.of_isClosed_subset ?_ fun M hM => Set.mem_univ_pi.2 fun i =>
      Set.mem_univ_pi.2 fun j => by simpa using hM.1 i j
    refine IsClosed.inter ?_ ((IsUltrametricDist.isClosed_ball _ _).preimage
      (continuous_apply_apply 1 0))
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le (continuous_norm.comp (continuous_apply_apply i j)) continuous_const
  have := (Matrix.SpecialLinearGroup.isClosedEmbedding_val).isCompact_preimage hS
  have e : ((↑) : SL(2, ℚ_[p]) → Matrix (Fin 2) (Fin 2) ℚ_[p]) ⁻¹'
      ({M | ∀ i j, ‖M i j‖ ≤ 1} ∩ (fun M => M 1 0) ⁻¹' ball 0 1) =
        ((iwahoriSubgroup ℚ_[p] : Subgroup SL(2, ℚ_[p])) : Set SL(2, ℚ_[p])) := by
    ext g; simp [iwahoriSubgroup]; rfl
  exact e ▸ this

theorem iwahori_norm_diag {k : SL(2, ℚ_[p])} (hk : k ∈ iwahoriSubgroup ℚ_[p]) :
    ‖k 0 0‖ = 1 ∧ ‖k 1 1‖ = 1 := by
  have h : ∀ i j, ‖k i j‖ ≤ 1 := hk.1
  have h10 : ‖k 1 0‖ < 1 := hk.2
  have hdet : k 0 0 * k 1 1 + -(k 0 1 * k 1 0) = 1 := by
    rw [← sub_eq_add_neg, ← det_fin_two]; exact k.2
  have hsmall : ‖-(k 0 1 * k 1 0)‖ < 1 := by
    rw [norm_neg, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (h 0 1)).trans_lt h10
  have hprod : 1 ≤ ‖k 0 0‖ * ‖k 1 1‖ := by
    by_contra hlt
    rw [not_le, ← norm_mul] at hlt
    have := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hlt hsmall)
    rw [hdet, norm_one] at this
    exact lt_irrefl _ this
  have h0 := h 0 0; have h1 := h 1 1
  have n0 := norm_nonneg (k 0 0); have n1 := norm_nonneg (k 1 1)
  constructor <;> nlinarith

theorem mul_apply_one_zero (g k : SL(2, ℚ_[p])) : (g * k) 1 0 = g 1 0 * k 0 0 + g 1 1 * k 1 0 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two]

theorem mul_apply_one_one (g k : SL(2, ℚ_[p])) : (g * k) 1 1 = g 1 0 * k 0 1 + g 1 1 * k 1 1 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two]

theorem bottom_row_ne (g : SL(2, ℚ_[p])) (hc : g 1 0 = 0) : g 1 1 ≠ 0 := by
  intro hd
  have := g.2
  rw [det_fin_two] at this
  simp [hc, hd] at this

/-- Right translation by `B` preserves the two Iwahori cells `|c| < |d|` and `|d| ≤ |c|`. -/
theorem row_iwahori (g : SL(2, ℚ_[p])) {k : SL(2, ℚ_[p])} (hk : k ∈ iwahoriSubgroup ℚ_[p]) :
    (‖g 1 0‖ < ‖g 1 1‖ → ‖(g * k) 1 0‖ < ‖(g * k) 1 1‖ ∧ ‖(g * k) 1 1‖ = ‖g 1 1‖) ∧
      (‖g 1 1‖ ≤ ‖g 1 0‖ → ‖(g * k) 1 1‖ ≤ ‖(g * k) 1 0‖ ∧ ‖(g * k) 1 0‖ = ‖g 1 0‖) := by
  have h : ∀ i j, ‖k i j‖ ≤ 1 := hk.1
  have h10 : ‖k 1 0‖ < 1 := hk.2
  obtain ⟨n00, n11⟩ := iwahori_norm_diag p hk
  rw [mul_apply_one_zero, mul_apply_one_one]
  constructor
  · intro hcd
    have hd : 0 < ‖g 1 1‖ := (norm_nonneg _).trans_lt hcd
    have e : ‖g 1 0 * k 0 1 + g 1 1 * k 1 1‖ = ‖g 1 1‖ := by
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm, norm_mul, norm_mul, n11, mul_one,
        max_eq_right]
      · exact (mul_le_of_le_one_right (norm_nonneg _) (h 0 1)).trans hcd.le
      · rw [norm_mul, norm_mul, n11, mul_one]
        exact ((mul_le_of_le_one_right (norm_nonneg _) (h 0 1)).trans_lt hcd).ne
    refine ⟨?_, e⟩
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul, n00, mul_one]; exact hcd
    · rw [norm_mul]; exact mul_lt_of_lt_one_right hd h10
  · intro hdc
    have hc : 0 < ‖g 1 0‖ := by
      rcases (norm_nonneg (g 1 0)).lt_or_eq with h' | h'
      · exact h'
      · exfalso
        have hc0 : g 1 0 = 0 := norm_eq_zero.1 h'.symm
        exact bottom_row_ne p g hc0 (norm_le_zero_iff.1 (h' ▸ hdc))
    have e : ‖g 1 0 * k 0 0 + g 1 1 * k 1 0‖ = ‖g 1 0‖ := by
      have hlt : ‖g 1 1 * k 1 0‖ < ‖g 1 0 * k 0 0‖ := by
        rw [norm_mul, norm_mul, n00, mul_one]
        exact (mul_le_mul_of_nonneg_right hdc (norm_nonneg _)).trans_lt
          (mul_lt_of_lt_one_right hc h10)
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, norm_mul,
        n00, mul_one]
    refine ⟨?_, e⟩
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (h 0 1)
    · rw [norm_mul, n11, mul_one]; exact hdc

theorem cpow_neg_one_add_one (r : ℝ) : ((r : ℂ) ^ (-((1 : ℂ) + 1))) = (((r ^ 2)⁻¹ : ℝ) : ℂ) := by
  rw [Complex.cpow_neg, cpow_one_add_one]; push_cast; rfl

theorem borel_row (b : borelSubgroup ℚ_[p]) (g : SL(2, ℚ_[p])) :
    ((b : SL(2, ℚ_[p])) * g) 1 0 = (b : SL(2, ℚ_[p])) 1 1 * g 1 0 ∧
      ((b : SL(2, ℚ_[p])) * g) 1 1 = (b : SL(2, ℚ_[p])) 1 1 * g 1 1 := by
  have h10 : (b : SL(2, ℚ_[p])) 1 0 = 0 := b.2
  constructor <;> simp [Matrix.SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two, h10]

theorem borel_norm (b : borelSubgroup ℚ_[p]) :
    ‖(b : SL(2, ℚ_[p])) 1 1‖ = ‖(b : SL(2, ℚ_[p])) 0 0‖⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← norm_mul, borel_mul_diag b.2, norm_one])

/-- The Borel factor `ν²(a) = |a|² = |b₁₁|⁻²`. -/
theorem twist_two (b : borelSubgroup ℚ_[p]) (z : ℂ) :
    Representation.twist (Representation.trivial ℂ _ ℂ)
      ((modulusPow ℚ_[p] (1 + 1)).comp (borelTorusPart ℚ_[p])) b z =
      (((‖(b : SL(2, ℚ_[p])) 1 1‖ ^ 2)⁻¹ : ℝ) : ℂ) * z := by
  rw [twist_apply, modulusPow_apply, borelTorusPart_apply, cpow_one_add_one, borel_norm, inv_pow,
    inv_inv]

theorem phiOne_inPiece : InPiece p (iwahoriSubgroup ℚ_[p]) (iwahoriVectorOne ℚ_[p] 1) := by
  refine ⟨fun b g => ?_, fun g k hk => ?_⟩
  · obtain ⟨e0, e1⟩ := borel_row p b g
    have hb : 0 < ‖(b : SL(2, ℚ_[p])) 1 1‖ := by
      rw [borel_norm]; exact inv_pos.2 (norm_pos_iff.2 (left_ne_zero_of_mul_eq_one
        (borel_mul_diag b.2)))
    rw [twist_two]
    unfold iwahoriVectorOne
    rw [e0, e1, norm_mul, norm_mul]
    by_cases h : ‖g 1 0‖ < ‖g 1 1‖
    · rw [if_pos ((mul_lt_mul_iff_right₀ hb).2 h), if_pos h, cpow_neg_one_add_one,
        cpow_neg_one_add_one]
      push_cast
      rw [mul_pow, mul_inv]
    · rw [if_neg (fun h' => h ((mul_lt_mul_iff_right₀ hb).1 h')), if_neg h, mul_zero]
  · obtain ⟨hA, hB⟩ := row_iwahori p g hk
    unfold iwahoriVectorOne
    by_cases h : ‖g 1 0‖ < ‖g 1 1‖
    · rw [if_pos (hA h).1, if_pos h, (hA h).2]
    · rw [if_neg (not_lt.2 (hB (not_lt.1 h)).1), if_neg h]

theorem phiW_inPiece : InPiece p (iwahoriSubgroup ℚ_[p]) (iwahoriVectorW ℚ_[p] 1) := by
  refine ⟨fun b g => ?_, fun g k hk => ?_⟩
  · obtain ⟨e0, e1⟩ := borel_row p b g
    have hb : 0 < ‖(b : SL(2, ℚ_[p])) 1 1‖ := by
      rw [borel_norm]; exact inv_pos.2 (norm_pos_iff.2 (left_ne_zero_of_mul_eq_one
        (borel_mul_diag b.2)))
    rw [twist_two]
    unfold iwahoriVectorW
    rw [e0, e1, norm_mul, norm_mul]
    by_cases h : ‖g 1 1‖ ≤ ‖g 1 0‖
    · rw [if_pos ((mul_le_mul_iff_right₀ hb).2 h), if_pos h, cpow_neg_one_add_one,
        cpow_neg_one_add_one]
      push_cast
      rw [mul_pow, mul_inv]
    · rw [if_neg (fun h' => h ((mul_le_mul_iff_right₀ hb).1 h')), if_neg h, mul_zero]
  · obtain ⟨hA, hB⟩ := row_iwahori p g hk
    unfold iwahoriVectorW
    by_cases h : ‖g 1 1‖ ≤ ‖g 1 0‖
    · rw [if_pos (hB h).1, if_pos h, (hB h).2]
    · rw [if_neg (not_le.2 (hA (not_le.1 h)).1), if_neg h]

/-- The Iwahori subgroup as an index of the pieces of `Ind_P^G`. -/
def iwahoriIndex : {K : Subgroup SL(2, ℚ_[p]) //
    IsCompact (K : Set SL(2, ℚ_[p])) ∧ IsOpen (K : Set SL(2, ℚ_[p]))} :=
  ⟨iwahoriSubgroup ℚ_[p], isCompact_iwahori p, isOpen_iwahori p⟩

/-- `φ_1 ∈ I_1`. -/
def phiOne : principalSeriesSpace ℚ_[p] 1 :=
  ⟨iwahoriVectorOne ℚ_[p] 1, Submodule.mem_iSup_of_mem (iwahoriIndex p)
    ⟨(phiOne_inPiece p).left, (phiOne_inPiece p).right⟩⟩

/-- `φ_w ∈ I_1`. -/
def phiW : principalSeriesSpace ℚ_[p] 1 :=
  ⟨iwahoriVectorW ℚ_[p] 1, Submodule.mem_iSup_of_mem (iwahoriIndex p)
    ⟨(phiW_inPiece p).left, (phiW_inPiece p).right⟩⟩

theorem coe_phiOne : (phiOne p : SL(2, ℚ_[p]) → ℂ) = iwahoriVectorOne ℚ_[p] 1 := rfl

theorem coe_phiW : (phiW p : SL(2, ℚ_[p]) → ℂ) = iwahoriVectorW ℚ_[p] 1 := rfl

theorem phiOne_fixed (b : SL(2, ℚ_[p])) (hb : b ∈ iwahoriSubgroup ℚ_[p]) :
    principalSeries ℚ_[p] 1 b (phiOne p) = phiOne p :=
  Subtype.ext <| funext fun x => (phiOne_inPiece p).right x b hb

theorem phiW_fixed (b : SL(2, ℚ_[p])) (hb : b ∈ iwahoriSubgroup ℚ_[p]) :
    principalSeries ℚ_[p] 1 b (phiW p) = phiW p :=
  Subtype.ext <| funext fun x => (phiW_inPiece p).right x b hb

/-- `T φ_w(1) = vol(ℤ_p)`. -/
theorem opFun_phiW_one :
    opFun p (iwahoriVectorW ℚ_[p] 1) 1 = ((haarQp p).real (closedBall 0 1) : ℂ) := by
  have e : (fun x : ℚ_[p] => iwahoriVectorW ℚ_[p] 1
      (casselmanWeylElement ℚ_[p] * upperUnipotentHom ℚ_[p] (.ofAdd x) * 1)) =
      (closedBall 0 1).indicator fun _ => (1 : ℂ) := by
    funext x
    simp [iwahoriVectorW, Set.indicator, Matrix.SpecialLinearGroup.coe_mul,
      coe_casselmanWeylElement, coe_upperUnipotentHom, mul_apply, Fin.sum_univ_two]
  rw [opFun, e, integral_indicator_const _ measurableSet_closedBall]
  simp

theorem vol_ne_zero : ((haarQp p).real (closedBall 0 1) : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero, measureReal_def]
  exact (ENNReal.toReal_pos (haarQp_closedBall_pos p 1 one_pos).ne'
    (haarQp_closedBall_lt_top p 1).ne).ne'

theorem standardIntertwiningOperatorQp_apply (f : principalSeriesSpace ℚ_[p] 1) (g : SL(2, ℚ_[p])) :
    ((standardIntertwiningOperatorQp p).toIntertwiningMap f : SL(2, ℚ_[p]) → ℂ) g =
      opFun p f g := rfl

/-- The basis `f_{1,1}, f_{w,1}` of `I_1^B` dual to `f ↦ f(1)` and `f ↦ T_{w,1} f(1)`. -/
def iwahoriDualBasisQp : IwahoriDualBasis ℚ_[p] (standardIntertwiningOperatorQp p) where
  fOne := phiOne p - (opFun p (iwahoriVectorOne ℚ_[p] 1) 1 /
    ((haarQp p).real (closedBall 0 1) : ℂ)) • phiW p
  fW := ((haarQp p).real (closedBall 0 1) : ℂ)⁻¹ • phiW p
  fOne_fixed b hb := by rw [map_sub, map_smul, phiOne_fixed p b hb, phiW_fixed p b hb]
  fW_fixed b hb := by rw [map_smul, phiW_fixed p b hb]
  fOne_one := by
    simp [phiOne, phiW, iwahoriVectorOne_one, iwahoriVectorW_one]
  fW_one := by
    simp [phiW, iwahoriVectorW_one]
  intertwining_fOne := by
    rw [map_sub, map_smul, Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply,
      standardIntertwiningOperatorQp_apply, standardIntertwiningOperatorQp_apply, coe_phiOne,
      coe_phiW, opFun_phiW_one, smul_eq_mul, div_mul_cancel₀ _ (vol_ne_zero p), sub_self]
  intertwining_fW := by
    rw [map_smul, Submodule.coe_smul, Pi.smul_apply, standardIntertwiningOperatorQp_apply,
      coe_phiW, opFun_phiW_one, smul_eq_mul, inv_mul_cancel₀ (vol_ne_zero p)]

/-- The standard intertwining operator `T_{w,1} : I_1 → I_{-1}` of `SL₂(ℚ_2)`,
`T f(g) = ∫ f(w n(x) g) dx` against the Haar measure `dx` of `ℚ_2`.
See more: casselman-admissible-representations, §9.3. -/
def standardIntertwiningOperatorQ2 : StandardIntertwiningOperator ℚ_[2] (haarQp 2) 1 :=
  standardIntertwiningOperatorQp 2

/-- The basis `f_{1,1} = φ_1 - (Tφ_1(1)/vol ℤ_2) φ_w`, `f_{w,1} = φ_w / vol ℤ_2` of `I_1^B` for
`SL₂(ℚ_2)`, dual to `f ↦ f(1)` and `f ↦ T_{w,1} f(1)`.
See more: casselman-admissible-representations, §9.4. -/
def iwahoriDualBasisQ2 : IwahoriDualBasis ℚ_[2] standardIntertwiningOperatorQ2 :=
  iwahoriDualBasisQp 2

end NT.Witnesses.RepresentationTheory.Smooth.SLTwo.UnramifiedPrincipalSeries

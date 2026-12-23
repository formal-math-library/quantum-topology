import Canon.Lemmas.VonNeumann.Modular.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Bounded functions of the logarithm of `(2 - R) / R`

For a gap operator `R` the operator `L = log ((2 - R) / R)` is unbounded. This file defines `φ(L)`
for a bounded continuous function `φ` on the line, as the extension of
`R (2 - R) φ(L)` from the dense range of `R (2 - R)`, and compares it on band vectors with the
exponentials of the bounded truncations of `L`.

## Main results

* `TomitaTakesaki.logCalc`: the operator `φ(L)`.
* `TomitaTakesaki.IsGapOperator.logCalc_cutoff`: its value on band vectors.
* `TomitaTakesaki.IsGapOperator.logCalc_mul`: multiplicativity.
* `TomitaTakesaki.IsGapOperator.bandExp_eq`: exponentials of the truncated logarithm.
-/

open Filter Topology
open scoped InnerProductSpace ComplexOrder

namespace TomitaTakesaki

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The function `log ((2 - r) / r)`. -/
noncomputable def logit (r : ℝ) : ℝ := Real.log ((2 - r) / r)

/-- `logit` is odd about `1`. -/
theorem logit_two_sub (r : ℝ) : logit (2 - r) = -logit r := by
  rw [logit, logit, ← Real.log_inv, inv_div]
  congr 1
  ring_nf

/-- `logit` vanishes at `1`. -/
theorem logit_one : logit 1 = 0 := by norm_num [logit]

/-- `logit` is continuous inside the interval. -/
theorem continuousAt_logit {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 2) : ContinuousAt logit r :=
  ((continuousAt_const.sub continuousAt_id).div continuousAt_id hr.1.ne').log
    (div_ne_zero (sub_pos.2 hr.2).ne' hr.1.ne')

/-- The product `r (2 - r)`, as a complex number. -/
def gap (r : ℝ) : ℂ := (r : ℂ) * (2 - r)

/-- The gap is continuous. -/
@[fun_prop]
theorem continuous_gap : Continuous gap := by unfold gap; fun_prop

/-- The gap is real. -/
theorem star_gap (r : ℝ) : star (gap r) = gap r := by simp [gap]

/-- A bounded continuous function on the line. -/
def IsBoundedFun (φ : ℝ → ℂ) : Prop := Continuous φ ∧ ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C

/-- A product of bounded continuous functions. -/
theorem IsBoundedFun.mul {φ ψ : ℝ → ℂ} (hφ : IsBoundedFun φ) (hψ : IsBoundedFun ψ) :
    IsBoundedFun fun x => φ x * ψ x := by
  obtain ⟨hφc, C, hC⟩ := hφ
  obtain ⟨hψc, D, hD⟩ := hψ
  refine ⟨hφc.mul hψc, C * D, fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hC x) (hD x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))

/-- The conjugate of a bounded continuous function. -/
theorem IsBoundedFun.star {φ : ℝ → ℂ} (hφ : IsBoundedFun φ) :
    IsBoundedFun fun x => Star.star (φ x) := by
  obtain ⟨hφc, C, hC⟩ := hφ
  exact ⟨hφc.star, C, fun x => by rw [norm_star]; exact hC x⟩

/-- The reflection of a bounded continuous function. -/
theorem IsBoundedFun.comp_neg {φ : ℝ → ℂ} (hφ : IsBoundedFun φ) :
    IsBoundedFun fun x => φ (-x) := by
  obtain ⟨hφc, C, hC⟩ := hφ
  exact ⟨hφc.comp continuous_neg, C, fun x => hC _⟩

/-- A constant is bounded. -/
theorem isBoundedFun_const (c : ℂ) : IsBoundedFun fun _ => c :=
  ⟨continuous_const, ‖c‖, fun _ => le_rfl⟩

/-- A bounded function of the logit, weighted by the gap, is continuous on the interval. -/
theorem continuousOn_gap_mul {φ : ℝ → ℂ} (hφ : IsBoundedFun φ) :
    ContinuousOn (fun r => gap r * φ (logit r)) (Set.Icc 0 2) := by
  obtain ⟨hφc, C, hC⟩ := hφ
  intro r hr
  by_cases h : r ∈ Set.Ioo (0 : ℝ) 2
  · exact ((continuous_gap.continuousAt).mul
      (hφc.continuousAt.comp (continuousAt_logit h))).continuousWithinAt
  · have h0 : gap r = 0 := by
      rcases eq_or_lt_of_le hr.1 with h' | h'
      · simp [gap, ← h']
      · have : r = 2 := le_antisymm hr.2 (not_lt.1 fun h2 => h ⟨h', h2⟩)
        simp [gap, this]
    refine ContinuousAt.continuousWithinAt ?_
    show Tendsto _ _ (𝓝 (gap r * φ (logit r)))
    rw [h0, zero_mul]
    refine squeeze_zero_norm (fun x => ?_) (a := fun x => ‖gap x‖ * C) ?_
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
    · have : Tendsto (fun x => ‖gap x‖ * C) (𝓝 r) (𝓝 (‖gap r‖ * C)) :=
        (continuous_gap.norm.mul continuous_const).tendsto r
      rw [h0, norm_zero, zero_mul] at this
      exact this

/-- The end point margin of the band of index `n`. -/
noncomputable def margin (n : ℕ) : ℝ := 1 / (2 * ((n : ℝ) + 1))

/-- The truncation of `logit` to the band of index `n`. -/
noncomputable def logitCut (n : ℕ) (r : ℝ) : ℝ := logit (max (margin n) (min (2 - margin n) r))

/-- The clamped variable lies inside the interval. -/
theorem clamp_mem (n : ℕ) (r : ℝ) :
    max (margin n) (min (2 - margin n) r) ∈ Set.Ioo (0 : ℝ) 2 := by
  have h0 : 0 < margin n := by rw [margin]; positivity
  have h1 : margin n ≤ 1 := by
    rw [margin, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  exact ⟨h0.trans_le (le_max_left _ _),
    max_lt (by linarith) ((min_le_left _ _).trans_lt (by linarith))⟩

/-- The truncated logit is continuous. -/
@[fun_prop]
theorem continuous_logitCut (n : ℕ) : Continuous (logitCut n) :=
  continuous_iff_continuousAt.2 fun r => (continuousAt_logit (clamp_mem n r)).comp
    (f := fun r => max (margin n) (min (2 - margin n) r)) (by fun_prop)

/-- On the support of the cut-off the truncated logit is the logit. -/
theorem cutoff_mul_logitCut {n : ℕ} {r : ℝ} (φ : ℝ → ℂ) :
    (cutoff n r : ℂ) * φ (logitCut n r) = (cutoff n r : ℂ) * φ (logit r) := by
  by_cases h : (n + 1) * (r * (2 - r)) ≤ 1
  · simp [cutoff_eq_zero h]
  rw [not_le] at h
  have hm : margin n * (2 * ((n : ℝ) + 1)) = 1 := by
    rw [margin, div_mul_cancel₀]; positivity
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h1 : margin n ≤ r := by
    by_contra hc
    rw [not_le] at hc
    nlinarith [mul_lt_mul_of_pos_left hc hn, sq_nonneg r]
  have h2 : r ≤ 2 - margin n := by
    by_contra hc
    rw [not_le] at hc
    nlinarith [mul_lt_mul_of_pos_left hc hn, sq_nonneg (2 - r)]
  rw [logitCut, min_eq_right h2, max_eq_right h1]

/-- The operator `φ(L)` of a bounded continuous function of `L = log ((2 - R) / R)`. -/
noncomputable def logCalc (R : H →L[ℂ] H) (φ : ℝ → ℂ) : H →L[ℂ] H :=
  (fc R fun r => gap r * φ (logit r)).toLinearMap.extendOfNorm (fc R gap).toLinearMap

/-- The operator of a function of the truncated logit, times the cut-off. -/
noncomputable def band (R : H →L[ℂ] H) (n : ℕ) (φ : ℝ → ℂ) : H →L[ℂ] H :=
  fc R fun r => (cutoff n r : ℂ) * φ (logitCut n r)

/-- The exponential of a multiple of the truncated logarithm. -/
noncomputable def bandExp (R : H →L[ℂ] H) (n : ℕ) (z : ℂ) : H →L[ℂ] H :=
  NormedSpace.exp (z • fc R fun r => (logitCut n r : ℂ))

namespace IsGapOperator

variable {R : H →L[ℂ] H} (hR : IsGapOperator R)
include hR

/-- The gap operator has dense range. -/
theorem denseRange_gap : DenseRange (fc R gap) := hR.denseRange_fc_gap

/-- A pointwise bound of two functions gives one of their operators. -/
theorem norm_fc_apply_le {f g : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 2))
    (hg : ContinuousOn g (Set.Icc 0 2)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ r ∈ Set.Icc (0 : ℝ) 2, ‖f r‖ ≤ C * ‖g r‖) (v : H) :
    ‖fc R f v‖ ≤ C * ‖fc R g v‖ := by
  have key : ∀ (k : ℝ → ℂ), ContinuousOn k (Set.Icc 0 2) →
      ⟪v, fc R (fun r => star (k r) * k r) v⟫_ℂ = ((‖fc R k v‖ ^ 2 : ℝ) : ℂ) := by
    intro k hk
    rw [hR.fc_mul_apply hk.star hk, inner_fc_right]
    simp only [star_star]
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have h0 : 0 ≤ fc R fun r => ((C ^ 2 : ℝ) : ℂ) * (star (g r) * g r) - star (f r) * f r :=
    hR.fc_nonneg fun r hr => by
      rw [Complex.star_def, Complex.conj_mul', Complex.conj_mul',
        ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        Complex.zero_le_real]
      have := pow_le_pow_left₀ (norm_nonneg _) (h r hr) 2
      rw [mul_pow] at this
      linarith
  have h1 := ((ContinuousLinearMap.nonneg_iff_isPositive _).1 h0).inner_nonneg_right v
  rw [hR.fc_sub (f := fun r => ((C ^ 2 : ℝ) : ℂ) * (star (g r) * g r))
      (g := fun r => star (f r) * f r) (continuousOn_const.mul (hg.star.mul hg)) (hf.star.mul hf),
    hR.fc_smul _ (f := fun r => star (g r) * g r) (hg.star.mul hg), sub_apply, smul_apply, inner_sub_right, inner_smul_right,
    key f hf, key g hg, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.zero_le_real,
    sub_nonneg, ← mul_pow] at h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)) two_ne_zero).1 h1

/-- The defining relation of `φ(L)`. -/
theorem logCalc_gap {φ : ℝ → ℂ} (hφ : IsBoundedFun φ) (v : H) :
    logCalc R φ (fc R gap v) = fc R (fun r => gap r * φ (logit r)) v := by
  obtain ⟨-, C, hC⟩ := id hφ
  refine LinearMap.extendOfNorm_eq (f := (fc R fun r => gap r * φ (logit r)).toLinearMap)
    (e := (fc R gap).toLinearMap) hR.denseRange_gap ⟨max C 0, fun x => ?_⟩ v
  refine hR.norm_fc_apply_le (continuousOn_gap_mul hφ) continuous_gap.continuousOn
    (le_max_right _ _) (fun r _ => ?_) x
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC _).trans (le_max_left _ _)) (norm_nonneg _)

/-- A bound of the function bounds the operator. -/
theorem norm_logCalc_apply_le {φ : ℝ → ℂ} (hφ : Continuous φ) {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C)
    (v : H) : ‖logCalc R φ v‖ ≤ C * ‖v‖ :=
  hR.denseRange_gap.induction_on v (isClosed_le (by fun_prop) (by fun_prop)) fun w => by
    rw [hR.logCalc_gap ⟨hφ, C, hC⟩]
    refine hR.norm_fc_apply_le (continuousOn_gap_mul ⟨hφ, C, hC⟩) continuous_gap.continuousOn
      ((norm_nonneg _).trans (hC 0)) (fun r _ => ?_) w
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)

/-- `φ(L)` commutes with the calculus of `R`. -/
theorem logCalc_fc_comm {φ : ℝ → ℂ} (hφ : IsBoundedFun φ) (f : ℝ → ℂ) (v : H) :
    logCalc R φ (fc R f v) = fc R f (logCalc R φ v) :=
  hR.denseRange_gap.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun w => by
    rw [fc_comm f gap, hR.logCalc_gap hφ, hR.logCalc_gap hφ, fc_comm f]

/-- The value of `φ(L)` on a band vector. -/
theorem logCalc_cutoff {φ : ℝ → ℂ} (hφ : IsBoundedFun φ) (n : ℕ) (v : H) :
    logCalc R φ (fc R (fun r => (cutoff n r : ℂ)) v) = band R n φ v :=
  hR.denseRange_gap.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun w => by
    have h1 : ContinuousOn (fun r => (cutoff n r : ℂ) * φ (logitCut n r)) (Set.Icc 0 2) :=
      ((Complex.continuous_ofReal.comp (continuous_cutoff n)).mul
        (hφ.1.comp (continuous_logitCut n))).continuousOn
    rw [hR.logCalc_fc_comm hφ, hR.logCalc_gap hφ, band,
      ← hR.fc_mul_apply (by fun_prop) (continuousOn_gap_mul hφ),
      ← hR.fc_mul_apply h1 continuous_gap.continuousOn]
    refine congrArg (fun A : H →L[ℂ] H => A w) (hR.fc_congr fun r hr => ?_)
    simp only [cutoff_mul_logitCut φ]
    ring

/-- Operators that agree on band vectors are equal. -/
theorem ext_cutoff {A B : H →L[ℂ] H}
    (h : ∀ n v, A (fc R (fun r => (cutoff n r : ℂ)) v) = B (fc R (fun r => (cutoff n r : ℂ)) v)) :
    A = B := by
  ext v
  exact tendsto_nhds_unique ((A.continuous.tendsto v).comp (hR.tendsto_cutoff v))
    (((B.continuous.tendsto v).comp (hR.tendsto_cutoff v)).congr fun n => (h n v).symm)

/-- `φ(L)` is multiplicative. -/
theorem logCalc_mul {φ ψ : ℝ → ℂ} (hφ : IsBoundedFun φ) (hψ : IsBoundedFun ψ) :
    logCalc R φ * logCalc R ψ = logCalc R fun x => φ x * ψ x := by
  refine hR.ext_cutoff fun n v => ?_
  have hc : ∀ χ : ℝ → ℂ, Continuous χ →
      band R n χ = fc R (fun r => (cutoff n r : ℂ)) * fc R (fun r => χ (logitCut n r)) :=
    fun χ hχ => hR.fc_mul (Complex.continuous_ofReal.comp (continuous_cutoff n)).continuousOn
      (hχ.comp (continuous_logitCut n)).continuousOn
  rw [mul_apply_eq_comp, hR.logCalc_cutoff hψ, hR.logCalc_cutoff (hφ.mul hψ), hc ψ hψ.1,
    hc _ (hφ.mul hψ).1, mul_apply_eq_comp, mul_apply_eq_comp, hR.logCalc_cutoff hφ, hc φ hφ.1,
    mul_apply_eq_comp, hR.fc_mul (f := fun r => φ (logitCut n r)) (g := fun r => ψ (logitCut n r))
      (hφ.1.comp (continuous_logitCut n)).continuousOn
      (hψ.1.comp (continuous_logitCut n)).continuousOn, mul_apply_eq_comp]

/-- The constant one gives the identity. -/
theorem logCalc_one : logCalc R (fun _ => 1) = 1 := by
  refine hR.ext_cutoff fun n v => ?_
  rw [hR.logCalc_cutoff (isBoundedFun_const 1), one_apply_eq_self]
  simp [band]

/-- The adjoint is given by the conjugate function. -/
theorem inner_logCalc_right {φ : ℝ → ℂ} (hφ : IsBoundedFun φ) (u v : H) :
    ⟪u, logCalc R φ v⟫_ℂ = ⟪logCalc R (fun x => star (φ x)) u, v⟫_ℂ := by
  refine hR.denseRange_gap.induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_
  refine hR.denseRange_gap.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun b => ?_
  rw [hR.logCalc_gap hφ, hR.logCalc_gap hφ.star, inner_fc_right, fc_comm,
    inner_fc_left star_gap]
  simp only [star_mul', star_gap]

/-- `φ(L)` is unitary for a unimodular function. -/
theorem inner_logCalc_logCalc {φ : ℝ → ℂ} (hφ : IsBoundedFun φ) (h1 : ∀ x, ‖φ x‖ = 1) (u v : H) :
    ⟪logCalc R φ u, logCalc R φ v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [hR.inner_logCalc_right hφ, ← mul_apply_eq_comp, hR.logCalc_mul hφ.star hφ]
  have : (fun x => star (φ x) * φ x) = fun _ => (1 : ℂ) := funext fun x => by
    rw [Complex.star_def, Complex.conj_mul', h1]; simp
  rw [this, hR.logCalc_one, one_apply_eq_self]

/-- An eigenvector of eigenvalue one is one of every function of `R`. -/
theorem fc_apply_of_fixed {v : H} (hv : R v = v) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc 0 2)) : fc R f v = f 1 • v := by
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  rw [zero_add]
  obtain ⟨δ, hδ, hfδ⟩ := Metric.continuousWithinAt_iff.1 (hf 1 ⟨by norm_num, by norm_num⟩)
    (ε / (‖v‖ + 1)) (by positivity)
  set k : ℝ → ℂ := fun r => ((max δ |r - 1|)⁻¹ : ℝ) with hk
  have hkc : Continuous k := Complex.continuous_ofReal.comp
    (Continuous.inv₀ (by fun_prop) fun r => (hδ.trans_le (le_max_left _ _)).ne')
  have hfc : ContinuousOn (fun r => f r - f 1) (Set.Icc 0 2) := hf.sub continuousOn_const
  have habs : fc R (fun r => (|r - 1| : ℝ)) v = 0 := by
    have hA : ContinuousOn (fun r : ℝ => ((|r - 1| : ℝ) : ℂ)) (Set.Icc 0 2) := by fun_prop
    refine inner_self_eq_zero (𝕜 := ℂ).1 ?_
    rw [inner_fc_left (fun r => by simp), ← hR.fc_mul_apply hA hA]
    have e : fc R (fun r => ((|r - 1| : ℝ) : ℂ) * ((|r - 1| : ℝ) : ℂ)) =
        fc R (fun r => ((r : ℂ) - 1) * ((r : ℂ) - 1)) :=
      hR.fc_congr fun r _ => by
        simp only [← Complex.ofReal_mul, abs_mul_abs_self]; push_cast; rfl
    rw [e, hR.fc_mul_apply (by fun_prop) (by fun_prop), hR.fc_sub (by fun_prop) (by fun_prop),
      hR.fc_id, hR.fc_const]
    simp [hv]
  have e : fc R f v - f 1 • v =
      fc R (fun r => (f r - f 1) * (1 - ((|r - 1| : ℝ) : ℂ) * k r)) v := by
    have e1 : fc R (fun r => (f r - f 1) * (1 - ((|r - 1| : ℝ) : ℂ) * k r)) =
        fc R (fun r => (f r - f 1) - ((f r - f 1) * k r) * ((|r - 1| : ℝ) : ℂ)) :=
      hR.fc_congr fun r _ => by ring
    have hA : ContinuousOn (fun r : ℝ => ((|r - 1| : ℝ) : ℂ)) (Set.Icc 0 2) := by fun_prop
    rw [e1, hR.fc_sub (f := fun r => f r - f 1)
        (g := fun r => (f r - f 1) * k r * ((|r - 1| : ℝ) : ℂ)) hfc
        ((hfc.mul hkc.continuousOn).mul hA), sub_apply,
      hR.fc_mul_apply (f := fun r => (f r - f 1) * k r) (g := fun r => ((|r - 1| : ℝ) : ℂ))
        (hfc.mul hkc.continuousOn) hA, habs, map_zero, sub_zero,
      hR.fc_sub hf continuousOn_const, hR.fc_const]
    simp
  rw [e]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (le_trans (mul_le_mul_of_nonneg_right
    (hR.norm_fc_le (c := ε / (‖v‖ + 1)) (by positivity) fun r hr => ?_) (norm_nonneg v)) ?_)
  · rw [hk, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
    by_cases h : |r - 1| < δ
    · have := (hfδ hr (by rw [Real.dist_eq]; exact h)).le
      rw [dist_eq_norm] at this
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans this
      rw [max_eq_left h.le, abs_le]
      have h0 : 0 ≤ |r - 1| * δ⁻¹ := by positivity
      have h1 : |r - 1| * δ⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hδ]; exact h.le
      exact ⟨by linarith, by linarith⟩
    · rw [max_eq_right (not_lt.1 h), mul_inv_cancel₀ (hδ.trans_le (not_lt.1 h)).ne', sub_self,
        abs_zero, mul_zero]
      positivity
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]

/-- An eigenvector of eigenvalue one of `R` is fixed by `φ(L)` up to `φ 0`. -/
theorem logCalc_apply_of_fixed {v : H} (hv : R v = v) {φ : ℝ → ℂ} (hφ : IsBoundedFun φ) :
    logCalc R φ v = φ 0 • v := by
  have h1 : fc R gap v = v := by
    rw [hR.fc_apply_of_fixed hv continuous_gap.continuousOn]; norm_num [gap]
  conv_lhs => rw [← h1]
  rw [hR.logCalc_gap hφ, hR.fc_apply_of_fixed hv (continuousOn_gap_mul hφ), logit_one]
  norm_num [gap]

/-- The exponential of the truncated logarithm, through the calculus. -/
theorem bandExp_eq (n : ℕ) (z : ℂ) :
    bandExp R n z = fc R fun r => Complex.exp (z * (logitCut n r : ℂ)) := by
  have := hR.isStarNormal
  have hc : ContinuousOn (fun r => (logitCut n r : ℂ)) (Set.Icc 0 2) := by fun_prop
  rw [bandExp, ← hR.fc_smul z hc]
  have : IsStarNormal (fc R fun r => z * (logitCut n r : ℂ)) :=
    cfc_predicate (R := ℂ) (p := IsStarNormal) _ R
  rw [← CFC.complex_exp_eq_normedSpace_exp]
  exact (cfc_comp' Complex.exp (fun w : ℂ => z * (logitCut n w.re : ℂ)) R
    Complex.continuous_exp.continuousOn (by fun_prop)).symm

omit hR in
/-- The exponentials are entire in the exponent. -/
theorem differentiable_bandExp (n : ℕ) : Differentiable ℂ (bandExp R n) :=
  fun z => (hasDerivAt_exp_smul_const (fc R fun r => (logitCut n r : ℂ)) z).differentiableAt

end IsGapOperator

end TomitaTakesaki

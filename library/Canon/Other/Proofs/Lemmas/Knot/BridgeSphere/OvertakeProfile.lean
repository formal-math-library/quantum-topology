import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Prod

set_option maxHeartbeats 800000

/-!
# The profile of a finger over a maximum

A function with a non-degenerate maximum at `m` that rises on `[a, m)` is composed with a finger:
a change of the parameter supported near the origin of the plane that carries it from near `a` to
just beyond `m`. After adding a small tilt there are exactly two critical points, both
non-degenerate: a saddle near the level of `a`, and a maximum just above the level of `m`; the
part above the saddle round the origin is a lobe of its own.

## Main results

* `Canon.BridgeSphere.exists_overtakeProfile`.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon.BridgeSphere

/-- The profile of a finger: `1` at `0`, falling to `0` at `1`, zero beyond. -/
def fingerProfile (v : ℝ) : ℝ := expNegInvGlue (1 - v) / expNegInvGlue 1

/-- Its derivative. -/
def fingerSlope (v : ℝ) : ℝ := if v < 1 then -fingerProfile v / (1 - v) ^ 2 else 0

lemma contDiff_fingerProfile : ContDiff ℝ ∞ fingerProfile :=
  ((expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.sub contDiff_id)).div_const _

lemma fingerProfile_zero : fingerProfile 0 = 1 := by
  simp [fingerProfile, (expNegInvGlue.pos_of_pos one_pos).ne']

lemma fingerProfile_of_one_le {v : ℝ} (h : 1 ≤ v) : fingerProfile v = 0 := by
  simp [fingerProfile, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 h)]

lemma fingerProfile_nonneg (v : ℝ) : 0 ≤ fingerProfile v :=
  div_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

lemma fingerProfile_pos {v : ℝ} (h : v < 1) : 0 < fingerProfile v :=
  div_pos (expNegInvGlue.pos_of_pos (sub_pos.2 h)) (expNegInvGlue.pos_of_pos one_pos)

lemma fingerProfile_eq_exp {v : ℝ} (h : v < 1) :
    fingerProfile v = Real.exp (1 - (1 - v)⁻¹) := by
  rw [fingerProfile, expNegInvGlue, expNegInvGlue, if_neg (by linarith), if_neg (by norm_num),
    ← Real.exp_sub]
  congr 1
  norm_num
  ring

lemma hasDerivAt_fingerProfile (v : ℝ) : HasDerivAt fingerProfile (fingerSlope v) v := by
  rcases lt_or_ge v 1 with h | h
  · have h1 : HasDerivAt (fun x : ℝ => Real.exp (1 - (1 - x)⁻¹))
        (Real.exp (1 - (1 - v)⁻¹) * (-(-(-1) / (1 - v) ^ 2))) v :=
      ((((hasDerivAt_id' v).const_sub 1).inv (sub_pos.2 h).ne').const_sub 1).exp
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Iio_mem_nhds h] with x hx
      exact fingerProfile_eq_exp hx
    · rw [fingerSlope, if_pos h, fingerProfile_eq_exp h]
      ring
  · rw [fingerSlope, if_neg h.not_gt]
    have hd := (contDiff_fingerProfile.differentiable (by simp) v).hasDerivAt
    have hmin : IsLocalMin fingerProfile v := Eventually.of_forall fun x => by
      rw [fingerProfile_of_one_le h]; exact fingerProfile_nonneg x
    rwa [IsLocalMin.hasDerivAt_eq_zero hmin hd] at hd

lemma fingerProfile_le {v : ℝ} (h0 : 0 ≤ v) : fingerProfile v ≤ 1 / (1 + v) := by
  rcases lt_or_ge v 1 with h | h
  · rw [fingerProfile_eq_exp h]
    have h1 : 1 - (1 - v)⁻¹ ≤ -v := by
      have h2 : 1 + v ≤ (1 - v)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ (sub_pos.2 h)]
        nlinarith
      linarith
    refine (Real.exp_le_exp.2 h1).trans ?_
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp v])
  · rw [fingerProfile_of_one_le h]
    positivity

/-- The profile of a finger decreases. -/
lemma fingerProfile_antitone : Antitone fingerProfile :=
  fun _ _ h => div_le_div_of_nonneg_right
    (expNegInvGlue.monotone (by linarith)) (expNegInvGlue.nonneg _)

lemma fingerSlope_nonpos (v : ℝ) : fingerSlope v ≤ 0 := by
  rw [fingerSlope]
  split_ifs with h
  · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (fingerProfile_nonneg v)) (sq_nonneg _)
  · exact le_rfl

lemma fingerSlope_neg {v : ℝ} (h : v < 1) : fingerSlope v < 0 := by
  rw [fingerSlope, if_pos h]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (fingerProfile_pos h))
    (pow_pos (sub_pos.2 h) 2)

lemma fingerSlope_of_one_le {v : ℝ} (h : 1 ≤ v) : fingerSlope v = 0 := if_neg h.not_gt

/-- The slope of the finger along a line through the origin. -/
def axisSlope (s : ℝ) : ℝ := 2 * s * fingerSlope (s ^ 2)

/-- The curvature of the finger along a line through the origin. -/
def axisCurvature (s : ℝ) : ℝ :=
  (6 * s ^ 4 - 2) * fingerProfile (s ^ 2) / (1 - s ^ 2) ^ 4

lemma hasDerivAt_axis (s : ℝ) : HasDerivAt (fun x => fingerProfile (x ^ 2)) (axisSlope s) s :=
  ((hasDerivAt_fingerProfile _).comp s ((hasDerivAt_id' s).pow 2)).congr_deriv (by
    simp [axisSlope]; ring)

lemma hasDerivAt_axisSlope {s : ℝ} (h : s ^ 2 < 1) :
    HasDerivAt axisSlope (axisCurvature s) s := by
  have hne : (1 - s ^ 2) ^ 2 ≠ 0 := pow_ne_zero _ (sub_pos.2 h).ne'
  have h2 : HasDerivAt (fun x : ℝ => (1 - x ^ 2) ^ 2) (2 * (1 - s ^ 2) * (-(2 * s))) s :=
    ((((hasDerivAt_id' s).fun_pow 2).const_sub 1).fun_pow 2).congr_deriv (by simp)
  have h3 : HasDerivAt (fun x : ℝ => 2 * x * -fingerProfile (x ^ 2))
      (2 * -fingerProfile (s ^ 2) + 2 * s * -axisSlope s) s :=
    (((hasDerivAt_id' s).const_mul 2).fun_mul (hasDerivAt_axis s).fun_neg).congr_deriv (by simp)
  refine ((h3.fun_div h2 hne).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [(continuous_pow 2).continuousAt.preimage_mem_nhds (Iio_mem_nhds h)] with x hx
    simp only [axisSlope, fingerSlope, if_pos (show x ^ 2 < 1 from hx)]
    ring
  · have hw : (1 - s ^ 2) ≠ 0 := (sub_pos.2 h).ne'
    simp only [axisSlope, fingerSlope, if_pos h, axisCurvature]
    field_simp
    ring

/-- A differentiable function that is positive at the left end, negative at the right end and
falls at each of its zeros between them has exactly one zero there. -/
theorem exists_unique_zero {q q' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn q (Icc a b))
    (hq : ∀ x ∈ Ioo a b, q x = 0 → HasDerivAt q (q' x) x ∧ q' x < 0)
    (ha : 0 < q a) (hb : q b < 0) :
    ∃ z ∈ Ioo a b, q z = 0 ∧ (∀ x ∈ Ico a z, 0 < q x) ∧ ∀ x ∈ Ioc z b, q x < 0 := by
  set Z : Set ℝ := {x ∈ Icc a b | q x ≤ 0}
  have hZ : IsCompact Z :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      fun x hx => hx.1
  obtain ⟨z, hz, hzmin⟩ := hZ.exists_isMinOn (f := id) ⟨b, right_mem_Icc.2 hab, hb.le⟩
    continuousOn_id
  have hleft : ∀ x ∈ Ico a z, 0 < q x := fun x hx => not_le.1 fun h =>
    (not_le.2 hx.2) (hzmin (show x ∈ Z from ⟨⟨hx.1, hx.2.le.trans hz.1.2⟩, h⟩))
  have haz : a < z := hz.1.1.lt_of_ne fun h => absurd (h ▸ hz.2) (not_le.2 ha)
  have hz0 : q z = 0 := hz.2.antisymm <| by
    have ht : Tendsto q (𝓝[Ico a z] z) (𝓝 (q z)) :=
      ((hc z hz.1).mono (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl hz.1.2))).tendsto
    have : (𝓝[Ico a z] z).NeBot := right_nhdsWithin_Ico_neBot haz
    exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun x hx => (hleft x hx).le)
  have hzb : z < b := hz.1.2.lt_of_ne fun h => absurd hz0 (h ▸ hb.ne)
  refine ⟨z, ⟨haz, hzb⟩, hz0, hleft, fun x hx => not_le.1 fun hx0 => ?_⟩
  -- just right of a zero the function is negative
  have hneg : ∀ y ∈ Ioo a b, q y = 0 → ∀ᶠ w in 𝓝 y,
      (y < w → q w < 0) ∧ (w < y → 0 < q w) := fun y hy hy0 => by
    obtain ⟨hd, hd0⟩ := hq y hy hy0
    have hs := (hasDerivAt_iff_tendsto_slope.1 hd).eventually (gt_mem_nhds hd0)
    rw [eventually_nhdsWithin_iff] at hs
    filter_upwards [hs] with w hw
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := hw h.ne'
      rw [slope_def_field, hy0, sub_zero, div_neg_iff] at this
      rcases this with ⟨-, h'⟩ | ⟨h', -⟩ <;> linarith
    · have := hw h.ne
      rw [slope_def_field, hy0, sub_zero, div_neg_iff] at this
      rcases this with ⟨h', -⟩ | ⟨-, h'⟩ <;> linarith
  obtain ⟨w, ⟨hw, -⟩, hwz⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    (hneg z ⟨haz, hzb⟩ hz0)).and (Ioo_mem_nhdsGT hx.1)).exists
  set Z' : Set ℝ := {y ∈ Icc w x | 0 ≤ q y}
  have hsub : Icc w x ⊆ Icc a b := Icc_subset_Icc (haz.le.trans hwz.1.le) hx.2
  obtain ⟨y, hy, hymin⟩ := (isCompact_Icc.of_isClosed_subset
    ((hc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
    fun y hy => hy.1 : IsCompact Z').exists_isMinOn (f := id)
      ⟨x, right_mem_Icc.2 hwz.2.le, hx0⟩ continuousOn_id
  have hwy : w < y := hy.1.1.lt_of_ne fun h => absurd hy.2 (not_le.2 (h ▸ hw hwz.1))
  have hright : ∀ u ∈ Ico w y, q u < 0 := fun u hu => not_le.1 fun h =>
    (not_le.2 hu.2) (hymin (show u ∈ Z' from ⟨⟨hu.1, hu.2.le.trans hy.1.2⟩, h⟩))
  have hy0 : q y = 0 := hy.2.antisymm' <| by
    have ht : Tendsto q (𝓝[Ico w y] y) (𝓝 (q y)) :=
      ((hc y (hsub hy.1)).mono (Ico_subset_Icc_self.trans
        ((Icc_subset_Icc le_rfl hy.1.2).trans hsub))).tendsto
    have : (𝓝[Ico w y] y).NeBot := right_nhdsWithin_Ico_neBot hwy
    exact le_of_tendsto ht (eventually_nhdsWithin_of_forall fun u hu => (hright u hu).le)
  have hyb : y < b := (hsub hy.1).2.lt_of_ne fun h => absurd hy0 (h ▸ hb.ne)
  obtain ⟨u, ⟨-, hu⟩, huI⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    (hneg y ⟨haz.trans (hwz.1.trans hwy), hyb⟩ hy0)).and
      (Ioo_mem_nhdsLT hwy)).exists
  exact lt_irrefl (0 : ℝ) ((hu huI.2).trans (hright u ⟨huI.1.le, huI.2⟩))

/-- The parameter of the finger along the axis: a tilted line raised by the profile to just
beyond `m`. -/
def axisParam (a m α R x : ℝ) : ℝ := a + α * R * x + (m + R ^ 2 - a) * fingerProfile (x ^ 2)

/-- The velocity of the parameter along the axis. -/
def axisRate (a m α R x : ℝ) : ℝ := α * R + (m + R ^ 2 - a) * axisSlope x

/-- The height along the axis, tilted. -/
def axisHeight (Z : ℝ → ℝ) (a m α μ R x : ℝ) : ℝ := Z (axisParam a m α R x) + μ * R * x

/-- The derivative of the height along the axis. -/
def axisDeriv (Z : ℝ → ℝ) (a m α μ R x : ℝ) : ℝ :=
  deriv Z (axisParam a m α R x) * axisRate a m α R x + μ * R

/-- Its second derivative. -/
def axisSecond (Z : ℝ → ℝ) (a m α R x : ℝ) : ℝ :=
  deriv (deriv Z) (axisParam a m α R x) * axisRate a m α R x ^ 2 +
    deriv Z (axisParam a m α R x) * ((m + R ^ 2 - a) * axisCurvature x)

lemma hasDerivAt_axisParam (a m α R x : ℝ) :
    HasDerivAt (axisParam a m α R) (axisRate a m α R x) x :=
  (((hasDerivAt_id' x).const_mul (α * R)).const_add a).fun_add
    ((hasDerivAt_axis x).const_mul _) |>.congr_deriv (by simp [axisRate])

lemma hasDerivAt_axisHeight {Z : ℝ → ℝ} (hZ : ContDiff ℝ ∞ Z) (a m α μ R x : ℝ) :
    HasDerivAt (axisHeight Z a m α μ R) (axisDeriv Z a m α μ R x) x :=
  ((((hZ.differentiable (by simp)) _).hasDerivAt.comp x (hasDerivAt_axisParam a m α R x)).fun_add
    ((hasDerivAt_id' x).const_mul (μ * R))).congr_deriv (by simp [axisDeriv])

lemma hasDerivAt_axisDeriv {Z : ℝ → ℝ} (hZ : ContDiff ℝ ∞ Z) {a m α μ R x : ℝ}
    (h : x ^ 2 < 1) :
    HasDerivAt (axisDeriv Z a m α μ R) (axisSecond Z a m α R x) x := by
  have hZ' := (contDiff_infty_iff_deriv.1 hZ).2.differentiable (by simp)
  refine ((((hZ' _).hasDerivAt.comp x (hasDerivAt_axisParam a m α R x)).fun_mul
    (((hasDerivAt_axisSlope h).const_mul (m + R ^ 2 - a)).const_add (α * R))).add_const
      (μ * R)).congr_deriv ?_
  simp [axisSecond, axisRate]
  ring

lemma continuous_axisSlope : Continuous axisSlope := by
  have h : fingerSlope = deriv fingerProfile := funext fun v => (hasDerivAt_fingerProfile v).deriv.symm
  have hc : Continuous fingerSlope := h ▸ contDiff_fingerProfile.continuous_deriv (by simp)
  exact (continuous_const.mul continuous_id).mul (hc.comp (continuous_pow 2))

lemma continuous_axisDeriv {Z : ℝ → ℝ} (hZ : ContDiff ℝ ∞ Z) (a m α μ R : ℝ) :
    Continuous (axisDeriv Z a m α μ R) :=
  (((hZ.continuous_deriv (by simp)).comp (continuous_iff_continuousAt.2 fun x =>
    (hasDerivAt_axisParam a m α R x).continuousAt)).mul
      (continuous_const.add (continuous_const.mul continuous_axisSlope))).add continuous_const

variable {Z : ℝ → ℝ} {a m α μ : ℝ}

lemma abs_axisSlope {x : ℝ} (h : x ^ 2 < 1) :
    |axisSlope x| = 2 * |x| * (fingerProfile (x ^ 2) / (1 - x ^ 2) ^ 2) := by
  rw [axisSlope, abs_mul, abs_mul, abs_two, abs_of_nonpos (fingerSlope_nonpos _), fingerSlope,
    if_pos h, neg_div, neg_neg]

/-- In the middle of the finger the height follows the profile. -/
lemma axisDeriv_sign_middle {R x δ s c e u : ℝ} (hR : 0 < R) (ham : a < m) (hδ : 0 < δ)
    (hs1 : s < 1)
    (hδx : δ ≤ |x|) (hxs : |x| ≤ s) (hc : 0 < c) (hcZ : ∀ t ∈ Icc (a - e) u, c ≤ deriv Z t)
    (hlow : a - e ≤ axisParam a m α R x) (hφδ : fingerProfile (δ ^ 2) < 1)
    (hRu : |α| * R + R ^ 2 < u - (a + (m - a) * fingerProfile (δ ^ 2)))
    (hRα : |α| * R < (m - a) * (2 * δ * fingerProfile (s ^ 2)) / 2)
    (hRμ : |μ| * R < c * ((m - a) * (2 * δ * fingerProfile (s ^ 2)) / 2)) :
    (0 < x → axisDeriv Z a m α μ R x < 0) ∧ (x < 0 → 0 < axisDeriv Z a m α μ R x) := by
  have hx1 := hδx
  have hx2 := hxs
  set T₀ := m - a with hT₀d
  have hT₀ : 0 < T₀ := sub_pos.2 ham
  set T := m + R ^ 2 - a with hTd
  have hT : T = T₀ + R ^ 2 := by rw [hTd, hT₀d]; ring
  have hT0T : T₀ ≤ T := by rw [hT]; linarith [sq_nonneg R]
  set q := axisDeriv Z a m α μ R with hqd
  set τ := axisParam a m α R with hτd
  have hqv : ∀ x, q x = deriv Z (τ x) * (α * R + T * axisSlope x) + μ * R := fun x => rfl
  have hτv : ∀ x, τ x = a + α * R * x + T * fingerProfile (x ^ 2) := fun x => rfl
  have htilt : ∀ x : ℝ, |x| ≤ 1 → |α * R * x| ≤ |α| * R := fun x hx => by
    rw [abs_mul, abs_mul, abs_of_pos hR]
    exact mul_le_of_le_one_right (by positivity) hx
  have hφmono : ∀ {x y : ℝ}, |y| ≤ |x| → fingerProfile (x ^ 2) ≤ fingerProfile (y ^ 2) :=
    fun {x y} h => fingerProfile_antitone (sq_le_sq.2 h)
  set A := 2 * δ * fingerProfile (s ^ 2) with hAd
  have hA : 0 < A := mul_pos (by linarith)
    (fingerProfile_pos (by nlinarith [(abs_nonneg x).trans hxs]))
  have hx : |x| ≤ 1 := hx2.trans hs1.le
  have hτu : τ x ≤ u := by
    rw [hτv]
    have h1 : fingerProfile (x ^ 2) ≤ fingerProfile (δ ^ 2) := hφmono (by rwa [abs_of_pos hδ])
    have h2 : T * fingerProfile (x ^ 2) ≤ T₀ * fingerProfile (δ ^ 2) + R ^ 2 := by
      rw [hT]
      nlinarith [mul_le_mul_of_nonneg_left h1 hT₀.le, mul_le_mul_of_nonneg_left
        (h1.trans hφδ.le) (sq_nonneg R)]
    linarith [(abs_le.1 (htilt x hx)).2, hRu]
  have hZc' : c ≤ deriv Z (τ x) := hcZ _ ⟨hlow, hτu⟩
  have hx2' : x ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one x).2 (hx2.trans_lt hs1)
  have hslope : A ≤ |axisSlope x| := by
    rw [abs_axisSlope hx2']
    have h1 : fingerProfile (s ^ 2) ≤ fingerProfile (x ^ 2) :=
      hφmono (by rwa [abs_of_pos (show 0 < s by linarith)])
    have h2 : fingerProfile (x ^ 2) ≤ fingerProfile (x ^ 2) / (1 - x ^ 2) ^ 2 :=
      le_div_self (fingerProfile_nonneg _) (pow_pos (sub_pos.2 hx2') 2)
        (pow_le_one₀ (by linarith) (by nlinarith [sq_nonneg x]))
    calc A ≤ 2 * |x| * fingerProfile (x ^ 2) := by
          rw [hAd]
          exact mul_le_mul (by linarith) h1 (fingerProfile_nonneg _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hsgn : x * axisSlope x ≤ 0 := by
    rw [axisSlope, show x * (2 * x * fingerSlope (x ^ 2)) = (2 * (x * x)) * fingerSlope (x ^ 2)
      by ring]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two (mul_self_nonneg x))
      (fingerSlope_nonpos _)
  have hTA : T₀ * A ≤ T * |axisSlope x| := mul_le_mul hT0T hslope hA.le (by linarith)
  have hTA' : 0 < T₀ * A := by positivity
  have hαR : |α * R| < T₀ * A / 2 := by rw [abs_mul, abs_of_pos hR]; exact hRα
  have hμR : |μ * R| < c * (T₀ * A / 2) := by rw [abs_mul, abs_of_pos hR]; exact hRμ
  constructor <;> intro h0
  · have hsl : axisSlope x ≤ 0 := not_lt.1 fun h => hsgn.not_gt (mul_pos h0 h)
    rw [abs_of_nonpos hsl] at hTA
    have h3 : α * R + T * axisSlope x ≤ -(T₀ * A / 2) := by linarith [(abs_lt.1 hαR).2]
    have h4 : deriv Z (τ x) * (α * R + T * axisSlope x) ≤ c * -(T₀ * A / 2) :=
      (mul_le_mul_of_nonneg_left h3 (hc.le.trans hZc')).trans
        (mul_le_mul_of_nonpos_right hZc' (by linarith))
    rw [hqv]
    linarith [(abs_lt.1 hμR).2]
  · have hsl : 0 ≤ axisSlope x := not_lt.1 fun h => hsgn.not_gt (mul_pos_of_neg_of_neg h0 h)
    rw [abs_of_nonneg hsl] at hTA
    have h3 : T₀ * A / 2 ≤ α * R + T * axisSlope x := by linarith [(abs_lt.1 hαR).1]
    have h4 : c * (T₀ * A / 2) ≤ deriv Z (τ x) * (α * R + T * axisSlope x) :=
      mul_le_mul hZc' h3 (by linarith) (hc.le.trans hZc')
    rw [hqv]
    linarith [(abs_lt.1 hμR).1]

/-- Near the centre of the finger the parameter at a zero of the derivative is short of `m`,
where everything falls. -/
lemma axisDeriv_zero_centre {R x δ e B : ℝ} (hZ : ContDiff ℝ ∞ Z) (hR : 0 < R) (ham : a < m)
    (hm : deriv Z m = 0) (he : 0 < e) (hwin₀ : ∀ t ∈ Icc (m - e) (m + e), deriv (deriv Z) t < 0)
    (hB0 : 0 ≤ B) (hB : ∀ t ∈ Icc m (m + e), |deriv (deriv Z) t| ≤ B) (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2) (hδφ : 1 - e / (4 * (m - a)) ≤ fingerProfile (δ ^ 2)) (hx : |x| ≤ δ)
    (hR2 : R ^ 2 ≤ e / 4 ∧ R ^ 2 ≤ m - a) (hRα : |α| * R < e / 2 ∧ |α| * R < m - a)
    (hRc : B * ((1 + α ^ 2 / (2 * (m - a))) * R) * (5 * (m - a)) < |μ|)
    (h0 : axisDeriv Z a m α μ R x = 0) :
    0 < deriv Z (axisParam a m α R x) ∧ axisSecond Z a m α R x < 0 := by
  have hZ1 := (contDiff_infty_iff_deriv.1 hZ).2
  have hZ1c : Continuous (deriv Z) := hZ1.continuous
  set T₀ := m - a with hT₀d
  have hT₀ : 0 < T₀ := sub_pos.2 ham
  set K := 1 + α ^ 2 / (2 * T₀) with hKd
  have hK : 0 < K := by positivity
  set T := m + R ^ 2 - a with hTd
  have hT : T = T₀ + R ^ 2 := by rw [hTd, hT₀d]; ring
  have hT0T : T₀ ≤ T := by rw [hT]; linarith [sq_nonneg R]
  have hT2 : T ≤ 2 * T₀ := by rw [hT]; linarith [hR2.2]
  set q := axisDeriv Z a m α μ R with hqd
  set τ := axisParam a m α R with hτd
  have hqv : ∀ x, q x = deriv Z (τ x) * (α * R + T * axisSlope x) + μ * R := fun x => rfl
  have hτv : ∀ x, τ x = a + α * R * x + T * fingerProfile (x ^ 2) := fun x => rfl
  have htilt : ∀ x : ℝ, |x| ≤ 1 → |α * R * x| ≤ |α| * R := fun x hx => by
    rw [abs_mul, abs_mul, abs_of_pos hR]
    exact mul_le_of_le_one_right (by positivity) hx
  have hφmono : ∀ {x y : ℝ}, |y| ≤ |x| → fingerProfile (x ^ 2) ≤ fingerProfile (y ^ 2) :=
    fun {x y} h => fingerProfile_antitone (sq_le_sq.2 h)
  have hx1 : |x| ≤ 1 := hx.trans (by linarith)
  have hx2 : x ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]; nlinarith [abs_nonneg x]
  have hwin : τ x ∈ Icc (m - e) (m + e) := ⟨by
    rw [hτv]
    have h1 : fingerProfile (δ ^ 2) ≤ fingerProfile (x ^ 2) := hφmono (by rwa [abs_of_pos hδ])
    have h2 : T₀ * (1 - e / (4 * T₀)) ≤ T * fingerProfile (x ^ 2) :=
      (mul_le_mul_of_nonneg_left (hδφ.trans h1) hT₀.le).trans
        (mul_le_mul_of_nonneg_right hT0T (fingerProfile_nonneg _))
    have h3 : T₀ * (1 - e / (4 * T₀)) = T₀ - e / 4 := by field_simp
    linarith [(abs_le.1 (htilt x hx1)).1, hRα.1], by
    rw [hτv]
    have : T * fingerProfile (x ^ 2) ≤ T := mul_le_of_le_one_right (by linarith)
      ((fingerProfile_le (sq_nonneg x)).trans
        (by rw [div_le_one (by positivity)]; linarith [sq_nonneg x]))
    linarith [(abs_le.1 (htilt x hx1)).2, hRα.1, hR2.1]⟩
  have hanti : StrictAntiOn (deriv Z) (Icc (m - e) (m + e)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hZ1c.continuousOn fun t ht =>
      hwin₀ t (interior_subset ht)
  have hmmem : m ∈ Icc (m - e) (m + e) := ⟨by linarith, by linarith⟩
  have hlt : τ x < m := by
    by_contra hge
    have hge' : m ≤ τ x := not_lt.1 hge
    have hrate : |α * R + T * axisSlope x| ≤ 5 * T₀ := by
      have hsl : |axisSlope x| ≤ 2 := by
        rw [abs_axisSlope (by linarith)]
        have h1 : fingerProfile (x ^ 2) / (1 - x ^ 2) ^ 2 ≤ 1 / (3 / 4) ^ 2 :=
          div_le_div₀ zero_le_one ((fingerProfile_le (sq_nonneg x)).trans
            (by rw [div_le_one (by positivity)]; linarith [sq_nonneg x])) (by norm_num)
            (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
        calc 2 * |x| * _ ≤ 2 * (1 / 2) * (1 / (3 / 4) ^ 2) :=
              mul_le_mul (by linarith) h1 (div_nonneg (fingerProfile_nonneg _) (sq_nonneg _))
                (by norm_num)
          _ ≤ 2 := by norm_num
      calc _ ≤ |α * R| + |T * axisSlope x| := abs_add_le _ _
        _ ≤ T₀ + 2 * T₀ * 2 := by
            refine add_le_add ?_ ?_
            · rw [abs_mul, abs_of_pos hR]; exact hRα.2.le
            · rw [abs_mul, abs_of_pos (by linarith : 0 < T)]
              exact mul_le_mul hT2 hsl (abs_nonneg _) (by linarith)
        _ = _ := by ring
    have hover : τ x - m ≤ K * R ^ 2 := by
      have h1 : fingerProfile (x ^ 2) ≤ 1 - x ^ 2 / 2 := (fingerProfile_le (sq_nonneg x)).trans <| by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg x]
      have h2 : T * fingerProfile (x ^ 2) ≤ T - T₀ * (x ^ 2 / 2) :=
        (mul_le_mul_of_nonneg_left h1 (by linarith)).trans
          (by nlinarith [mul_le_mul_of_nonneg_right hT0T (by positivity : 0 ≤ x ^ 2 / 2)])
      have h3 : α * R * x - T₀ * (x ^ 2 / 2) ≤ α ^ 2 / (2 * T₀) * R ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (α * R - T₀ * x)]
      have h4 : T = m + R ^ 2 - a := hTd
      have h5 : K * R ^ 2 = R ^ 2 + α ^ 2 / (2 * T₀) * R ^ 2 := by rw [hKd]; ring
      rw [hτv]
      linarith
    have hmvt : |deriv Z (τ x)| ≤ B * (τ x - m) := by
      have := (convex_Icc m (τ x)).norm_image_sub_le_of_norm_deriv_le (f := deriv Z)
        (fun t _ => (hZ1.differentiable (by simp)).differentiableAt)
        (fun t ht => hB t ⟨ht.1, ht.2.trans hwin.2⟩)
        (left_mem_Icc.2 hge') (right_mem_Icc.2 hge')
      simpa [hm, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hge')] using this
    have h1 : |deriv Z (τ x) * (α * R + T * axisSlope x)| < |μ * R| := by
      calc _ = |deriv Z (τ x)| * |α * R + T * axisSlope x| := abs_mul _ _
        _ ≤ B * (K * R ^ 2) * (5 * T₀) :=
            mul_le_mul (hmvt.trans (mul_le_mul_of_nonneg_left hover hB0)) hrate (abs_nonneg _)
              (by positivity)
        _ = B * (K * R) * (5 * T₀) * R := by ring
        _ < |μ| * R := mul_lt_mul_of_pos_right hRc hR
        _ = _ := by rw [abs_mul, abs_of_pos hR]
    rw [hqv, add_eq_zero_iff_eq_neg] at h0
    rw [h0, abs_neg] at h1
    exact lt_irrefl _ h1
  have hZ0 : 0 < deriv Z (τ x) := hm ▸ hanti hwin hmmem hlt
  refine ⟨hZ0, add_neg_of_nonpos_of_neg
    (mul_nonpos_of_nonpos_of_nonneg (hwin₀ _ hwin).le (sq_nonneg _))
    (mul_neg_of_pos_of_neg hZ0 (mul_neg_of_pos_of_neg (by linarith) ?_))⟩
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (by nlinarith [pow_le_pow_left₀ (sq_nonneg x) hx2 2]) (fingerProfile_pos (by linarith)))
    (pow_pos (by linarith) 4)

/-- Near the rim of the finger the derivative rises at its zeros. -/
lemma axisSecond_pos_rim {R x z B : ℝ} (hR : 0 < R) (ham : a < m) (hz : 0 < z)
    (hx : x ∈ Ioo (9 / 10 : ℝ) 1) (hw1 : z / 2 < deriv Z (axisParam a m α R x))
    (hV : 0 < deriv Z a * α + μ)
    (hw2 : (deriv Z a * α + μ) / 2 < deriv Z (axisParam a m α R x) * α + μ)
    (hτB : |deriv (deriv Z) (axisParam a m α R x)| ≤ B)
    (hRr : B * μ ^ 2 * R < (z / 2) ^ 2 * (9 / 10 * ((deriv Z a * α + μ) / 2)))
    (h0 : axisDeriv Z a m α μ R x = 0) : 0 < axisSecond Z a m α R x := by
  set V₀ := deriv Z a * α + μ
  set T := m + R ^ 2 - a with hTd
  have hT0 : 0 ≤ T := by rw [hTd]; linarith [sq_nonneg R]
  set q := axisDeriv Z a m α μ R with hqd
  set τ := axisParam a m α R with hτd
  have hqv : ∀ x, q x = deriv Z (τ x) * (α * R + T * axisSlope x) + μ * R := fun x => rfl
  set d := deriv Z (τ x) with hdd
  have hd : 0 < d := by linarith
  have hxw : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hcurv : 9 / 10 * -axisSlope x ≤ axisCurvature x := by
    rw [axisSlope, fingerSlope, if_pos (by linarith : x ^ 2 < 1), axisCurvature]
    have hφ := fingerProfile_nonneg (x ^ 2)
    rw [show 9 / 10 * -(2 * x * (-fingerProfile (x ^ 2) / (1 - x ^ 2) ^ 2)) =
      (9 / 10 * (2 * x) * (1 - x ^ 2) ^ 2) * fingerProfile (x ^ 2) / (1 - x ^ 2) ^ 4 by
        field_simp]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hφ) (by positivity)
    have h4 : (9 / 10 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith [hx.1]) 4
    have h5 : (1 - x ^ 2) ^ 2 ≤ 1 / 25 :=
      (pow_le_pow_left₀ hxw.le (show 1 - x ^ 2 ≤ 1 / 5 by nlinarith [hx.1]) 2).trans
        (by norm_num)
    have h6 : 9 / 10 * (2 * x) * (1 - x ^ 2) ^ 2 ≤ 9 / 10 * 2 * (1 / 25) :=
      mul_le_mul (by linarith [hx.2]) h5 (sq_nonneg _) (by norm_num)
    norm_num at h4 h6
    linarith
  rw [hqv, ← hdd, add_eq_zero_iff_eq_neg] at h0
  have hrate : (α * R + T * axisSlope x) ^ 2 * d ^ 2 = μ ^ 2 * R ^ 2 := by
    rw [← mul_pow, mul_comm _ d, h0]; ring
  have hslope : d * (T * -axisSlope x) = R * (d * α + μ) := by linear_combination -h0
  have hmain : 9 / 10 * (R * (V₀ / 2)) ≤ d * (T * axisCurvature x) := by
    calc 9 / 10 * (R * (V₀ / 2)) ≤ 9 / 10 * (d * (T * -axisSlope x)) := by
          rw [hslope]; gcongr
      _ = d * (T * (9 / 10 * -axisSlope x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcurv hT0) hd.le
  have herr : d ^ 2 * |deriv (deriv Z) (τ x) * (α * R + T * axisSlope x) ^ 2| <
      d ^ 2 * (9 / 10 * (R * (V₀ / 2))) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (_ : ℝ))]
    calc d ^ 2 * (|deriv (deriv Z) (τ x)| * (α * R + T * axisSlope x) ^ 2)
        = |deriv (deriv Z) (τ x)| * (μ ^ 2 * R ^ 2) := by rw [← hrate]; ring
      _ ≤ B * μ ^ 2 * R * R := by
          rw [show B * μ ^ 2 * R * R = B * (μ ^ 2 * R ^ 2) by ring]
          exact mul_le_mul_of_nonneg_right hτB (by positivity)
      _ < (z / 2) ^ 2 * (9 / 10 * (V₀ / 2)) * R := mul_lt_mul_of_pos_right hRr hR
      _ = (z / 2) ^ 2 * (9 / 10 * (R * (V₀ / 2))) := by ring
      _ ≤ _ := by gcongr
  have := (abs_lt.1 (lt_of_mul_lt_mul_left herr (sq_nonneg d))).1
  show 0 < deriv (deriv Z) (τ x) * (α * R + T * axisSlope x) ^ 2 +
    d * (T * axisCurvature x)
  linarith

/-- On the side that the tilt favours the finger passes the level of `m`, so the maximum of the
height along the axis is above it. -/
lemma lt_axisHeight_max {R δ u x₀ : ℝ} (hZ : ContDiff ℝ ∞ Z) (hR : 0 < R) (hμ : μ ≠ 0)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hum : u < m)
    (hRu : |α| * R + R ^ 2 < u - (a + (m - a) * fingerProfile (δ ^ 2)))
    (hφδ : fingerProfile (δ ^ 2) < 1)
    (hl : ∀ y ∈ Ico (-δ) x₀, 0 ≤ axisDeriv Z a m α μ R y)
    (hr : ∀ y ∈ Ioc x₀ δ, axisDeriv Z a m α μ R y ≤ 0) :
    Z m < axisHeight Z a m α μ R x₀ := by
  set τ := axisParam a m α R with hτd
  have hτv : ∀ x, τ x = a + α * R * x + (m + R ^ 2 - a) * fingerProfile (x ^ 2) := fun x => rfl
  have hHd := hasDerivAt_axisHeight (μ := μ) hZ a m α
  obtain ⟨x, hx, hxm, hxμ⟩ : ∃ x, |x| ≤ δ ∧ τ x = m ∧ 0 < μ * x := by
    have hτ0 : m < τ 0 := by
      rw [hτv]
      simp only [mul_zero, zero_pow two_ne_zero, fingerProfile_zero]
      nlinarith
    have hend : ∀ x, |x| = δ → τ x < m := fun x hx => by
      have h2 : x ^ 2 = δ ^ 2 := by rw [← sq_abs, hx]
      have htilt : |α * R * x| ≤ |α| * R := by
        rw [abs_mul, abs_mul, abs_of_pos hR]
        exact mul_le_of_le_one_right (by positivity) (hx.le.trans hδ1)
      rw [hτv, h2]
      nlinarith [(abs_le.1 htilt).2, mul_le_mul_of_nonneg_left hφδ.le (sq_nonneg R)]
    have hτc : Continuous τ := continuous_iff_continuousAt.2 fun x =>
      (hasDerivAt_axisParam a m α R x).continuousAt
    rcases lt_or_gt_of_ne hμ with h | h
    · obtain ⟨x, hx, hxm⟩ := intermediate_value_Ioo (show -δ ≤ 0 by linarith)
        hτc.continuousOn ⟨hend (-δ) (by rw [abs_neg, abs_of_pos hδ]), hτ0⟩
      exact ⟨x, abs_le.2 ⟨hx.1.le, by linarith [hx.2]⟩, hxm, mul_pos_of_neg_of_neg h hx.2⟩
    · obtain ⟨x, hx, hxm⟩ := intermediate_value_Ioo' hδ.le hτc.continuousOn
        ⟨hend δ (abs_of_pos hδ), hτ0⟩
      exact ⟨x, abs_le.2 ⟨by linarith [hx.1], hx.2.le⟩, hxm, mul_pos h hx.1⟩
  calc Z m < axisHeight Z a m α μ R x := by
        rw [axisHeight, ← hτd, hxm]
        linarith [mul_pos hR hxμ]
    _ ≤ axisHeight Z a m α μ R x₀ := by
        rcases le_total x x₀ with h | h
        · exact monotoneOn_of_deriv_nonneg (convex_Icc x x₀)
            (fun y _ => (hHd R y).continuousAt.continuousWithinAt)
            (fun y _ => (hHd R y).differentiableAt.differentiableWithinAt)
            (fun y hy => by
              rw [interior_Icc] at hy
              rw [(hHd R y).deriv]
              exact hl y ⟨by linarith [(abs_le.1 hx).1, hy.1], hy.2⟩)
            (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
        · exact antitoneOn_of_deriv_nonpos (convex_Icc x₀ x)
            (fun y _ => (hHd R y).continuousAt.continuousWithinAt)
            (fun y _ => (hHd R y).differentiableAt.differentiableWithinAt)
            (fun y hy => by
              rw [interior_Icc] at hy
              rw [(hHd R y).deriv]
              exact hr y ⟨hy.1, by linarith [(abs_le.1 hx).2, hy.2]⟩)
            (left_mem_Icc.2 h) (right_mem_Icc.2 h) h

/-- The maximum along the axis is at most the tilt above the level of `m`. -/
lemma axisHeight_le_max {R δ e e' x₀ : ℝ} (hZ : ContDiff ℝ ∞ Z) (hR : 0 < R)
    (hm : deriv Z m = 0) (hwin₀ : ∀ t ∈ Icc (m - e) (m + e), deriv (deriv Z) t < 0) (he : 0 < e)
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hx₀ : |x₀| ≤ δ) (hlow : a - e' ≤ axisParam a m α R x₀)
    (hhigh : axisParam a m α R x₀ ≤ m + e) (hd : 0 < deriv Z (axisParam a m α R x₀))
    (hrise : ∀ t ∈ Ioo (a - e') m, 0 ≤ deriv Z t) :
    axisHeight Z a m α μ R x₀ ≤ Z m + |μ| * R := by
  have hlt : axisParam a m α R x₀ ≤ m := by
    by_contra hgt
    have hanti : StrictAntiOn (deriv Z) (Icc (m - e) (m + e)) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (contDiff_infty_iff_deriv.1 hZ).2.continuous.continuousOn fun t ht =>
        hwin₀ t (interior_subset ht)
    have := hanti ⟨by linarith, by linarith⟩ ⟨by linarith [not_le.1 hgt], hhigh⟩ (not_le.1 hgt)
    linarith
  have h1 : Z (axisParam a m α R x₀) ≤ Z m :=
    monotoneOn_of_deriv_nonneg (convex_Icc (a - e') m) hZ.continuous.continuousOn
      (hZ.differentiable (by simp)).differentiableOn (fun y hy => hrise y (by rwa [interior_Icc] at hy))
      ⟨hlow, hlt⟩ (right_mem_Icc.2 (hlow.trans hlt)) hlt
  have h2 : |μ * R * x₀| ≤ |μ| * R := by
    rw [abs_mul, abs_mul, abs_of_pos hR]
    exact mul_le_of_le_one_right (by positivity) (hx₀.trans (by linarith))
  rw [axisHeight]
  linarith [(abs_le.1 h2).2]

/-- For a small finger the height along the axis has two critical points on `[-1, 1]`, both
non-degenerate: a maximum just above the level of `m` and, further out, a minimum near the level
of `a`. -/
theorem eventually_axis (hZ : ContDiff ℝ ∞ Z) (ham : a < m)
    (hpos : ∀ t ∈ Ico a m, 0 < deriv Z t) (hm : deriv Z m = 0) (hm2 : deriv (deriv Z) m < 0)
    (hμ : μ ≠ 0) (hV : 0 < deriv Z a * α + μ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R in 𝓝[>] (0 : ℝ), ∃ x₀ x₁ : ℝ, -1 < x₀ ∧ x₀ < x₁ ∧ x₁ < 1 ∧ 0 < x₁ ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, axisDeriv Z a m α μ R x = 0 → x = x₀ ∨ x = x₁) ∧
      axisDeriv Z a m α μ R x₀ = 0 ∧ axisSecond Z a m α R x₀ < 0 ∧
      axisDeriv Z a m α μ R x₁ = 0 ∧ 0 < axisSecond Z a m α R x₁ ∧
      0 < deriv Z (axisParam a m α R x₀) ∧ 0 < deriv Z (axisParam a m α R x₁) ∧
      (∀ x ∈ Ioo x₀ x₁, axisDeriv Z a m α μ R x < 0) ∧
      (∀ x ∈ Ioc x₁ 1, 0 < axisDeriv Z a m α μ R x) ∧
      axisParam a m α R x₁ ∈ Ioo (a - η) (a + η) ∧
      axisHeight Z a m α μ R x₀ ∈ Ioo (Z m) (Z m + η) ∧
      axisHeight Z a m α μ R x₁ ∈ Ioo (Z a - η) (Z a + η) := by
  have hZc : Continuous Z := hZ.continuous
  have hZ1 := (contDiff_infty_iff_deriv.1 hZ).2
  have hZ1c : Continuous (deriv Z) := hZ1.continuous
  have hZ2c : Continuous (deriv (deriv Z)) := hZ1.continuous_deriv (by simp)
  set T₀ := m - a with hT₀d
  have hT₀ : 0 < T₀ := sub_pos.2 ham
  set V₀ := deriv Z a * α + μ
  have hZa : 0 < deriv Z a := hpos a ⟨le_rfl, ham⟩
  -- the windows round `m` and round `a`
  obtain ⟨η₀, hη₀, hη₀Z⟩ := Metric.eventually_nhds_iff.1
    (hZ2c.continuousAt.eventually (gt_mem_nhds hm2))
  obtain ⟨η₁, hη₁, hη₁Z⟩ := Metric.eventually_nhds_iff.1
    ((hZ1c.continuousAt.eventually (lt_mem_nhds (half_lt_self hZa))).and
      (((hZ1c.mul continuous_const).add continuous_const).continuousAt.eventually
        (lt_mem_nhds (show V₀ / 2 < deriv Z a * α + μ from half_lt_self hV)) |>.and
      ((hZc.continuousAt.eventually (Metric.ball_mem_nhds _ (half_pos hη))).and
        (Metric.ball_mem_nhds a hη))))
  set e₀ := min (η₀ / 2) T₀ with he₀d
  set e₁ := min (η₁ / 2) T₀ with he₁d
  have he₀ : 0 < e₀ := lt_min (half_pos hη₀) hT₀
  have he₁ : 0 < e₁ := lt_min (half_pos hη₁) hT₀
  have hwin₀ : ∀ t ∈ Icc (m - e₀) (m + e₀), deriv (deriv Z) t < 0 := fun t ht => hη₀Z (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_left (η₀ / 2) T₀])
  have hwin₁ : ∀ t ∈ Icc (a - e₁) (a + e₁), deriv Z a / 2 < deriv Z t ∧
      V₀ / 2 < deriv Z t * α + μ ∧ dist (Z t) (Z a) < η / 2 ∧ dist t a < η := fun t ht => hη₁Z (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_left (η₁ / 2) T₀])
  -- the zones along the axis
  obtain ⟨δ, hδ, hδ2, hδφ⟩ : ∃ δ > 0, δ ≤ 1 / 2 ∧
      1 - e₀ / (4 * T₀) ≤ fingerProfile (δ ^ 2) := by
    have h := (contDiff_fingerProfile.continuous.comp (continuous_pow 2)).tendsto (0 : ℝ)
    simp only [comp_apply, zero_pow two_ne_zero, fingerProfile_zero] at h
    obtain ⟨δ', hδ', hδ'φ⟩ := Metric.eventually_nhds_iff.1 (h.eventually
      (lt_mem_nhds (show 1 - e₀ / (4 * T₀) < 1 by linarith [div_pos he₀ (by linarith : 0 < 4 * T₀)])))
    refine ⟨min (δ' / 2) (1 / 2), lt_min (half_pos hδ') (by norm_num), min_le_right _ _, ?_⟩
    exact (hδ'φ (by
      rw [Real.dist_0_eq_abs, abs_of_pos (lt_min (half_pos hδ') (by norm_num))]
      linarith [min_le_left (δ' / 2) (1 / 2 : ℝ)])).le
  obtain ⟨s, hs9, hs1, hsφ⟩ : ∃ s : ℝ, 9 / 10 ≤ s ∧ s < 1 ∧
      2 * T₀ * fingerProfile (s ^ 2) < e₁ / 2 := by
    have hcont : Continuous fun x : ℝ => 2 * T₀ * fingerProfile (x ^ 2) :=
      continuous_const.mul (contDiff_fingerProfile.continuous.comp (continuous_pow 2))
    have h := hcont.tendsto (1 : ℝ)
    simp only [one_pow, fingerProfile_of_one_le le_rfl, mul_zero] at h
    obtain ⟨x, hx, hxI⟩ := (((h.eventually (gt_mem_nhds (half_pos he₁))).filter_mono
      nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT (show (9 / 10 : ℝ) < 1 by norm_num))).exists
    exact ⟨x, hxI.1.le, hxI.2, hx⟩
  have hδs : δ ≤ s := hδ2.trans (by linarith)
  have hδ0 : 0 < δ ^ 2 := by positivity
  have hφδ : fingerProfile (δ ^ 2) < 1 :=
    (fingerProfile_le hδ0.le).trans_lt (by rw [div_lt_one (by positivity)]; linarith)
  set u := (a + T₀ * fingerProfile (δ ^ 2) + m) / 2 with hud
  have hTδ : T₀ * fingerProfile (δ ^ 2) < T₀ := by
    nlinarith [mul_pos hT₀ (sub_pos.2 hφδ)]
  have hum : u < m := by rw [hud]; linarith
  have hau : a < u := by
    rw [hud]; linarith [mul_nonneg hT₀.le (fingerProfile_nonneg (δ ^ 2))]
  obtain ⟨c, hc, hcZ⟩ : ∃ c > 0, ∀ t ∈ Icc (a - e₁) u, c ≤ deriv Z t := by
    obtain ⟨t₀, ht₀, htm⟩ := (isCompact_Icc (a := a - e₁) (b := u)).exists_isMinOn
      (nonempty_Icc.2 (by linarith)) hZ1c.continuousOn
    refine ⟨deriv Z t₀, ?_, fun t ht => htm ht⟩
    rcases le_or_gt a t₀ with h | h
    · exact hpos t₀ ⟨h, ht₀.2.trans_lt hum⟩
    · linarith [(hwin₁ t₀ ⟨ht₀.1, by linarith⟩).1]
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := a - e₁) (b := m + e₀)).exists_bound_of_continuousOn
    hZ2c.continuousOn
  set B := |B₀| with hBd
  have hB : ∀ t ∈ Icc (a - e₁) (m + e₀), |deriv (deriv Z) t| ≤ B := fun t ht =>
    (hB₀ t ht).trans (le_abs_self _)
  set A := 2 * δ * fingerProfile (s ^ 2) with hAd
  have hA : 0 < A := mul_pos (by linarith) (fingerProfile_pos (by nlinarith))
  set K := 1 + α ^ 2 / (2 * T₀) with hKd
  have hK : 0 < K := by positivity
  have hsmall : ∀ {f : ℝ → ℝ}, Continuous f → f 0 = 0 → ∀ {v : ℝ}, 0 < v →
      ∀ᶠ R in 𝓝[>] (0 : ℝ), f R < v := fun {f} hf h0 {v} hv =>
    (hf.continuousAt.eventually (gt_mem_nhds (by rwa [h0]))).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,
    hsmall (f := fun R => |α| * R) (by fun_prop) (by simp)
      (lt_min (lt_min (half_pos he₀) (half_pos he₁)) (lt_min hT₀ (by positivity : 0 < T₀ * A / 2))),
    hsmall (f := fun R => R ^ 2) (by fun_prop) (by simp)
      (lt_min (lt_min (by positivity : 0 < e₀ / 4) hT₀) hT₀),
    hsmall (f := fun R => |α| * R + R ^ 2) (by fun_prop) (by simp) (sub_pos.2 hum)
      |>.and (hsmall (f := fun R => |α| * R + R ^ 2) (by fun_prop) (by simp)
        (show 0 < u - (a + T₀ * fingerProfile (δ ^ 2)) by rw [hud]; linarith)),
    hsmall (f := fun R => |μ| * R) (by fun_prop) (by simp)
      (lt_min (by positivity : 0 < c * (T₀ * A / 2)) (half_pos hη)),
    hsmall (f := fun R => B * (K * R) * (5 * T₀)) (by fun_prop) (by simp) (abs_pos.2 hμ),
    hsmall (f := fun R => B * μ ^ 2 * R) (by fun_prop) (by simp)
      (show 0 < (deriv Z a / 2) ^ 2 * (9 / 10 * (V₀ / 2)) by positivity)]
    with R hR hRα hR2 hRu hRμ hRc hRr
  replace hR : 0 < R := hR
  simp only [lt_min_iff] at hRα hR2 hRμ
  set T := m + R ^ 2 - a with hTd
  have hT : T = T₀ + R ^ 2 := by rw [hTd, hT₀d]; ring
  have hT0T : T₀ ≤ T := by rw [hT]; linarith [sq_nonneg R]
  have hT2 : T ≤ 2 * T₀ := by rw [hT]; linarith [hR2.2]
  set q := axisDeriv Z a m α μ R with hqd
  set τ := axisParam a m α R with hτd
  have hqv : ∀ x, q x = deriv Z (τ x) * (α * R + T * axisSlope x) + μ * R := fun x => rfl
  have hτv : ∀ x, τ x = a + α * R * x + T * fingerProfile (x ^ 2) := fun x => rfl
  have htilt : ∀ x : ℝ, |x| ≤ 1 → |α * R * x| ≤ |α| * R := fun x hx => by
    rw [abs_mul, abs_mul, abs_of_pos hR]
    exact mul_le_of_le_one_right (by positivity) hx
  have hlow : ∀ x : ℝ, |x| ≤ 1 → a - e₁ ≤ τ x := fun x hx => by
    rw [hτv]
    linarith [(abs_le.1 (htilt x hx)).1,
      mul_nonneg (show 0 ≤ T by linarith) (fingerProfile_nonneg (x ^ 2)), hRα.1.2]
  have hhigh : ∀ x : ℝ, |x| ≤ 1 → τ x ≤ m + e₀ := fun x hx => by
    rw [hτv]
    have : T * fingerProfile (x ^ 2) ≤ T := mul_le_of_le_one_right (by linarith)
      ((fingerProfile_le (sq_nonneg x)).trans
        (by rw [div_le_one (by positivity)]; linarith [sq_nonneg x]))
    linarith [(abs_le.1 (htilt x hx)).2, hRα.1.1, hR2.1.1]
  have hφmono : ∀ {x y : ℝ}, |y| ≤ |x| → fingerProfile (x ^ 2) ≤ fingerProfile (y ^ 2) :=
    fun {x y} h => fingerProfile_antitone (sq_le_sq.2 h)
  -- the middle zone: the height follows the finger
  have hmid : ∀ x, δ ≤ |x| → |x| ≤ s → (0 < x → q x < 0) ∧ (x < 0 → 0 < q x) := fun x h1 h2 =>
    axisDeriv_sign_middle hR ham hδ hs1 h1 h2 hc hcZ (hlow x (h2.trans hs1.le)) hφδ hRu.2
      hRα.2.2 hRμ.1
  -- the centre: at a zero the parameter is short of `m`, where everything falls
  have hcent : ∀ x, |x| ≤ δ → q x = 0 → 0 < deriv Z (τ x) ∧ axisSecond Z a m α R x < 0 :=
    fun x hx h0 => axisDeriv_zero_centre hZ hR ham hm he₀ hwin₀ (abs_nonneg _)
      (fun t ht => hB t ⟨by linarith [ht.1], ht.2⟩) hδ hδ2 hδφ hx ⟨hR2.1.1.le, hR2.2.le⟩
      ⟨hRα.1.1, hRα.2.1⟩ hRc h0
  -- the rim: the height follows the line
  have hrimwin : ∀ x, s ≤ |x| → |x| ≤ 1 → τ x ∈ Icc (a - e₁) (a + e₁) := fun x h1 h2 =>
    ⟨hlow x h2, by
      rw [hτv]
      have h3 : T * fingerProfile (x ^ 2) ≤ 2 * T₀ * fingerProfile (s ^ 2) :=
        mul_le_mul hT2 (hφmono (by rwa [abs_of_pos (show 0 < s by linarith)]))
          (fingerProfile_nonneg _) (by linarith)
      linarith [(abs_le.1 (htilt x h2)).2, hRα.1.2]⟩
  have hrimL : ∀ x ∈ Icc (-1 : ℝ) (-s), 0 < q x := fun x hx => by
    have hw := hwin₁ _ (hrimwin x (by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2])
      (by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.1]))
    have hsl : 0 ≤ T * axisSlope x := mul_nonneg (by linarith) <|
      mul_nonneg_of_nonpos_of_nonpos (by linarith [hx.2]) (fingerSlope_nonpos _)
    have h1 : 0 < R * (deriv Z (τ x) * α + μ) := mul_pos hR (by linarith [hw.2.1])
    have h2 : 0 ≤ deriv Z (τ x) * (T * axisSlope x) := mul_nonneg (by linarith [hw.1]) hsl
    rw [hqv]
    linarith
  have hq1 : 0 < q 1 := by
    have hw := hwin₁ _ (hrimwin 1 (by rw [abs_one]; exact hs1.le) abs_one.le)
    rw [hqv, axisSlope, fingerSlope_of_one_le (by norm_num), mul_zero, mul_zero, add_zero]
    have h1 : 0 < R * (deriv Z (τ 1) * α + μ) := mul_pos hR (by linarith [hw.2.1])
    linarith
  have hrim : ∀ x ∈ Ioo s 1, q x = 0 → 0 < axisSecond Z a m α R x := fun x hx h0 => by
    have hxa : |x| = x := abs_of_pos (by linarith [hx.1])
    have hτI := hrimwin x (by rw [hxa]; exact hx.1.le) (by rw [hxa]; exact hx.2.le)
    exact axisSecond_pos_rim hR ham hZa ⟨by linarith [hx.1], hx.2⟩ (hwin₁ _ hτI).1 hV
      (hwin₁ _ hτI).2.1 (hB _ ⟨hτI.1, hhigh x (by rw [hxa]; exact hx.2.le)⟩) hRr h0
  -- the two zeros
  have hder : ∀ {x}, |x| < 1 → HasDerivAt q (axisSecond Z a m α R x) x := fun {x} hx =>
    hasDerivAt_axisDeriv hZ ((sq_lt_one_iff_abs_lt_one x).2 hx)
  have hqc : Continuous q := continuous_axisDeriv hZ a m α μ R
  obtain ⟨x₀, hx₀, hq0, hl₀, hr₀⟩ := exists_unique_zero (q := q) (q' := axisSecond Z a m α R)
    (show -δ ≤ δ by linarith) hqc.continuousOn
    (fun x hx h0 => ⟨hder (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]),
      (hcent x (abs_le.2 ⟨hx.1.le, hx.2.le⟩) h0).2⟩)
    ((hmid (-δ) (by rw [abs_neg, abs_of_pos hδ]) (by rw [abs_neg, abs_of_pos hδ]; exact hδs)).2
      (by linarith))
    ((hmid δ (abs_of_pos hδ).ge ((abs_of_pos hδ).le.trans hδs)).1 hδ)
  obtain ⟨x₁, hx₁, hq1', hl₁, hr₁⟩ := exists_unique_zero (q := fun x => -q x)
    (q' := fun x => -axisSecond Z a m α R x) hs1.le hqc.neg.continuousOn
    (fun x hx h0 => ⟨(hder (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])).fun_neg,
      neg_lt_zero.2 (hrim x hx (neg_eq_zero.1 h0))⟩)
    (neg_pos.2 ((hmid s (by rw [abs_of_pos (show 0 < s by linarith)]; exact hδs)
      (abs_of_pos (show 0 < s by linarith)).le).1 (by linarith)))
    (neg_lt_zero.2 hq1)
  have hx₀1 : |x₀| ≤ δ := abs_le.2 ⟨hx₀.1.le, hx₀.2.le⟩
  have hx₁pos : 0 < x₁ := by linarith [hx₁.1]
  have hneg : ∀ x ∈ Ioo x₀ x₁, q x < 0 := fun x hx => by
    rcases le_or_gt x δ with h | h
    · exact hr₀ x ⟨hx.1, h⟩
    rcases le_or_gt x s with h' | h'
    · have h0 : 0 < x := hδ.trans h
      exact (hmid x (by rw [abs_of_pos h0]; exact h.le) (by rw [abs_of_pos h0]; exact h')).1 h0
    · exact neg_pos.1 (hl₁ x ⟨h'.le, hx.2⟩)
  have hpos' : ∀ x ∈ Ico (-1 : ℝ) x₀, 0 < q x := fun x hx => by
    rcases le_or_gt x (-s) with h | h
    · exact hrimL x ⟨hx.1, h⟩
    rcases le_or_gt x (-δ) with h' | h'
    · have h0 : x < 0 := by linarith
      exact (hmid x (by rw [abs_of_neg h0]; linarith) (by rw [abs_of_neg h0]; linarith)).2 h0
    · exact hl₀ x ⟨h'.le, hx.2⟩
  have hpos₁ : ∀ x ∈ Ioc x₁ 1, 0 < q x := fun x hx => neg_lt_zero.1 (hr₁ x hx)
  have hτ₁ := hrimwin x₁ (by rw [abs_of_pos hx₁pos]; exact hx₁.1.le)
    (by rw [abs_of_pos hx₁pos]; exact hx₁.2.le)
  obtain ⟨hw₁, -, hZ₁, hd₁⟩ := hwin₁ _ hτ₁
  -- the values
  have htiltH : ∀ x : ℝ, |x| ≤ 1 → |μ * R * x| < η / 2 := fun x hx => by
    rw [abs_mul, abs_mul, abs_of_pos hR]
    exact (mul_le_of_le_one_right (by positivity) hx).trans_lt hRμ.2
  have hHd := hasDerivAt_axisHeight (μ := μ) hZ a m α
  refine ⟨x₀, x₁, by linarith [hx₀.1], by linarith [hx₀.2, hx₁.1], hx₁.2, hx₁pos,
    fun x hx h0 => ?_, hq0, (hcent x₀ hx₀1 hq0).2, neg_eq_zero.1 hq1',
    hrim x₁ hx₁ (neg_eq_zero.1 hq1'), (hcent x₀ hx₀1 hq0).1, by linarith, hneg, hpos₁,
    ?_, ⟨?_, ?_⟩, ?_⟩
  · rcases lt_trichotomy x x₀ with h | h | h
    · exact absurd h0 (hpos' x ⟨hx.1, h⟩).ne'
    · exact Or.inl h
    rcases lt_trichotomy x x₁ with h' | h' | h'
    · exact absurd h0 (hneg x ⟨h, h'⟩).ne
    · exact Or.inr h'
    · exact absurd h0 (hpos₁ x ⟨h', hx.2⟩).ne'
  · rw [Real.dist_eq, abs_lt] at hd₁
    exact ⟨by linarith [hd₁.1], by linarith [hd₁.2]⟩
  · exact lt_axisHeight_max hZ hR hμ hδ (show δ ≤ 1 by linarith) hum hRu.2 hφδ
      (fun y hy => (hpos' y ⟨by linarith [hy.1], hy.2⟩).le) fun y hy => (hr₀ y hy).le
  · have h := axisHeight_le_max hZ hR hm hwin₀ he₀ hδ hδ2 hx₀1 (hlow x₀ (by linarith))
      (hhigh x₀ (by linarith)) (hcent x₀ hx₀1 hq0).1 (fun t ht => by
        rcases le_or_gt a t with h | h
        · exact (hpos t ⟨h, ht.2⟩).le
        · linarith [(hwin₁ t ⟨ht.1.le, by linarith⟩).1]) (μ := μ)
    linarith [hRμ.2]
  · have := abs_lt.1 (htiltH x₁ (by rw [abs_of_pos hx₁pos]; exact hx₁.2.le))
    rw [Real.dist_eq, abs_lt] at hZ₁
    rw [axisHeight, ← hτd]
    exact ⟨by linarith [hZ₁.1], by linarith [hZ₁.2]⟩

/-- The squared distance from the origin in units of the radius of a finger. -/
def fingerRadius (R : ℝ) (y : ℝ × ℝ) : ℝ := (y.1 ^ 2 + y.2 ^ 2) / R ^ 2

lemma continuous_fingerRadius (R : ℝ) : Continuous (fingerRadius R) := by
  unfold fingerRadius; fun_prop

lemma hasFDerivAt_fingerRadius (R : ℝ) (y : ℝ × ℝ) :
    HasFDerivAt (fingerRadius R) ((R ^ 2)⁻¹ • ((2 * y.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2 * y.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) y :=
  ((((hasFDerivAt_fst (p := y)).pow 2).add ((hasFDerivAt_snd (p := y)).pow 2)).const_mul
    (R ^ 2)⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun z => by
      simp [fingerRadius, div_eq_inv_mul]) |>.congr_fderiv (by ext <;> simp)

lemma fingerRadius_axis {R : ℝ} (hR : R ≠ 0) (x : ℝ) : fingerRadius R (R * x, 0) = x ^ 2 := by
  simp [fingerRadius]; field_simp

lemma norm_le_of_fingerRadius_le {R : ℝ} (hR : 0 < R) {y : ℝ × ℝ} {k : ℝ} (hk : 0 ≤ k)
    (h : fingerRadius R y ≤ k ^ 2) : ‖y‖ ≤ k * R := by
  rw [fingerRadius, div_le_iff₀ (by positivity), ← mul_pow] at h
  rw [Prod.norm_def]
  exact max_le (abs_le_of_sq_le_sq (by linarith [sq_nonneg y.2]) (by positivity))
    (abs_le_of_sq_le_sq (by linarith [sq_nonneg y.1]) (by positivity))

/-- The cut off from the rim of the finger outwards. -/
def fingerCut (v : ℝ) : ℝ := Real.smoothTransition ((4 - v) / 2)

lemma fingerCut_of_le {v : ℝ} (h : v ≤ 2) : fingerCut v = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma fingerCut_of_ge {v : ℝ} (h : 4 ≤ v) : fingerCut v = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma contDiff_fingerCut : ContDiff ℝ ∞ fingerCut :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

/-- The change of parameter of a finger: the surface `a + p` is made linear near the origin and
carried forward by the profile. -/
def fingerShift (p : ℝ × ℝ → ℝ) (a m α R : ℝ) (y : ℝ × ℝ) : ℝ :=
  fingerCut (fingerRadius R y) * (α * y.1 - p y) +
    (m + R ^ 2 - a) * fingerProfile (fingerRadius R y)

/-- The height on the surface after the shift of a finger. -/
def fingerHeight (Z : ℝ → ℝ) (p : ℝ × ℝ → ℝ) (a m α μ R : ℝ) (y : ℝ × ℝ) : ℝ :=
  Z (a + p y + fingerShift p a m α R y) + μ * y.1

/-- The parameter in the inner disc of a finger, where the surface is linear. -/
def fingerParam (a m α R : ℝ) (y : ℝ × ℝ) : ℝ :=
  a + α * y.1 + (m + R ^ 2 - a) * fingerProfile (fingerRadius R y)

variable {p : ℝ × ℝ → ℝ}

/-- Outside the disc of the finger nothing is critical: the surface stays close to `a` and to its
linear part. -/
lemma eventually_outside (hZ : ContDiff ℝ ∞ Z) (hp : ContDiff ℝ ∞ p) (hp0 : p 0 = 0)
    (hp1 : fderiv ℝ p 0 = α • ContinuousLinearMap.fst ℝ ℝ ℝ) (hV : 0 < deriv Z a * α + μ) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ y : ℝ × ℝ, ‖y‖ ≤ 3 * R → 1 ≤ fingerRadius R y →
      fderiv ℝ (fingerHeight Z p a m α μ R) y ≠ 0 ∧
      |p y + fingerShift p a m α R y| < η := by
  set rem : ℝ × ℝ → ℝ := fun z => α * z.1 - p z with hrem
  have hrs : ContDiff ℝ ∞ rem := (contDiff_const.mul contDiff_fst).sub hp
  have hrem1 : fderiv ℝ rem 0 = 0 := by
    have h : HasFDerivAt rem (α • ContinuousLinearMap.fst ℝ ℝ ℝ -
        α • ContinuousLinearMap.fst ℝ ℝ ℝ) 0 :=
      (hasFDerivAt_fst.const_mul α).sub (hp1 ▸ (hp.differentiable (by simp) 0).hasFDerivAt)
    rw [h.fderiv, sub_self]
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := (2 : ℝ)) (b := 4)).exists_bound_of_continuousOn
    (contDiff_fingerCut.continuous_deriv (by simp)).continuousOn
  set C := |C₀|
  have hC : ∀ v, |deriv fingerCut v| ≤ C := fun v => by
    by_cases hv : v ∈ Icc (2 : ℝ) 4
    · exact (hC₀ v hv).trans (le_abs_self _)
    · rw [mem_Icc, not_and_or, not_le, not_le] at hv
      have h0 : deriv fingerCut v = 0 := by
        rcases hv with h | h
        · rw [(show fingerCut =ᶠ[𝓝 v] fun _ => (1 : ℝ) by
            filter_upwards [Iio_mem_nhds h] with w hw using fingerCut_of_le hw.le).deriv_eq,
            deriv_const]
        · rw [(show fingerCut =ᶠ[𝓝 v] fun _ => (0 : ℝ) by
            filter_upwards [Ioi_mem_nhds h] with w hw using fingerCut_of_ge hw.le).deriv_eq,
            deriv_const]
      rw [h0, abs_zero]; exact abs_nonneg _
  -- a window on which the slope is kept
  set V₀ := deriv Z a * α + μ
  have hZ1c : Continuous (deriv Z) := hZ.continuous_deriv (by simp)
  obtain ⟨e, he, heZ⟩ := Metric.eventually_nhds_iff.1
    (((hZ1c.mul continuous_const).add continuous_const).continuousAt.eventually
      (lt_mem_nhds (show V₀ / 2 < deriv Z a * α + μ from half_lt_self hV)))
  set e' := min (e / 2) η
  have he' : 0 < e' := lt_min (half_pos he) hη
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := a - e') (b := a + e')).exists_bound_of_continuousOn
    hZ1c.continuousOn
  set B := |B₀| + 1
  have hB1 : 0 < B := by positivity
  -- how close to linear
  set k := V₀ / (4 * B * (36 * C + 2))
  have hk : 0 < k := by positivity
  obtain ⟨r, hr, hrk⟩ := Metric.eventually_nhds_iff.1
    ((hrs.continuous_fderiv (by simp)).continuousAt.eventually
      (Metric.ball_mem_nhds (fderiv ℝ rem 0) hk))
  have hlim : ∀ {f : ℝ → ℝ}, Continuous f → f 0 = 0 → ∀ {v : ℝ}, 0 < v →
      ∀ᶠ R in 𝓝[>] (0 : ℝ), f R < v := fun {f} hf h0 {v} hv =>
    (hf.continuousAt.eventually (gt_mem_nhds (by rwa [h0]))).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hlim (f := fun R => 3 * R) (by fun_prop) (by simp) hr,
    hlim (f := fun R => (|α| + k) * (3 * R)) (by fun_prop) (by simp) he'] with R hR hRr hRe
  intro y hy hv
  replace hR : 0 < R := hR
  have hremd : ∀ z : ℝ × ℝ, ‖z‖ ≤ 3 * R → ‖fderiv ℝ rem z‖ ≤ k := fun z hz => by
    have := hrk (show dist z 0 < r by rw [dist_zero_right]; linarith)
    rw [hrem1, dist_zero_right] at this
    exact this.le
  have hremv : |rem y| ≤ k * ‖y‖ := by
    have h := (convex_closedBall (0 : ℝ × ℝ) (3 * R)).norm_image_sub_le_of_norm_fderiv_le
      (f := rem) (fun z _ => (hrs.differentiable (by simp)) z)
      (fun z hz => hremd z (mem_closedBall_zero_iff.1 hz))
      (Metric.mem_closedBall_self (by linarith)) (mem_closedBall_zero_iff.2 hy)
    simpa [hrem, hp0, Real.norm_eq_abs] using h
  set v := fingerRadius R y with hvd
  have hp' : HasFDerivAt rem (fderiv ℝ rem y) y := (hrs.differentiable (by simp) y).hasFDerivAt
  have hsq := hasFDerivAt_fingerRadius R y
  have hτ : HasFDerivAt (fun z => a + p z + fingerShift p a m α R z) _ y :=
    (((hp.differentiable (by simp) y).hasFDerivAt.const_add a).fun_add
      (((contDiff_fingerCut.differentiable (by simp) v).hasDerivAt.comp_hasFDerivAt y hsq).mul hp'
        |>.add (((hasDerivAt_fingerProfile v).comp_hasFDerivAt y hsq).const_mul
          (m + R ^ 2 - a)))).congr_of_eventuallyEq
      (Eventually.of_forall fun z => by simp [fingerShift, hrem])
  have hτv : a + p y + fingerShift p a m α R y = a + α * y.1 + (fingerCut v - 1) * rem y := by
    simp [fingerShift, hrem, ← hvd, fingerProfile_of_one_le hv]
    ring
  have hcut : |fingerCut v - 1| ≤ 1 := by
    simp only [fingerCut]
    rw [abs_sub_le_iff]
    constructor <;>
      linarith [Real.smoothTransition.nonneg ((4 - v) / 2),
        Real.smoothTransition.le_one ((4 - v) / 2)]
  have hy1 : |y.1| ≤ 3 * R := (norm_fst_le y).trans hy
  have hclose : |p y + fingerShift p a m α R y| < e' := by
    rw [show p y + fingerShift p a m α R y = α * y.1 + (fingerCut v - 1) * rem y by linarith]
    calc _ ≤ |α * y.1| + |(fingerCut v - 1) * rem y| := abs_add_le _ _
      _ ≤ |α| * (3 * R) + 1 * (k * (3 * R)) := by
          rw [abs_mul, abs_mul]
          gcongr
          exact hremv.trans (by gcongr)
      _ = (|α| + k) * (3 * R) := by ring
      _ < e' := hRe
  refine ⟨fun h0 => ?_, hclose.trans_le (min_le_right _ _)⟩
  set τ := a + p y + fingerShift p a m α R y with hτd
  have hτwin : |τ - a| < e' := by
    rw [show τ - a = p y + fingerShift p a m α R y by rw [hτd]; ring]; exact hclose
  have hd : deriv Z τ * α + μ > V₀ / 2 := heZ (by
    rw [Real.dist_eq]; linarith [min_le_left (e / 2) η])
  have hZB : |deriv Z τ| ≤ B := by
    have h2 := abs_lt.1 hτwin
    exact (hB₀ τ ⟨by linarith, by linarith⟩).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have hF := ((hZ.differentiable (by simp) τ).hasDerivAt.comp_hasFDerivAt y hτ).fun_add
    (hasFDerivAt_fst.const_mul μ)
  have h1 := DFunLike.congr_fun (hF.fderiv.symm.trans h0) ((1 : ℝ), (0 : ℝ))
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    zero_apply, smul_eq_mul, fingerSlope_of_one_le hv, mul_zero, zero_smul, add_zero, mul_one]
    at h1
  set D₁ := fderiv ℝ rem y ((1 : ℝ), (0 : ℝ))
  have hD₁ : |D₁| ≤ k := by
    have := (fderiv ℝ rem y).le_opNorm ((1 : ℝ), (0 : ℝ))
    rw [show ‖((1 : ℝ), (0 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one] at this
    exact this.trans (hremd y hy)
  have hpd : fderiv ℝ p y ((1 : ℝ), (0 : ℝ)) = α - D₁ := by
    have h : HasFDerivAt rem (α • ContinuousLinearMap.fst ℝ ℝ ℝ - fderiv ℝ p y) y :=
      (hasFDerivAt_fst.const_mul α).sub (hp.differentiable (by simp) y).hasFDerivAt
    simp [D₁, h.fderiv]
  rw [hpd] at h1
  have hterm : |rem y * (deriv fingerCut v * ((R ^ 2)⁻¹ * (2 * y.1)))| ≤ 18 * C * k := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two, abs_inv, abs_of_nonneg (sq_nonneg R)]
    calc _ ≤ k * (3 * R) * (C * ((R ^ 2)⁻¹ * (2 * (3 * R)))) := by
          gcongr
          · exact hremv.trans (by gcongr)
          · exact hC v
      _ = 18 * C * k := by field_simp; ring
  have hsum : |(fingerCut v - 1) * D₁ + rem y * (deriv fingerCut v * ((R ^ 2)⁻¹ * (2 * y.1)))|
      ≤ (36 * C + 2) * k := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul hcut hD₁ (abs_nonneg _) zero_le_one
    nlinarith [mul_nonneg (abs_nonneg C₀) hk.le]
  have herr : |deriv Z τ * ((fingerCut v - 1) * D₁ +
      rem y * (deriv fingerCut v * ((R ^ 2)⁻¹ * (2 * y.1))))| ≤ V₀ / 4 := by
    rw [abs_mul]
    refine (mul_le_mul hZB hsum (abs_nonneg _) hB1.le).trans (le_of_eq ?_)
    have hC2 : 36 * C + 2 ≠ 0 := ne_of_gt (by linarith [(abs_nonneg C₀ : 0 ≤ C)])
    simp only [k]
    field_simp
  have := (abs_le.1 herr).1
  simp only [comp_apply, ← hvd] at h1
  linarith

/-- In the inner disc of a finger the surface is linear. -/
lemma fingerHeight_eq {R : ℝ} {y : ℝ × ℝ} (h : fingerRadius R y ≤ 2) :
    a + p y + fingerShift p a m α R y = fingerParam a m α R y ∧
      fingerHeight Z p a m α μ R y = Z (fingerParam a m α R y) + μ * y.1 := by
  have e : a + p y + fingerShift p a m α R y = fingerParam a m α R y := by
    simp only [fingerShift, fingerParam, fingerCut_of_le h]
    ring
  exact ⟨e, by rw [fingerHeight, e]⟩

lemma fingerParam_axis {R : ℝ} (hR : R ≠ 0) (x : ℝ) :
    fingerParam a m α R (R * x, 0) = axisParam a m α R x := by
  simp only [fingerParam, fingerRadius_axis hR, axisParam]; ring

lemma fingerHeight_axis {R : ℝ} (hR : R ≠ 0) {x : ℝ} (hx : x ^ 2 ≤ 2) :
    fingerHeight Z p a m α μ R (R * x, 0) = axisHeight Z a m α μ R x := by
  rw [(fingerHeight_eq (by rwa [fingerRadius_axis hR])).2, fingerParam_axis hR, axisHeight]
  ring

/-- The differential in the inner disc. -/
lemma fderiv_fingerHeight (hZ : ContDiff ℝ ∞ Z) {R : ℝ} {y : ℝ × ℝ} (h : fingerRadius R y < 2) :
    fderiv ℝ (fingerHeight Z p a m α μ R) y =
      (deriv Z (fingerParam a m α R y) *
        (α + (m + R ^ 2 - a) * fingerSlope (fingerRadius R y) * (2 * y.1 / R ^ 2)) + μ) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
      (deriv Z (fingerParam a m α R y) *
        ((m + R ^ 2 - a) * fingerSlope (fingerRadius R y) * (2 * y.2 / R ^ 2))) •
          ContinuousLinearMap.snd ℝ ℝ ℝ := by
  have hτd : HasFDerivAt (fingerParam a m α R) _ y :=
    ((hasFDerivAt_fst.const_mul α).const_add a).fun_add
      (((hasDerivAt_fingerProfile (fingerRadius R y)).comp_hasFDerivAt y
        (hasFDerivAt_fingerRadius R y)).const_mul (m + R ^ 2 - a))
  have hev : fingerHeight Z p a m α μ R =ᶠ[𝓝 y]
      fun z => Z (fingerParam a m α R z) + μ * z.1 := by
    filter_upwards [(continuous_fingerRadius R).continuousAt.preimage_mem_nhds (Iio_mem_nhds h)]
      with z hz using (fingerHeight_eq (show fingerRadius R z < 2 from hz).le).2
  have hc : HasFDerivAt (fun z => Z (fingerParam a m α R z) + μ * z.1) _ y :=
    ((hZ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt y hτd).fun_add
      (hasFDerivAt_fst.const_mul μ)
  rw [hev.fderiv_eq, hc.fderiv]
  refine ContinuousLinearMap.ext fun v => ?_
  simp
  ring

/-- The critical points in the disc of a finger lie on the axis. -/
lemma fderiv_fingerHeight_eq_zero_iff (hZ : ContDiff ℝ ∞ Z) (ham : a < m) (hμ : μ ≠ 0) {R : ℝ}
    (hR : 0 < R) {y : ℝ × ℝ} (h : fingerRadius R y < 1) :
    fderiv ℝ (fingerHeight Z p a m α μ R) y = 0 ↔
      ∃ x ∈ Ioo (-1 : ℝ) 1, y = (R * x, 0) ∧ axisDeriv Z a m α μ R x = 0 := by
  have hax : ∀ x, deriv Z (fingerParam a m α R (R * x, 0)) * (α + (m + R ^ 2 - a) *
      fingerSlope (fingerRadius R (R * x, 0)) * (2 * (R * x) / R ^ 2)) + μ =
      axisDeriv Z a m α μ R x / R := fun x => by
    simp only [fingerParam_axis hR.ne', fingerRadius_axis hR.ne', axisDeriv, axisRate, axisSlope]
    field_simp
  rw [fderiv_fingerHeight hZ (by linarith)]
  constructor
  · intro h0
    have hA : deriv Z (fingerParam a m α R y) * (α + (m + R ^ 2 - a) *
        fingerSlope (fingerRadius R y) * (2 * y.1 / R ^ 2)) + μ = 0 := by
      simpa using DFunLike.congr_fun h0 ((1 : ℝ), (0 : ℝ))
    have hB : deriv Z (fingerParam a m α R y) * ((m + R ^ 2 - a) *
        fingerSlope (fingerRadius R y) * (2 * y.2 / R ^ 2)) = 0 := by
      simpa using DFunLike.congr_fun h0 ((0 : ℝ), (1 : ℝ))
    have hZ0 : deriv Z (fingerParam a m α R y) ≠ 0 := fun e0 => hμ (by simpa [e0] using hA)
    have hs := (fingerSlope_neg h).ne
    have hT : m + R ^ 2 - a ≠ 0 := by linarith [sq_nonneg R]
    have hy2 : y.2 = 0 := by simpa [hZ0, hs, hT, hR.ne'] using hB
    have hyx : y = (R * (y.1 / R), 0) := Prod.ext (by field_simp) hy2
    rw [hyx] at hA h
    rw [hax, div_eq_zero_iff, or_iff_left hR.ne'] at hA
    rw [fingerRadius_axis hR.ne', sq_lt_one_iff_abs_lt_one, abs_lt] at h
    exact ⟨_, h, hyx, hA⟩
  · rintro ⟨x, -, rfl, hx⟩
    simp [hax, hx]

/-- The critical points on the axis are non-degenerate. -/
lemma fingerHeight_nondegenerate (hZ : ContDiff ℝ ∞ Z) (hp : ContDiff ℝ ∞ p) (ham : a < m) {R : ℝ}
    (hR : 0 < R) {x : ℝ} (hx : x ^ 2 < 1) (hxs : axisSecond Z a m α R x ≠ 0)
    (hxd : deriv Z (axisParam a m α R x) ≠ 0) {u : ℝ × ℝ}
    (hu : ∀ w, fderiv ℝ (fderiv ℝ (fingerHeight Z p a m α μ R)) (R * x, 0) u w = 0) : u = 0 := by
  set F := fingerHeight Z p a m α μ R
  have hDs : ContDiff ℝ ∞ (fingerShift p a m α R) :=
    ((contDiff_fingerCut.comp (by unfold fingerRadius; fun_prop)).mul
      ((contDiff_const.mul contDiff_fst).sub hp)).add
      (contDiff_const.mul (contDiff_fingerProfile.comp (by unfold fingerRadius; fun_prop)))
  have hF2 : ContDiff ℝ ∞ F :=
    (hZ.comp ((contDiff_const.add hp).add hDs)).add (contDiff_const.mul contDiff_fst)
  have hfd := ((hF2.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
    (R * x, 0)).hasFDerivAt
  have hv : fingerRadius R (R * x, 0) = x ^ 2 := fingerRadius_axis hR.ne' x
  have hev : ∀ᶠ z in 𝓝 (R * x, (0 : ℝ)), fingerRadius R z < 2 :=
    (continuous_fingerRadius R).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (by rw [hv]; linarith))
  -- the row of the second coordinate
  set k : ℝ × ℝ → ℝ := fun z => deriv Z (fingerParam a m α R z) * ((m + R ^ 2 - a) *
    fingerSlope (fingerRadius R z) * (2 / R ^ 2))
  have hk : Continuous k := by
    have hs : Continuous fingerSlope := (funext fun w =>
        (hasDerivAt_fingerProfile w).deriv : deriv fingerProfile = fingerSlope) ▸
      contDiff_fingerProfile.continuous_deriv (by simp)
    have hτc : Continuous (fingerParam a m α R) :=
      (continuous_const.add (continuous_const.mul continuous_fst)).add
        (continuous_const.mul (contDiff_fingerProfile.continuous.comp (continuous_fingerRadius R)))
    exact ((hZ.continuous_deriv (by simp)).comp hτc).mul
      ((continuous_const.mul (hs.comp (continuous_fingerRadius R))).mul continuous_const)
  have hk0 : k (R * x, 0) ≠ 0 := by
    have hs := (fingerSlope_neg hx).ne
    have hT : m + R ^ 2 - a ≠ 0 := by linarith [sq_nonneg R]
    simp [k, fingerParam_axis hR.ne', hv, hs, hT, hxd, hR.ne']
  have hB : HasFDerivAt (fun z => fderiv ℝ F z ((0 : ℝ), (1 : ℝ)))
      (k (R * x, 0) • ContinuousLinearMap.snd ℝ ℝ ℝ) (R * x, 0) := by
    have hB' : HasFDerivAt (fun z : ℝ × ℝ => k z * z.2)
        (k (R * x, 0) • ContinuousLinearMap.snd ℝ ℝ ℝ) (R * x, 0) := by
      refine HasFDerivAt.of_isLittleO ?_
      have hg := hk.continuousAt.tendsto.sub_const (k (R * x, 0)) (f := k)
        (l := 𝓝 ((R * x, 0) : ℝ × ℝ))
      rw [sub_self] at hg
      have hO : (fun z : ℝ × ℝ => (z - ((R * x, 0) : ℝ × ℝ)).2) =O[𝓝 (R * x, 0)]
          fun z => z - ((R * x, 0) : ℝ × ℝ) :=
        Asymptotics.isBigO_of_le _ fun z => norm_snd_le _
      have ho := ((Asymptotics.isLittleO_one_iff ℝ).2 hg).mul_isBigO hO.norm_right
      refine (ho.congr' (Eventually.of_forall fun z => ?_)
        (Eventually.of_forall fun z => one_mul _)).of_norm_right
      simp
      ring
    refine hB'.congr_of_eventuallyEq ?_
    filter_upwards [hev] with z hz
    simp [F, fderiv_fingerHeight hZ hz, k]
    ring
  have hu2 : u.2 = 0 := by
    have h3 := DFunLike.congr_fun
      ((hfd.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) _)).unique hB) u
    simp [hu] at h3
    simpa [hk0] using h3
  -- the row of the first coordinate
  have hline : HasDerivAt (fun s : ℝ => (R * s, (0 : ℝ))) (R, 0) x :=
    (HasDerivAt.prodMk ((hasDerivAt_id' x).const_mul R) (hasDerivAt_const x (0 : ℝ)) :
      HasDerivAt (fun s : ℝ => (R * s, (0 : ℝ))) (R * 1, 0) x).congr_deriv (by simp)
  have hA : HasDerivAt (fun s => fderiv ℝ F (R * s, 0) ((1 : ℝ), (0 : ℝ)))
      (axisSecond Z a m α R x / R) x := by
    refine ((hasDerivAt_axisDeriv (μ := μ) hZ hx).div_const R).congr_of_eventuallyEq ?_
    filter_upwards [hline.continuousAt.tendsto.eventually hev] with s hs
    simp [F, fderiv_fingerHeight hZ hs, fingerParam_axis hR.ne', fingerRadius_axis hR.ne',
      axisDeriv, axisRate, axisSlope]
    field_simp
  have h3 := hA.unique
    (((hfd.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) _)).comp_hasDerivAt x hline :
      HasDerivAt ((fun z => fderiv ℝ F z ((1 : ℝ), (0 : ℝ))) ∘ fun s => (R * s, (0 : ℝ))) _ x))
  have hu' : u = (u.1 / R) • ((R, 0) : ℝ × ℝ) := by ext <;> simp [hu2, hR.ne']
  have h4 := hu ((1 : ℝ), (0 : ℝ))
  rw [hu', map_smul] at h4
  simp at h3
  simp [← h3] at h4
  exact Prod.ext (by simpa [hR.ne', hxs] using h4) hu2

/-- On the border of the lobe of a finger the height is at most that of the saddle. -/
lemma fingerHeight_le_saddle (hZ : ContDiff ℝ ∞ Z) (ham : a < m) {R e x₁ : ℝ} (hR : 0 < R)
    (hwin : ∀ t, |t - a| < e → 0 < deriv Z t * α + μ ∧ 0 < deriv Z t) (hRe : |α| * R < e / 2)
    (hx : x₁ ∈ Ioo (0 : ℝ) 1) (hτ₁ : |axisParam a m α R x₁ - a| < e) {y : ℝ × ℝ}
    (hy1 : fingerRadius R y ≤ 1) (hy2 : y.1 ≤ R * x₁)
    (hy : fingerRadius R y = 1 ∨ y.1 = R * x₁) :
    fingerHeight Z p a m α μ R y ≤ fingerHeight Z p a m α μ R (R * x₁, 0) := by
  have he : 0 < e := (abs_nonneg _).trans_lt hτ₁
  have hyR : |y.1| ≤ R :=
    (norm_fst_le y).trans ((norm_le_of_fingerRadius_le hR zero_le_one (by simpa using hy1)).trans
      (one_mul R).le)
  have hT : 0 ≤ m + R ^ 2 - a := by linarith [sq_nonneg R]
  have hx1R : |α * (R * x₁)| ≤ |α| * R := by
    rw [abs_mul, abs_mul, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right hR.le (by rw [abs_of_pos hx.1]; exact hx.2.le)) (abs_nonneg _)
  have hmono : MonotoneOn Z (Ioo (a - e) (a + e)) :=
    monotoneOn_of_deriv_nonneg (convex_Ioo _ _) hZ.continuous.continuousOn
      (hZ.differentiable (by simp)).differentiableOn fun t ht => by
        rw [interior_Ioo] at ht
        exact (hwin t (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2.le
  have hmem : axisParam a m α R x₁ ∈ Ioo (a - e) (a + e) :=
    ⟨by linarith [(abs_lt.1 hτ₁).1], by linarith [(abs_lt.1 hτ₁).2]⟩
  have hlinear : a + α * (R * x₁) ≤ axisParam a m α R x₁ := by
    rw [axisParam]
    linarith [mul_nonneg hT (fingerProfile_nonneg (x₁ ^ 2)), mul_assoc α R x₁]
  rw [fingerHeight_axis hR.ne' (by nlinarith [hx.1, hx.2]), (fingerHeight_eq (by linarith)).2,
    axisHeight]
  rcases hy with h | h
  · -- on the rim
    have hτy : fingerParam a m α R y = a + α * y.1 := by
      simp [fingerParam, h, fingerProfile_of_one_le le_rfl]
    have hd : ∀ s, HasDerivAt (fun s => Z (a + α * s) + μ * s)
        (deriv Z (a + α * s) * α + μ) s := fun s =>
      (((hZ.differentiable (by simp) _).hasDerivAt.comp s
        (((hasDerivAt_id' s).const_mul α).const_add a)).fun_add
          ((hasDerivAt_id' s).const_mul μ)).congr_deriv (by ring)
    have hlm : MonotoneOn (fun s => Z (a + α * s) + μ * s) (Icc (-R) R) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun s _ => (hd s).continuousAt.continuousWithinAt)
        (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s hs => ?_
      rw [interior_Icc] at hs
      rw [(hd s).deriv]
      refine (hwin _ ?_).1.le
      rw [add_sub_cancel_left, abs_mul]
      calc |α| * |s| ≤ |α| * R := by gcongr; exact (abs_lt.2 ⟨hs.1, hs.2⟩).le
        _ < e := by linarith
    have h1 : Z (a + α * y.1) + μ * y.1 ≤ Z (a + α * (R * x₁)) + μ * (R * x₁) :=
      hlm ⟨(abs_le.1 hyR).1, (abs_le.1 hyR).2⟩
        ⟨by linarith [mul_pos hR hx.1], mul_le_of_le_one_right hR.le hx.2.le⟩ hy2
    have h2 := hmono ⟨by linarith [(abs_le.1 hx1R).1], hlinear.trans_lt hmem.2⟩ hmem hlinear
    rw [hτy]
    linarith [mul_assoc μ R x₁]
  · -- on the line of the saddle
    have hle : fingerParam a m α R y ≤ axisParam a m α R x₁ := by
      rw [fingerParam, axisParam, h, ← mul_assoc]
      refine (add_le_add_iff_left _).2 (mul_le_mul_of_nonneg_left
        (fingerProfile_antitone ?_) hT)
      rw [← fingerRadius_axis hR.ne' x₁, fingerRadius, fingerRadius, h]
      exact div_le_div_of_nonneg_right (by simpa using sq_nonneg y.2) (sq_nonneg R)
    have hge : a - e < fingerParam a m α R y := by
      rw [fingerParam, h]
      linarith [(abs_le.1 hx1R).1, mul_nonneg hT (fingerProfile_nonneg (fingerRadius R y))]
    have := hmono ⟨hge, hle.trans_lt hmem.2⟩ hmem hle
    rw [h]
    linarith [mul_assoc μ R x₁]

/-- Just beyond `m` the function is below its maximum. -/
lemma lt_at_max (hZ : ContDiff ℝ ∞ Z) (hm : deriv Z m = 0) {w : ℝ} (hw : 0 < w)
    (h : ∀ t ∈ Icc m (m + w), deriv (deriv Z) t < 0) : Z (m + w) < Z m := by
  have h1 : StrictAntiOn (deriv Z) (Icc m (m + w)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hZ.continuous_deriv (by simp)).continuousOn fun t ht => h t (interior_subset ht)
  refine strictAntiOn_of_deriv_neg (convex_Icc m (m + w)) hZ.continuous.continuousOn (fun t ht => ?_)
    (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith)
  rw [interior_Icc] at ht
  simpa [hm] using h1 (left_mem_Icc.2 (by linarith)) (Ioo_subset_Icc_self ht) ht.1

/-- The finger over a maximum: after the shift the tilted height has exactly two critical points on
the disc, a maximum just above the level of `m` and a saddle near the level of `a`, both
non-degenerate; the part above the saddle splits there into the lobe of the maximum, which holds
the origin, and the rest. -/
theorem exists_overtakeProfile (hZ : ContDiff ℝ ∞ Z) (ham : a < m)
    (hpos : ∀ t ∈ Ico a m, 0 < deriv Z t) (hm : deriv Z m = 0) (hm2 : deriv (deriv Z) m < 0)
    (hμ : μ ≠ 0) (hp : ContDiff ℝ ∞ p) (hp0 : p 0 = 0)
    (hp1 : fderiv ℝ p 0 = α • ContinuousLinearMap.fst ℝ ℝ ℝ) (hV : 0 < deriv Z a * α + μ) {η : ℝ}
    (hη : 0 < η) :
    ∃ (D : ℝ × ℝ → ℝ) (r : ℝ) (y₀ y₁ : ℝ × ℝ) (O : Set (ℝ × ℝ)) (F : ℝ × ℝ → ℝ),
      0 < r ∧ r < η ∧ ContDiff ℝ ∞ D ∧ tsupport D ⊆ Metric.closedBall 0 r ∧
      (F = fun y => Z (a + p y + D y) + μ * y.1) ∧
      a + D 0 ∈ Ioo m (m + η) ∧ deriv Z (a + D 0) < 0 ∧ F 0 ∈ Ioo (Z m - η) (Z m) ∧
      (∀ y, ‖y‖ ≤ r → a + p y + D y ∈ Icc (a - η) (m + η)) ∧
      (∀ y, ‖y‖ ≤ r → (fderiv ℝ F y = 0 ↔ y = y₀ ∨ y = y₁)) ∧
      y₀ ≠ y₁ ∧ ‖y₀‖ < r ∧ ‖y₁‖ < r ∧
      (∀ y ∈ ({y₀, y₁} : Set (ℝ × ℝ)), ∀ u,
        (∀ w, fderiv ℝ (fderiv ℝ F) y u w = 0) → u = 0) ∧
      F y₀ ∈ Ioo (Z m) (Z m + η) ∧ F y₁ ∈ Ioo (Z a - η) (Z a + η) ∧
      IsOpen O ∧ (0 : ℝ × ℝ) ∈ O ∧ y₀ ∈ O ∧ y₁ ∉ O ∧ closure O ⊆ Metric.ball 0 r ∧
      (∀ y ∈ closure O, y ∉ O → F y ≤ F y₁) ∧
      y₁ ∈ closure {y ∈ O | F y₁ < F y} ∧
      y₁ ∈ closure {y | y ∉ closure O ∧ F y₁ < F y} := by
  have hZ1c : Continuous (deriv Z) := hZ.continuous_deriv (by simp)
  have hZa : 0 < deriv Z a := hpos a ⟨le_rfl, ham⟩
  obtain ⟨e, he, heW⟩ := Metric.eventually_nhds_iff.1
    ((((hZ1c.mul continuous_const).add continuous_const).continuousAt.eventually
      (lt_mem_nhds hV)).and (hZ1c.continuousAt.eventually (lt_mem_nhds hZa)))
  obtain ⟨d, hd, hdW⟩ := Metric.eventually_nhds_iff.1
    (((contDiff_infty_iff_deriv.1 hZ).2.continuous_deriv (by simp)).continuousAt.eventually
      (gt_mem_nhds hm2))
  set η' := min η (e / 2)
  have hη' : 0 < η' := lt_min hη (half_pos he)
  have hη1 : η' ≤ η := min_le_left _ _
  have hη2 : η' ≤ e / 2 := min_le_right _ _
  have hlim : ∀ {f : ℝ → ℝ}, Continuous f → f 0 = 0 → ∀ {v : ℝ}, 0 < v →
      ∀ᶠ R in 𝓝[>] (0 : ℝ), f R < v := fun {f} hf h0 {v} hv =>
    (hf.continuousAt.eventually (gt_mem_nhds (by rwa [h0]))).filter_mono nhdsWithin_le_nhds
  have hZsq : ∀ᶠ R in 𝓝[>] (0 : ℝ), Z m - η < Z (m + R ^ 2) :=
    ((hZ.continuous.comp (continuous_const.add (continuous_pow 2))).continuousAt.eventually
      (lt_mem_nhds (show Z m - η < Z (m + 0 ^ 2) by simp [hη]))).filter_mono nhdsWithin_le_nhds
  obtain ⟨R, hR, ⟨x₀, x₁, h01, h02, h03, h1p, hzero, hq0, hs0, hq1, hs1, hd0, hd1, hneg, hpos₁,
      hτ₁, hH0, hH1⟩, hout, hR3, hRη, hRe, hR2, hRz⟩ :=
    ((eventually_nhdsWithin_of_forall (p := fun R : ℝ => 0 < R) (s := Ioi (0 : ℝ))
        fun _ h => h).and
      ((eventually_axis hZ ham hpos hm hm2 hμ hV hη').and
      ((eventually_outside hZ hp hp0 hp1 hV hη).and
      ((hlim (f := fun R => 3 * R) (by fun_prop) (by simp) hη).and
      ((hlim (f := fun R => |α| * R + R ^ 2) (by fun_prop) (by simp) hη).and
      ((hlim (f := fun R => |α| * R) (by fun_prop) (by simp) (half_pos he)).and
      ((hlim (f := fun R => R ^ 2) (by fun_prop) (by simp) hd).and hZsq))))))).exists
  set D := fingerShift p a m α R with hD
  set F := fingerHeight Z p a m α μ R with hF
  have hax := fingerRadius_axis hR.ne'
  have hrc := continuous_fingerRadius R
  have hDs : ContDiff ℝ ∞ D :=
    ((contDiff_fingerCut.comp (by unfold fingerRadius; fun_prop)).mul
      ((contDiff_const.mul contDiff_fst).sub hp)).add
      (contDiff_const.mul (contDiff_fingerProfile.comp (by unfold fingerRadius; fun_prop)))
  have hx01 : x₀ ^ 2 < 1 := by nlinarith
  have hx11 : x₁ ^ 2 < 1 := by nlinarith
  have hnorm : ∀ y, fingerRadius R y ≤ 1 → ‖y‖ < 3 * R := fun y hy =>
    (norm_le_of_fingerRadius_le hR zero_le_one (by simpa using hy)).trans_lt (by linarith)
  set O : Set (ℝ × ℝ) := {y | fingerRadius R y < 1 ∧ y.1 < R * x₁}
  have hclO : closure O ⊆ {y | fingerRadius R y ≤ 1 ∧ y.1 ≤ R * x₁} :=
    closure_minimal (fun y hy => ⟨hy.1.le, hy.2.le⟩)
      ((isClosed_le hrc continuous_const).inter (isClosed_le continuous_fst continuous_const))
  have hD0 : a + D 0 = m + R ^ 2 := by
    have := (fingerHeight_eq (Z := Z) (μ := μ) (p := p) (a := a) (m := m) (α := α)
      (R := R) (y := 0) (by simp [fingerRadius])).1
    simpa [fingerParam, fingerRadius, hp0, fingerProfile_zero] using this
  have hline : ∀ l : Filter ℝ, l ≤ 𝓝 x₁ →
      Tendsto (fun s : ℝ => (R * s, (0 : ℝ))) l (𝓝 (R * x₁, 0)) := fun l hl =>
    ((continuous_const.mul continuous_id).prodMk continuous_const).continuousAt.tendsto.mono_left hl
  have hdW' : ∀ t ∈ Icc m (m + R ^ 2), deriv (deriv Z) t < 0 := fun t ht => hdW (by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]; linarith [ht.2])
  refine ⟨D, 3 * R, (R * x₀, 0), (R * x₁, 0), O, F, by linarith, hR3, hDs, ?_, rfl, ?_, ?_, ?_,
    fun y hy => ?_, fun y hy => ?_,
    fun h => h02.ne (mul_left_cancel₀ hR.ne' (Prod.ext_iff.1 h).1),
    hnorm _ (by rw [hax]; exact hx01.le), hnorm _ (by rw [hax]; exact hx11.le), ?_,
    ?_, ?_, (isOpen_lt hrc continuous_const).inter (isOpen_lt continuous_fst continuous_const),
    ⟨by simp [fingerRadius], by simpa using mul_pos hR h1p⟩,
    ⟨by rw [hax]; exact hx01, mul_lt_mul_of_pos_left h02 hR⟩,
    fun h => lt_irrefl _ h.2, fun y hy => mem_ball_zero_iff.2 (hnorm y (hclO hy).1),
    fun y hy hyO => ?_, ?_, ?_⟩
  · refine (closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall :
      tsupport D ⊆ Metric.closedBall 0 (3 * R))
    rw [mem_closedBall_zero_iff]
    refine (norm_le_of_fingerRadius_le hR two_pos.le (not_lt.1 fun h => hy ?_)).trans
      (by linarith)
    norm_num at h
    simp [hD, fingerShift, fingerCut_of_ge h.le,
      fingerProfile_of_one_le (show 1 ≤ fingerRadius R y by linarith)]
  · rw [hD0]
    exact ⟨by linarith [pow_pos hR 2], by linarith [mul_nonneg (abs_nonneg α) hR.le]⟩
  · rw [hD0]
    have h2 : m < m + R ^ 2 := by linarith [pow_pos hR 2]
    simpa [hm] using strictAntiOn_of_deriv_neg (convex_Icc m (m + R ^ 2)) hZ1c.continuousOn
      (fun t ht => hdW' t (interior_subset ht)) (left_mem_Icc.2 h2.le) (right_mem_Icc.2 h2.le) h2
  · rw [hF, fingerHeight, ← hD, hp0, add_zero, hD0, Prod.fst_zero, mul_zero, add_zero]
    exact ⟨hRz, lt_at_max hZ hm (pow_pos hR 2) hdW'⟩
  · rcases le_or_gt 1 (fingerRadius R y) with h | h
    · have := abs_lt.1 (hout y hy h).2
      exact ⟨by linarith, by linarith⟩
    · rw [(fingerHeight_eq (Z := Z) (μ := μ) (h.le.trans one_le_two)).1, fingerParam]
      have hy1 : |α * y.1| ≤ |α| * R := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((norm_fst_le y).trans
          ((norm_le_of_fingerRadius_le hR zero_le_one (by simpa using h.le)).trans
            (one_mul R).le)) (abs_nonneg _)
      have hT : 0 ≤ m + R ^ 2 - a := by linarith [sq_nonneg R]
      have hr0 : 0 ≤ fingerRadius R y := by unfold fingerRadius; positivity
      have h1 := mul_nonneg hT (fingerProfile_nonneg (fingerRadius R y))
      have h2 : (m + R ^ 2 - a) * fingerProfile (fingerRadius R y) ≤ m + R ^ 2 - a :=
        mul_le_of_le_one_right hT ((fingerProfile_le hr0).trans
          (div_le_one_of_le₀ (by linarith) (by linarith)))
      exact ⟨by linarith [(abs_le.1 hy1).1, sq_nonneg R], by linarith [(abs_le.1 hy1).2]⟩
  · rcases le_or_gt 1 (fingerRadius R y) with h | h
    · refine iff_of_false (hout y hy h).1 ?_
      rintro (rfl | rfl) <;> rw [hax] at h <;> linarith
    rw [fderiv_fingerHeight_eq_zero_iff hZ ham hμ hR h]
    constructor
    · rintro ⟨x, hx, rfl, h0⟩
      rcases hzero x ⟨hx.1.le, hx.2.le⟩ h0 with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      · exact ⟨x₀, ⟨h01, by linarith⟩, rfl, hq0⟩
      · exact ⟨x₁, ⟨by linarith, h03⟩, rfl, hq1⟩
  · rintro y (rfl | rfl) u hu
    · exact fingerHeight_nondegenerate hZ hp ham hR hx01 hs0.ne hd0.ne' hu
    · exact fingerHeight_nondegenerate hZ hp ham hR hx11 hs1.ne' hd1.ne' hu
  · rw [hF, fingerHeight_axis hR.ne' (by linarith)]
    exact ⟨hH0.1, hH0.2.trans_le (by linarith)⟩
  · rw [hF, fingerHeight_axis hR.ne' (by linarith)]
    exact ⟨by linarith [hH1.1], hH1.2.trans_le (by linarith)⟩
  · obtain ⟨hy1, hy2⟩ := hclO hy
    refine fingerHeight_le_saddle hZ ham hR (e := e) (fun t ht => heW (by rwa [Real.dist_eq]))
      hRe ⟨h1p, h03⟩ (by rw [abs_lt]; constructor <;> linarith [hτ₁.1, hτ₁.2]) hy1 hy2 ?_
    rcases hy1.lt_or_eq with h | h
    · exact Or.inr (hy2.eq_or_lt.resolve_right fun h' => hyO ⟨h, h'⟩)
    · exact Or.inl h
  · refine mem_closure_of_tendsto (hline (𝓝[<] x₁) nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT (max_lt h02 h1p)] with s hs
    have hs0 : x₀ < s := (le_max_left _ _).trans_lt hs.1
    have hs1 : 0 < s := (le_max_right _ _).trans_lt hs.1
    have hs2 : s ^ 2 < 1 := by nlinarith [hs.2]
    refine ⟨⟨by rw [hax]; exact hs2, mul_lt_mul_of_pos_left hs.2 hR⟩, ?_⟩
    rw [hF, fingerHeight_axis hR.ne' (by linarith), fingerHeight_axis hR.ne' (by linarith)]
    have hd := hasDerivAt_axisHeight (μ := μ) hZ a m α R
    exact strictAntiOn_of_deriv_neg (convex_Icc s x₁)
      (fun w _ => (hd w).continuousAt.continuousWithinAt)
      (fun w hw => by
        rw [interior_Icc] at hw; rw [(hd w).deriv]; exact hneg w ⟨hs0.trans hw.1, hw.2⟩)
      (left_mem_Icc.2 hs.2.le) (right_mem_Icc.2 hs.2.le) hs.2
  · refine mem_closure_of_tendsto (hline (𝓝[>] x₁) nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsGT h03] with s hs
    have hs2 : s ^ 2 < 1 := by nlinarith [hs.1, hs.2]
    refine ⟨fun h => (mul_lt_mul_of_pos_left hs.1 hR).not_ge (hclO h).2, ?_⟩
    rw [hF, fingerHeight_axis hR.ne' (by linarith), fingerHeight_axis hR.ne' (by linarith)]
    have hd := hasDerivAt_axisHeight (μ := μ) hZ a m α R
    exact strictMonoOn_of_deriv_pos (convex_Icc x₁ s)
      (fun w _ => (hd w).continuousAt.continuousWithinAt)
      (fun w hw => by
        rw [interior_Icc] at hw; rw [(hd w).deriv]
        exact hpos₁ w ⟨hw.1, by linarith [hw.2, hs.2]⟩)
      (left_mem_Icc.2 hs.1.le) (right_mem_Icc.2 hs.1.le) hs.1

end Canon.BridgeSphere

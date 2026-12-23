/-
Homeomorphisms of small support that round corners.
-/
import Canon.Lemmas.LowDimensionalTopology.Moves.CornerArc
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Rounding a corner by a homeomorphism of small support

The corner at `v` between an edge arriving with vector `e` and one leaving with vector `f` is the
curve `x ↦ v + x • e + max x 0 • (f - e)`.  Unless the edges fold back, some functional is
positive on both, so it recovers the parameter from the point, and a push along `f - e`, cut off
outside a small ball, takes the corner onto its rounding parameter by parameter, and with it the
translates along the kernel of the functional.

## Main results

* `LowDimensionalTopology.exists_homeomorph_of_isBounded_moved`: a continuous bijection that moves a
  bounded set is a homeomorphism.
* `LowDimensionalTopology.exists_corner_push`, `LowDimensionalTopology.exists_corner_homeomorph`: one corner.
* `LowDimensionalTopology.exists_homeomorph_forall_apply`: homeomorphisms with disjoint supports at once.
-/

open Set HandleCalculus
open scoped RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology

/-- A continuous bijection of a proper normed space that moves only a bounded set is a
homeomorphism. -/
theorem exists_homeomorph_of_isBounded_moved {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {f : E → E} (hf : Continuous f) (hbij : Function.Bijective f)
    (hsupp : Bornology.IsBounded {x | f x ≠ x}) : ∃ H : E ≃ₜ E, ∀ x, H x = f x := by
  have hev : ∀ᶠ x in Filter.cocompact E, f x = x := by
    rw [Metric.cobounded_eq_cocompact.symm, Filter.eventually_iff, ← Bornology.isCobounded_def,
      ← Bornology.isBounded_compl_iff, compl_ofPred]
    exact hsupp
  have hprop : IsProperMap f := isProperMap_iff_tendsto_cocompact.2
    ⟨hf, Filter.tendsto_id.congr' (hev.mono fun x hx => hx.symm)⟩
  exact ⟨(Equiv.ofBijective f hbij).toHomeomorphOfContinuousClosed hf hprop.isClosedMap,
    fun _ => rfl⟩

/-- The real parameter of the corner at the value `s` of a functional with the positive values
`a` and `b` on the two edges. -/
def cornerParam (a b s : ℝ) : ℝ := min s 0 / a + max s 0 / b

/-- The parameter is recovered from the value. -/
theorem cornerParam_eval {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    cornerParam a b (x * a + max x 0 * (b - a)) = x := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, zero_mul, add_zero, cornerParam,
      min_eq_left (mul_nonpos_of_nonpos_of_nonneg h ha.le),
      max_eq_right (mul_nonpos_of_nonpos_of_nonneg h ha.le)]
    field_simp
    ring
  · rw [max_eq_left h, show x * a + x * (b - a) = x * b by ring, cornerParam,
      min_eq_right (mul_nonneg h hb.le), max_eq_left (mul_nonneg h hb.le)]
    field_simp
    ring

/-- The value is recovered from the parameter. -/
theorem eval_cornerParam {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℝ) :
    cornerParam a b s * a + max (cornerParam a b s) 0 * (b - a) = s := by
  rcases le_total s 0 with h | h
  · have hc : cornerParam a b s = s / a := by simp [cornerParam, h]
    rw [hc, max_eq_right (div_nonpos_of_nonpos_of_nonneg h ha.le)]
    field_simp
    ring
  · have hc : cornerParam a b s = s / b := by simp [cornerParam, h]
    rw [hc, max_eq_left (div_nonneg h hb.le)]
    field_simp
    ring

/-- The parameter grows at least at the rate `1 / c` if `a` and `b` are at most `c`. -/
theorem le_cornerParam_sub {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) (hbc : b ≤ c)
    {s t : ℝ} (hst : s ≤ t) : (t - s) / c ≤ cornerParam a b t - cornerParam a b s := by
  have h1 : min s 0 ≤ min t 0 := min_le_min_right 0 hst
  have h2 : max s 0 ≤ max t 0 := max_le_max_right 0 hst
  have hc : 0 < c := ha.trans_le hac
  calc (t - s) / c = (min t 0 - min s 0) / c + (max t 0 - max s 0) / c := by
        rw [← add_div]
        congr 1
        linarith [min_add_max t 0, min_add_max s 0]
    _ ≤ (min t 0 - min s 0) / a + (max t 0 - max s 0) / b := by gcongr
    _ = _ := by rw [cornerParam, cornerParam]; ring

/-- The difference between the ramp and its corner vanishes off `(-ε, ε)`. -/
theorem cornerRamp_sub_max_eq_zero {ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ |x|) :
    cornerRamp ε x - max x 0 = 0 := by
  rcases le_abs.1 hx with h | h
  · rw [cornerRamp_of_ge hε h, max_eq_left (hε.le.trans h), sub_self]
  · rw [cornerRamp_of_le hε (by linarith), max_eq_right (by linarith), sub_self]

/-- The difference between the ramp and its corner is at most `2 ε`. -/
theorem abs_cornerRamp_sub_max_le {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    |cornerRamp ε x - max x 0| ≤ 2 * ε := by
  rcases le_or_gt ε |x| with h | h
  · rw [cornerRamp_sub_max_eq_zero hε h, abs_zero]; positivity
  have hmono : ∀ s t : ℝ, s ≤ t → cornerRamp ε s ≤ cornerRamp ε t ∧
      cornerRamp ε t - cornerRamp ε s ≤ t - s := by
    intro s t hst
    have hd : Differentiable ℝ (cornerRamp ε) := fun y =>
      (hasDerivAt_cornerRamp ε y).differentiableAt
    have h1 := convex_univ.mul_sub_le_image_sub_of_le_deriv hd.continuous.continuousOn
      hd.differentiableOn (C := 0) (fun y _ => by
        rw [(hasDerivAt_cornerRamp ε y).deriv]; exact (cornerRamp_slope_mem ε y).1)
      s (mem_univ s) t (mem_univ t) hst
    have h2 := convex_univ.image_sub_le_mul_sub_of_deriv_le hd.continuous.continuousOn
      hd.differentiableOn (C := 1) (fun y _ => by
        rw [(hasDerivAt_cornerRamp ε y).deriv]; exact (cornerRamp_slope_mem ε y).2)
      s (mem_univ s) t (mem_univ t) hst
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hl, hr⟩ := abs_lt.1 h
  have h0 := cornerRamp_of_le hε (le_refl (-ε))
  obtain ⟨h1, h2⟩ := hmono (-ε) x hl.le
  rw [h0] at h1 h2
  have h3 : 0 ≤ max x 0 := le_max_right _ _
  have h4 : max x 0 ≤ ε := max_le hr.le hε.le
  rw [abs_le]
  constructor <;> linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- **A push at one corner.**  A functional `ν` is positive on the edge vectors `e` and `f` of a
corner at `v`.  For small `ε` a homeomorphism fixes the points outside the ball of radius `2 r` at
`v` and the points with `ν` far from its value at `v`, and near `v` it takes every translate of
the corner along the kernel of `ν` onto that translate of the rounded corner, parameter by
parameter. -/
theorem exists_corner_push (v : E) {e f : E} (ν : E →L[ℝ] ℝ) (ha : 0 < ν e) (hb : 0 < ν f) {r : ℝ}
    (hr : 0 < r) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∃ H : E ≃ₜ E, (∀ p, 2 * r ≤ ‖p - v‖ → H p = p) ∧
      (∀ p, ε * max (ν e) (ν f) ≤ |ν (p - v)| → H p = p) ∧
      ∀ (x : ℝ) (y : E), ν y = 0 → (|x| < ε → ‖x • e + max x 0 • (f - e) + y‖ ≤ r) →
        H (v + x • e + max x 0 • (f - e) + y) = cornerArc ε v e f x + y := by
  set d := f - e with hd
  set a := ν e with ha'
  set b := ν f with hb'
  have hwd : ν d = b - a := map_sub ν f e
  set κ := min a b / max a b with hκ
  have hκ0 : 0 < κ := div_pos (lt_min ha hb) (ha.trans_le (le_max_left _ _))
  have hκ1 : κ ≤ 1 := div_le_one_of_le₀ ((min_le_left a b).trans (le_max_left a b))
    (ha.le.trans (le_max_left a b))
  refine ⟨κ * r / (2 * ‖d‖ + 1), by positivity, fun ε hε => ?_⟩
  obtain ⟨hε0, hεlt⟩ := hε
  rw [lt_div_iff₀ (by positivity)] at hεlt
  set χ : E → ℝ := fun p => max 0 (min 1 (2 - ‖p - v‖ / r)) with hχ
  set D : E → ℝ := fun p =>
    cornerRamp ε (cornerParam a b (ν (p - v))) - max (cornerParam a b (ν (p - v))) 0 with hD
  set F : E → E := fun p => p + (χ p * D p) • d with hF
  have hχ01 : ∀ p, χ p ∈ Icc (0 : ℝ) 1 := fun p =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχlip : ∀ p q, |χ q - χ p| ≤ ‖q - p‖ / r := by
    intro p q
    have h1 : |χ q - χ p| ≤ |(2 - ‖q - v‖ / r) - (2 - ‖p - v‖ / r)| := by
      simp only [hχ, max_comm (0 : ℝ)]
      exact (abs_max_sub_max_le_abs _ _ 0).trans ((abs_min_sub_min_le_max _ _ _ _).trans
        (by simp))
    refine h1.trans ?_
    rw [show (2 - ‖q - v‖ / r) - (2 - ‖p - v‖ / r) = (‖p - v‖ - ‖q - v‖) / r by ring, abs_div,
      abs_of_pos hr]
    gcongr
    have := abs_norm_sub_norm_le (p - v) (q - v)
    rwa [show p - v - (q - v) = p - q by abel, norm_sub_rev p q] at this
  have hχout : ∀ p, 2 * r ≤ ‖p - v‖ → χ p = 0 := by
    intro p hp
    have : 2 ≤ ‖p - v‖ / r := by rw [le_div_iff₀ hr]; exact hp
    simp only [hχ]
    rw [max_eq_left ((min_le_right _ _).trans (by linarith))]
  -- along the direction of the push the change is at most `1 - κ` against the motion
  have hmono : ∀ p, ∀ s : ℝ, (κ - 1) * s ^ 2 ≤ s * (D (p + s • d) - D p) := by
    intro p s
    set g : ℝ → ℝ := fun x => x * a + cornerRamp ε x * (b - a) with hg
    have hgd : ∀ y, HasDerivAt g (a + (1 + softSign ε y) / 2 * (b - a)) y := fun y => by
      have h1 := ((hasDerivAt_id y).mul_const a).add
        ((hasDerivAt_cornerRamp ε y).mul_const (b - a))
      exact h1.congr_deriv (by simp)
    have hgrow : ∀ y z : ℝ, y ≤ z → min a b * (z - y) ≤ g z - g y := fun y z hyz => by
      refine convex_univ.mul_sub_le_image_sub_of_le_deriv
        (fun y _ => (hgd y).continuousAt.continuousWithinAt)
        (fun y _ => (hgd y).differentiableAt.differentiableWithinAt) (fun y _ => ?_)
        y (mem_univ y) z (mem_univ z) hyz
      rw [(hgd y).deriv]
      obtain ⟨h0, h1⟩ := cornerRamp_slope_mem ε y
      rcases le_total a b with h | h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; nlinarith
    have hkey : ∀ y z : ℝ, y ≤ z → (κ - 1) * (z - y) ≤
        (cornerRamp ε (cornerParam a b z) - max (cornerParam a b z) 0) * (b - a) -
          (cornerRamp ε (cornerParam a b y) - max (cornerParam a b y) 0) * (b - a) := by
      intro y z hyz
      have h1 := le_cornerParam_sub ha hb (le_max_left a b) (le_max_right a b) hyz
      have h0 : 0 ≤ (z - y) / max a b := by
        have := sub_nonneg.2 hyz
        positivity
      have h2 := hgrow _ _ (sub_nonneg.1 (h0.trans h1))
      have h3 : κ * (z - y) ≤ min a b * (cornerParam a b z - cornerParam a b y) := by
        rw [hκ, div_mul_eq_mul_div, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left h1 (le_min ha.le hb.le)
      have e1 := eval_cornerParam ha hb y
      have e2 := eval_cornerParam ha hb z
      simp only [hg] at h2
      linarith
    have hv : ν (p + s • d - v) = ν (p - v) + s * (b - a) := by
      rw [show p + s • d - v = (p - v) + s • d by abel, map_add, map_smul, smul_eq_mul, hwd]
    simp only [hD, hv]
    rcases eq_or_ne (b - a) 0 with h0 | h0
    · rw [h0, mul_zero, add_zero, sub_self, mul_zero]
      nlinarith [sq_nonneg s]
    set y := ν (p - v)
    set P : ℝ → ℝ := fun y => cornerRamp ε (cornerParam a b y) - max (cornerParam a b y) 0 with hP
    have hkey' : ∀ y z : ℝ, (κ - 1) * (z - y) ^ 2 ≤ (z - y) * ((P z - P y) * (b - a)) := by
      intro y z
      rcases le_total y z with h | h
      · have := mul_le_mul_of_nonneg_left (hkey y z h) (sub_nonneg.2 h)
        simp only [hP]
        linarith
      · have := mul_le_mul_of_nonneg_left (hkey z y h) (sub_nonneg.2 h)
        simp only [hP]
        linarith
    have h5 := hkey' y (y + s * (b - a))
    have h6 : 0 < (b - a) ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ h6
    simp only [hP] at h5
    linarith
  have hDbd : ∀ p, |D p| ≤ 2 * ε := fun p => abs_cornerRamp_sub_max_le hε0 _
  have hinj : Function.Injective F := by
    intro p q hpq
    simp only [hF] at hpq
    obtain ⟨s, hs⟩ : ∃ s : ℝ, q = p + s • d :=
      ⟨χ p * D p - χ q * D q, by rw [sub_smul]; linear_combination (norm := module) -hpq⟩
    rcases eq_or_ne d 0 with h0 | h0
    · simpa [h0] using hpq
    have e1 : χ p * D p = s + χ q * D q := by
      have : (χ p * D p) • d = (s + χ q * D q) • d := by
        refine add_left_cancel (a := p) (hpq.trans ?_)
        rw [hs, add_smul, add_assoc]
      exact smul_left_injective ℝ h0 this
    have h1 := hmono p s
    rw [← hs] at h1
    have h2 : |(χ q - χ p) * D p| ≤ |s| * (‖d‖ * (2 * ε) / r) := by
      rw [abs_mul]
      refine (mul_le_mul (hχlip p q) (hDbd p) (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
      rw [hs, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      ring
    have h3 : ‖d‖ * (2 * ε) / r < κ := by
      rw [div_lt_iff₀ hr]
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left h2 (abs_nonneg s)
    rw [← abs_mul, ← mul_assoc |s| |s|, abs_mul_abs_self] at h4
    have h5 := neg_abs_le (s * ((χ q - χ p) * D p))
    have h6 : χ q * ((κ - 1) * s ^ 2) ≤ χ q * (s * (D q - D p)) :=
      mul_le_mul_of_nonneg_left h1 (hχ01 q).1
    have h7 : (κ - 1) * s ^ 2 ≤ χ q * ((κ - 1) * s ^ 2) := by
      have hn : (κ - 1) * s ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg s)
      nlinarith [(hχ01 q).2]
    have h8 : s ^ 2 * (κ - ‖d‖ * (2 * ε) / r) ≤ 0 := by
      have : s ^ 2 + s * (χ q * D q - χ p * D p) = 0 := by rw [e1]; ring
      nlinarith
    have hs0 : s = 0 := by
      by_contra hne
      have : 0 < s ^ 2 := by positivity
      nlinarith
    simp [hs, hs0]
  have hDcont : Continuous D := by
    have h1 : Continuous fun p : E => cornerParam a b (ν (p - v)) := by
      unfold cornerParam
      fun_prop
    exact ((contDiff_cornerRamp ε).continuous.comp h1).sub (h1.max continuous_const)
  have hcont : Continuous F := by
    refine continuous_id.add (Continuous.smul (Continuous.mul ?_ hDcont) continuous_const)
    simp only [hχ]
    fun_prop
  have hsurj : Function.Surjective F := by
    intro y
    set M := 2 * ε + 1
    set g : ℝ → ℝ := fun s => s + χ (y + s • d) * D (y + s • d) with hg
    have hgc : Continuous g := by
      have : Continuous fun s : ℝ => y + s • d := by fun_prop
      refine continuous_id.add (Continuous.mul ?_ (hDcont.comp this))
      simp only [hχ]
      fun_prop
    have hbd : ∀ s : ℝ, |χ (y + s • d) * D (y + s • d)| ≤ 2 * ε := fun s => by
      rw [abs_mul, abs_of_nonneg (hχ01 _).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχ01 _).2).trans (hDbd _)
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc (show -M ≤ M by simp only [M]; linarith)
      hgc.continuousOn (show (0 : ℝ) ∈ Icc (g (-M)) (g M) from
        ⟨by have := abs_le.1 (hbd (-M)); simp only [hg, M] at this ⊢; linarith,
          by have := abs_le.1 (hbd M); simp only [hg, M] at this ⊢; linarith⟩)
    refine ⟨y + s • d, ?_⟩
    simp only [hg] at hs
    simp only [hF, add_assoc, ← add_smul, hs, zero_smul, add_zero]
  have hout : ∀ p, 2 * r ≤ ‖p - v‖ → F p = p := fun p hp => by simp [hF, hχout p hp]
  obtain ⟨H, hH⟩ := exists_homeomorph_of_isBounded_moved hcont ⟨hinj, hsurj⟩
    ((Metric.isBounded_closedBall (x := v) (r := 2 * r)).subset fun p hp => by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (not_le.1 fun h => hp (hout p h)).le)
  refine ⟨H, fun p hp => (hH p).trans (hout p hp), fun p hp => ?_, fun x y hy hxy => ?_⟩
  · have hx : ε ≤ |cornerParam a b (ν (p - v))| := by
      have h1 {s t : ℝ} := le_cornerParam_sub (s := s) (t := t) ha hb (le_max_left a b)
        (le_max_right a b)
      have hc : 0 < max a b := ha.trans_le (le_max_left _ _)
      have h0 : cornerParam a b 0 = 0 := by simp [cornerParam]
      have he' : ε ≤ |ν (p - v)| / max a b := (le_div_iff₀ hc).2 hp
      rcases le_total 0 (ν (p - v)) with h | h
      · have := h1 h
        rw [h0, sub_zero, sub_zero] at this
        exact (he'.trans (by rw [abs_of_nonneg h]; exact this)).trans (le_abs_self _)
      · have := h1 h
        rw [h0, zero_sub, zero_sub] at this
        exact (he'.trans (by rw [abs_of_nonpos h]; exact this)).trans (neg_le_abs _)
    simp only [hH, hF, hD, cornerRamp_sub_max_eq_zero hε0 hx, mul_zero, zero_smul, add_zero]
  have hev : ν (v + x • e + max x 0 • d + y - v) = x * a + max x 0 * (b - a) := by
    rw [show v + x • e + max x 0 • d + y - v = x • e + max x 0 • d + y by abel, map_add, map_add,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul, hy, add_zero, hwd]
  rw [hH]
  simp only [hF, hD, hev, cornerParam_eval ha hb, cornerArc]
  rcases le_or_gt ε |x| with hx | hx
  · rw [cornerRamp_sub_max_eq_zero hε0 hx, mul_zero, zero_smul, add_zero,
      sub_eq_zero.1 (cornerRamp_sub_max_eq_zero hε0 hx)]
  · have h1 := hxy hx
    have h2 : χ (v + x • e + max x 0 • d + y) = 1 := by
      simp only [hχ]
      rw [show v + x • e + max x 0 • d + y - v = x • e + max x 0 • d + y by abel, min_eq_left,
        max_eq_right zero_le_one]
      have : ‖x • e + max x 0 • d + y‖ / r ≤ 1 := by rw [div_le_one hr]; exact h1
      linarith
    rw [h2, one_mul]
    module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **One corner.**  The corner at `v` of edge vectors `e` and `f` that do not fold back is taken
onto each small enough rounding, parameter by parameter, by a homeomorphism that fixes the points
outside the ball of radius `2 r` at `v`. -/
theorem exists_corner_homeomorph (v : E) {e f : E} (he : e ≠ 0) (hf : f ≠ 0)
    (hef : ‖f‖ • e ≠ -(‖e‖ • f)) {r : ℝ} (hr : 0 < r) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∃ H : E ≃ₜ E, (∀ p, 2 * r ≤ ‖p - v‖ → H p = p) ∧
      ∀ x : ℝ, H (v + x • e + max x 0 • (f - e)) = cornerArc ε v e f x := by
  set w := ‖f‖ • e + ‖e‖ • f with hw
  have hwpos : 0 < ‖e‖ * ‖f‖ + ⟪e, f⟫ := by
    have h1 : 0 < ‖w‖ ^ 2 := by
      refine pow_pos (norm_pos_iff.2 fun h => hef ?_) 2
      exact eq_neg_of_add_eq_zero_left h
    rw [hw, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      norm_norm, norm_norm] at h1
    have : 0 < ‖e‖ * ‖f‖ := by positivity
    nlinarith [mul_pos this this]
  have ha : 0 < ⟪w, e⟫ := by
    rw [hw, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm e f,
      real_inner_self_eq_norm_sq]
    have : 0 < ‖e‖ := norm_pos_iff.2 he
    nlinarith [mul_pos this hwpos]
  have hb : 0 < ⟪w, f⟫ := by
    rw [hw, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    have : 0 < ‖f‖ := norm_pos_iff.2 hf
    nlinarith [mul_pos this hwpos]
  obtain ⟨ε₁, hε₁, hH⟩ := exists_corner_push v (innerSL ℝ w) ha hb hr
  refine ⟨min ε₁ (r / (‖e‖ + ‖f‖ + 1)), by positivity, fun ε hε => ?_⟩
  obtain ⟨hεlt, hεr⟩ := lt_min_iff.1 hε.2
  rw [lt_div_iff₀ (by positivity)] at hεr
  obtain ⟨H, hout, -, harc⟩ := hH ε ⟨hε.1, hεlt⟩
  refine ⟨H, hout, fun x => ?_⟩
  have h := harc x 0 (map_zero _) fun hx => ?_
  · simpa using h
  rw [add_zero]
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, zero_smul, add_zero, norm_smul, Real.norm_eq_abs]
    nlinarith [norm_nonneg e, norm_nonneg f, abs_nonneg x]
  · rw [max_eq_left h, ← smul_add, add_sub_cancel, norm_smul, Real.norm_eq_abs]
    nlinarith [norm_nonneg e, norm_nonneg f, abs_nonneg x]

/-- **Many small supports at once.**  Finitely many homeomorphisms, each moving points of its own
set only, the sets pairwise disjoint, are given by one homeomorphism. -/
theorem exists_homeomorph_forall_apply {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (H : ι → X ≃ₜ X) {B : ι → Set X} (hH : ∀ a, ∀ p ∉ B a, H a p = p)
    (hB : Pairwise (Function.onFun Disjoint B)) :
    ∃ G : X ≃ₜ X, (∀ a, ∀ p ∈ B a, G p = H a p) ∧ ∀ p, (∀ a, p ∉ B a) → G p = p := by
  classical
  have := Fintype.ofFinite ι
  suffices key : ∀ s : Finset ι, ∃ G : X ≃ₜ X, (∀ a ∈ s, ∀ p ∈ B a, G p = H a p) ∧
      ∀ p, (∀ a ∈ s, p ∉ B a) → G p = p by
    obtain ⟨G, h1, h2⟩ := key Finset.univ
    exact ⟨G, fun a => h1 a (Finset.mem_univ a), fun p hp => h2 p fun a _ => hp a⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl X, by simp, fun p _ => rfl⟩
  | @insert a s has ih =>
    obtain ⟨G, h1, h2⟩ := ih
    have hmap : ∀ b, ∀ p ∈ B b, H b p ∈ B b := fun b p hp => by
      by_contra h
      exact h (by rw [(H b).injective (hH b _ h)]; exact hp)
    refine ⟨G.trans (H a), fun b hb p hp => ?_, fun p hp => ?_⟩
    · rcases Finset.mem_insert.1 hb with rfl | hb
      · rw [Homeomorph.trans_apply, h2 p fun c hc hpc => disjoint_left.1
          (hB fun e : b = c => has (e ▸ hc)) hp hpc]
      · rw [Homeomorph.trans_apply, h1 b hb p hp, hH a _ fun h =>
          disjoint_left.1 (hB fun e : b = a => has (e ▸ hb)) (hmap b p hp) h]
    · rw [Homeomorph.trans_apply, h2 p fun b hb => hp b (Finset.mem_insert_of_mem hb),
        hH a p (hp a (Finset.mem_insert_self a s))]

end LowDimensionalTopology

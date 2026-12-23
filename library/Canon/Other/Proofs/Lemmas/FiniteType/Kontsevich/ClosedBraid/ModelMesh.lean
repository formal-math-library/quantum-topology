import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ClosedBraid.Model
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The critical points of the model of a closed braid

When the points are scaled by a small factor, the height on the model has critical points only
at a quarter turn each side of the angle `0`, outside the arc of the letters: a cup and a cap for
each strand.

## Main definitions

* `Canon.Kontsevich.ClosedBraid.IsSmall`: the conditions on the factor.
* `Canon.Kontsevich.ClosedBraid.modelMesh`: the cups and caps as marked parameters.

## Main results

* `Canon.Kontsevich.ClosedBraid.eventually_isSmall`: all small factors are admitted.
* `Canon.Kontsevich.ClosedBraid.IsSmall.isCriticalMesh`: they are exactly the critical points.
-/

noncomputable section

open scoped ContDiff Topology
open Real Set Filter Function

namespace Canon.Kontsevich.ClosedBraid

variable {n : ℕ} (w : BraidWord n)

/-- The height along a position. -/
def modelHeight (ε : ℝ) (p : Fin n) (θ : ℝ) : ℝ := height (modelPoint w ε p θ)

/-- The first coordinate of a position is smooth. -/
lemma contDiff_modelSystem_fst (p : Fin n) :
    ContDiff ℝ ∞ fun θ => ((modelSystem w).point p θ).1 :=
  contDiff_fst.comp ((modelSystem w).contDiff p)

/-- The height along a position is smooth. -/
lemma contDiff_modelHeight (ε : ℝ) (p : Fin n) : ContDiff ℝ ∞ (modelHeight w ε p) := by
  have h : modelHeight w ε p = fun θ =>
      exp (-(ε * ((modelSystem w).point p θ).1)) * sin (2 * π * θ) :=
    funext (height_modelPoint w ε p)
  have := contDiff_modelSystem_fst w p
  rw [h]
  fun_prop

/-- The slope of the height along a position. -/
lemma deriv_modelHeight (ε : ℝ) (p : Fin n) (θ : ℝ) : deriv (modelHeight w ε p) θ =
    exp (-(ε * ((modelSystem w).point p θ).1)) * (2 * π * cos (2 * π * θ) -
      ε * deriv (fun t => ((modelSystem w).point p t).1) θ * sin (2 * π * θ)) := by
  have hv := ((contDiff_modelSystem_fst w p).differentiable (by simp) θ).hasDerivAt
  have ha : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 * π)
  rw [show modelHeight w ε p = fun t =>
      exp (-(ε * ((modelSystem w).point p t).1)) * sin (2 * π * t) from
    funext (height_modelPoint w ε p), ((hv.const_mul ε).fun_neg.exp.fun_mul ha.sin).deriv]
  ring

/-- A small factor: the slope of the motion does not outweigh that of the circles, and the arc
stays between the levels `± 3 / 4`, which all circles cross. -/
structure IsSmall (ε : ℝ) : Prop where
  pos : 0 < ε
  slope_lt : ∀ p, ∀ θ ∈ Icc (-1 / 8 : ℝ) (1 / 8),
    ε * |deriv (fun t => ((modelSystem w).point p t).1) θ| < 4
  abs_height_lt : ∀ p, ∀ θ ∈ Icc (-1 / 8 : ℝ) (1 / 8), |modelHeight w ε p θ| < 3 / 4
  lt_radius : ∀ p : Fin n, 3 / 4 < radius ε p

/-- In the arc the sine is at most a half of the square root of two. -/
lemma abs_sin_le_of_mem_arc {θ : ℝ} (hθ : θ ∈ Icc (-1 / 8 : ℝ) (1 / 8)) :
    |sin (2 * π * θ)| ≤ √2 / 2 := by
  rw [← sin_pi_div_four, abs_le, ← sin_neg]
  constructor <;>
    refine strictMonoOn_sin.monotoneOn ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ <;>
      nlinarith [pi_pos, hθ.1, hθ.2]

/-- All small factors are small. -/
theorem eventually_isSmall : ∀ᶠ ε in 𝓝[>] 0, IsSmall w ε := by
  have h2 : √2 / 2 < 3 / 4 := by
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]
  have hev : ∀ {g : ℝ → ℝ}, Continuous g → ∀ {a : ℝ}, g 0 < a → ∀ᶠ ε in 𝓝[>] 0, g ε < a :=
    fun hg _ ha => (hg.continuousAt.eventually_lt continuousAt_const ha).filter_mono
      nhdsWithin_le_nhds
  have h : ∀ p : Fin n, ∀ᶠ ε in 𝓝[>] 0,
      (∀ θ ∈ Icc (-1 / 8 : ℝ) (1 / 8),
        ε * |deriv (fun t => ((modelSystem w).point p t).1) θ| < 4) ∧
      (∀ θ ∈ Icc (-1 / 8 : ℝ) (1 / 8), |modelHeight w ε p θ| < 3 / 4) ∧
      3 / 4 < radius ε p := by
    intro p
    have hc := contDiff_modelSystem_fst w p
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 / 8 : ℝ) (1 / 8))
      (contDiff_infty_iff_deriv.1 hc).2.continuous.continuousOn
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 / 8 : ℝ) (1 / 8))
      hc.continuous.continuousOn
    simp only [Real.norm_eq_abs] at hB hC
    filter_upwards [self_mem_nhdsWithin, hev (g := fun ε => ε * B) (by fun_prop) (a := 4) (by simp),
      hev (g := fun ε => exp (ε * C) * (√2 / 2)) (by fun_prop) (a := 3 / 4) (by simpa using h2),
      hev (g := fun ε => -radius ε p) (by unfold radius; fun_prop) (a := -(3 / 4))
        (by simp [radius]; norm_num)] with ε hε hεB hεC hr
    have hε' : 0 < ε := hε
    refine ⟨fun θ hθ => lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hB θ hθ) hε'.le) hεB,
      fun θ hθ => lt_of_le_of_lt ?_ hεC, by linarith⟩
    rw [modelHeight, height_modelPoint, abs_mul, abs_of_pos (exp_pos _)]
    refine mul_le_mul (exp_le_exp.2 ?_) (abs_sin_le_of_mem_arc hθ) (abs_nonneg _) (exp_pos _).le
    nlinarith [(abs_le.1 (hC θ hθ)).1]
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 h] with ε hε hp
  exact ⟨hε, fun p => (hp p).1, fun p => (hp p).2.1, fun p => (hp p).2.2⟩

/-- Outside the arc the height is that of a circle. -/
lemma exists_modelHeight_eventuallyEq (ε : ℝ) (p : Fin n) {θ : ℝ}
    (hθ : θ ∈ Icc (-1 / 4 : ℝ) (3 / 4)) (hout : θ ∉ Icc (-1 / 8 : ℝ) (1 / 8)) :
    ∃ q : Fin n, modelHeight w ε p =ᶠ[𝓝 θ] fun t => radius ε q * sin (2 * π * t) := by
  rcases lt_or_ge θ (-1 / 8) with h | h
  · refine ⟨p, ?_⟩
    filter_upwards [Ioo_mem_nhds (show -7 / 8 < θ by linarith [hθ.1]) h] with t ht
    exact (modelPoint_of_point_eq_base w (modelSystem_point_of_le w ht.1.le ht.2.le p)).1
  · have h' : 1 / 8 < θ := lt_of_not_ge fun h' => hout ⟨h, h'⟩
    refine ⟨(BraidWord.track w).perm p, ?_⟩
    filter_upwards [Ioo_mem_nhds h' (show θ < 7 / 8 by linarith [hθ.2])] with t ht
    exact (modelPoint_of_point_eq_base w (modelSystem_point_of_ge w ht.1.le ht.2 p)).1

/-- The slope of the height of a circle. -/
lemma deriv_circleHeight (r : ℝ) : deriv (fun t => r * sin (2 * π * t)) =
    fun t => r * (2 * π * cos (2 * π * t)) := by
  funext t
  have ha : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  rw [(ha.sin.const_mul r).deriv]
  ring

variable {w} {ε : ℝ}

/-- The slope is zero exactly a quarter turn from the angle `0`, and the curvature is not. -/
lemma IsSmall.deriv_modelHeight_eq_zero_iff (h : IsSmall w ε) (p : Fin n) (θ : ℝ) :
    (deriv (modelHeight w ε p) θ = 0 ↔ cos (2 * π * θ) = 0) ∧
      (deriv (modelHeight w ε p) θ = 0 → deriv (deriv (modelHeight w ε p)) θ ≠ 0) := by
  wlog hθ : θ ∈ Icc (-1 / 4 : ℝ) (3 / 4) generalizing p θ
  · set j := ⌊θ + 1 / 4⌋
    have h₁ := Int.floor_le (θ + 1 / 4)
    have h₂ := Int.lt_floor_add_one (θ + 1 / 4)
    obtain ⟨hz, hnd⟩ := this (((BraidWord.track w).perm ^ j) p) (θ - j) ⟨by linarith, by linarith⟩
    have hshift : modelHeight w ε p =
        fun t => modelHeight w ε (((BraidWord.track w).perm ^ j) p) (t - j) := by
      funext t
      rw [modelHeight, modelHeight, ← modelPoint_add_intCast, sub_add_cancel]
    have hd : deriv (modelHeight w ε p) =
        fun t => deriv (modelHeight w ε (((BraidWord.track w).perm ^ j) p)) (t - j) := by
      funext t; rw [hshift, deriv_comp_sub_const]
    rw [show 2 * π * (θ - j) = 2 * π * θ - j * (2 * π) by ring,
      cos_sub_int_mul_two_pi] at hz
    rw [hd, deriv_comp_sub_const]
    exact ⟨hz, hnd⟩
  by_cases hin : θ ∈ Icc (-1 / 8 : ℝ) (1 / 8)
  · have hcos : √2 / 2 ≤ cos (2 * π * θ) := by
      rw [← cos_pi_div_four, ← cos_abs (2 * π * θ)]
      refine cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) ?_
      rw [abs_le]
      constructor <;> nlinarith [pi_pos, hin.1, hin.2]
    have hpos : 0 < deriv (modelHeight w ε p) θ := by
      rw [deriv_modelHeight]
      refine mul_pos (exp_pos _) (sub_pos.2 (lt_of_le_of_lt ((le_abs_self _).trans ?_) (b := 4) ?_))
      · rw [abs_mul, abs_mul, abs_of_pos h.pos]
        exact (mul_le_of_le_one_right (by have := h.pos; positivity)
          (abs_sin_le_one _)).trans (h.slope_lt p θ hin).le
      · have : 1.4 ≤ √2 := le_sqrt_of_sq_le (by norm_num)
        nlinarith [pi_gt_d2]
    exact ⟨iff_of_false hpos.ne' fun h0 => by
      rw [h0] at hcos; linarith [sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)],
      fun h0 => absurd h0 hpos.ne'⟩
  · obtain ⟨q, hq⟩ := exists_modelHeight_eventuallyEq w ε p hθ hin
    rw [hq.deriv_eq, hq.deriv.deriv_eq, deriv_circleHeight]
    have hz : ∀ t, radius ε q * (2 * π * cos (2 * π * t)) = 0 ↔ cos (2 * π * t) = 0 := fun t => by
      simp [(radius_pos ε q).ne', pi_ne_zero]
    refine ⟨hz θ, fun h0 => ?_⟩
    have hs : sin (2 * π * θ) ≠ 0 := fun hs => by
      have := sin_sq_add_cos_sq (2 * π * θ)
      rw [hs, (hz θ).1 h0] at this
      norm_num at this
    have ha : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) θ := by
      simpa using (hasDerivAt_id θ).const_mul (2 * π)
    rw [((ha.cos.const_mul (2 * π)).const_mul (radius ε q)).deriv]
    simp [(radius_pos ε q).ne', pi_ne_zero, hs]

variable (w)

/-- The cups and caps of the circles, evenly spaced. -/
def modelMesh : Mesh (numCircles w) where
  num c := 2 * turns w c
  point c k := (k : ℝ) / (2 * turns w c : ℕ)
  strictMono_point c k l hkl := by
    have hm : (0 : ℝ) < (2 * turns w c : ℕ) := by
      have := turns_pos w c; positivity
    exact div_lt_div_of_pos_right (by exact_mod_cast hkl) hm
  point_zero c := by simp
  point_last c := by
    have hm : ((2 * turns w c : ℕ) : ℝ) ≠ 0 := by
      have := turns_pos w c; positivity
    exact div_self hm

variable {w}

/-- The height along a circle is that along the position in which it starts. -/
lemma height_comp_modelCurves (c : Fin (numCircles w)) : height ∘ modelCurves w ε c =
    fun t => modelHeight w ε (startPos w c) (turns w c * t - 1 / 4) := rfl

/-- The slope of the height along a circle. -/
lemma deriv_height_comp_modelCurves (c : Fin (numCircles w)) :
    deriv (height ∘ modelCurves w ε c) = fun t =>
      turns w c * deriv (modelHeight w ε (startPos w c)) (turns w c * t - 1 / 4) := by
  funext t
  have ha : HasDerivAt (fun u : ℝ => (turns w c : ℝ) * u - 1 / 4) (turns w c) t := by
    simpa using ((hasDerivAt_id t).const_mul (turns w c : ℝ)).sub_const (1 / 4 : ℝ)
  have hc : HasDerivAt (fun u => modelHeight w ε (startPos w c) (turns w c * u - 1 / 4)) _ t :=
    ((contDiff_modelHeight w ε _).differentiable (by simp) _).hasDerivAt.comp t ha
  rw [height_comp_modelCurves, hc.deriv, mul_comm]

/-- The critical parameters of the model are its cups and caps, and they are non-degenerate. -/
theorem IsSmall.isCriticalMesh (h : IsSmall w ε) :
    IsCriticalMesh (modelMesh w) (modelCurves w ε) := by
  have hm : ∀ c, (turns w c : ℝ) ≠ 0 := fun c => by exact_mod_cast (turns_pos w c).ne'
  refine ⟨⟨isLinkCurves_curve (modelLink w h.pos.ne'), fun c t h0 => ?_⟩, fun c s hs => ?_⟩
  · rw [deriv_height_comp_modelCurves] at h0 ⊢
    have h0' := (mul_eq_zero.1 h0).resolve_left (hm c)
    have hd : ∀ u, HasDerivAt (deriv (modelHeight w ε (startPos w c)))
        (deriv (deriv (modelHeight w ε (startPos w c))) u) u := fun u =>
      ((contDiff_infty_iff_deriv.1 (contDiff_modelHeight w ε _)).2.differentiable
        (by simp) u).hasDerivAt
    have ha : HasDerivAt (fun u : ℝ => (turns w c : ℝ) * u - 1 / 4) (turns w c) t := by
      simpa using ((hasDerivAt_id t).const_mul (turns w c : ℝ)).sub_const (1 / 4 : ℝ)
    have hc : HasDerivAt (fun u => (turns w c : ℝ) *
        deriv (modelHeight w ε (startPos w c)) (turns w c * u - 1 / 4)) _ t :=
      ((hd _).comp t ha).const_mul (turns w c : ℝ)
    rw [hc.deriv]
    exact mul_ne_zero (hm c) (mul_ne_zero ((h.deriv_modelHeight_eq_zero_iff _ _).2 h0') (hm c))
  · rw [deriv_height_comp_modelCurves, mul_eq_zero, or_iff_right (hm c),
      (h.deriv_modelHeight_eq_zero_iff _ _).1,
      show 2 * π * (turns w c * s - 1 / 4) = 2 * π * turns w c * s - π / 2 by ring,
      cos_sub_pi_div_two, sin_eq_zero_iff]
    constructor
    · rintro ⟨z, hz⟩
      have hz' : (z : ℝ) = 2 * turns w c * s := by
        apply mul_right_cancel₀ pi_ne_zero
        linear_combination hz
      have h₁ : (0 : ℝ) ≤ z := by rw [hz']; have := hs.1; positivity
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ z by exact_mod_cast h₁)
      have hk : k ≤ 2 * turns w c := by
        have : ((k : ℤ) : ℝ) ≤ 2 * turns w c := by
          rw [hz']; exact mul_le_of_le_one_right (by positivity) hs.2
        exact_mod_cast this
      refine ⟨⟨k, Nat.lt_succ_of_le hk⟩, ?_⟩
      show (k : ℝ) / (2 * turns w c : ℕ) = s
      rw [Int.cast_natCast] at hz'
      rw [hz']
      push_cast
      field_simp [hm c]
    · rintro ⟨k, rfl⟩
      refine ⟨(k : ℕ), ?_⟩
      show ((k : ℕ) : ℤ) * π = 2 * π * turns w c * ((k : ℝ) / (2 * turns w c : ℕ))
      push_cast
      field_simp [hm c]

/-- The model is a Morse link. -/
theorem IsSmall.isMorse (h : IsSmall w ε) : (modelLink w h.pos.ne').IsMorse :=
  h.isCriticalMesh.morse

end Canon.Kontsevich.ClosedBraid

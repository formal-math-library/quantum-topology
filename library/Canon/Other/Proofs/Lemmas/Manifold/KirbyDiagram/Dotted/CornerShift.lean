import Canon.Other.Proofs.Lemmas.Manifold.DottedUnknotBall
import Canon.Other.Proofs.Lemmas.TQFT.Surface.RadialCorrection
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.Monotone.Union

/-!
# Smoothing a corner by a shift

For a function `g` equal to `|a|` outside `|a| < 5` the points `(a, b, z)` are shifted in `b` so
that the corner `z = 0, b = |a|` is carried onto the graph `z = 0, b = g a`: each line in `b` is
mapped increasingly onto itself, by the identity outside a box, smoothly off the corner point.

## Main definitions

* `Canon.DottedBirth.shift g`: the displacement in `b`;
* `Canon.DottedBirth.shiftWidth`: the half-width of the box in `b`.

## Main results

* `Canon.DottedBirth.strictMono_add_shift`: each line is mapped increasingly;
* `Canon.DottedBirth.add_shift_eq_iff`: the corner goes onto the graph.
-/

noncomputable section

open Set Filter Real
open scoped ContDiff Topology

namespace Canon.DottedBirth

/-- A bound for the slope of `Real.smoothTransition`. -/
theorem exists_slope_bound : ∃ L : ℝ, 1 ≤ L ∧ ∀ x, |deriv smoothTransition x| ≤ L := by
  obtain ⟨C, -, hC⟩ := exists_bound_deriv_smoothTransition
  exact ⟨max C 1, le_max_right _ _, fun x => (hC x).trans (le_max_left _ _)⟩

/-- Small enough for `shift` to move less than the points. -/
def shiftRate : ℝ := min (1 / (64 * exists_slope_bound.choose)) (1 / log 65)

theorem slopeBound_pos : 0 < exists_slope_bound.choose :=
  one_pos.trans_le exists_slope_bound.choose_spec.1

theorem shiftRate_pos : 0 < shiftRate :=
  lt_min (one_div_pos.2 (mul_pos (by norm_num) slopeBound_pos))
    (one_div_pos.2 (log_pos (by norm_num)))

/-- One on `h ≤ 64`, zero for large `h`, with a small slope. -/
def fade (h : ℝ) : ℝ := smoothTransition (2 - shiftRate * log (1 + h))

theorem fade_eq_one {h : ℝ} (h0 : 0 ≤ h) (h64 : h ≤ 64) : fade h = 1 := by
  refine smoothTransition.one_of_one_le ?_
  have h1 : shiftRate * log (1 + h) ≤ 1 / log 65 * log 65 :=
    mul_le_mul (min_le_right _ _) (log_le_log (by linarith) (by linarith))
      (log_nonneg (by linarith)) (one_div_nonneg.2 (log_nonneg (by norm_num)))
  rw [one_div_mul_cancel (log_pos (by norm_num : (1 : ℝ) < 65)).ne'] at h1
  linarith

/-- The half-width of the box in which points are shifted. -/
def shiftWidth : ℝ := √(exp (2 / shiftRate))

theorem fade_eq_zero {h : ℝ} (h1 : shiftWidth ^ 2 ≤ h) : fade h = 0 := by
  refine smoothTransition.zero_of_nonpos ?_
  rw [shiftWidth, sq_sqrt (exp_pos _).le] at h1
  have h2 : 2 / shiftRate ≤ log (1 + h) :=
    (le_log_iff_exp_le (by linarith [exp_pos (2 / shiftRate)])).2 (by linarith)
  rw [div_le_iff₀ shiftRate_pos] at h2
  linarith

theorem hasDerivAt_fade {h : ℝ} (h0 : 0 ≤ h) : HasDerivAt fade
    (deriv smoothTransition (2 - shiftRate * log (1 + h)) * -(shiftRate * (1 / (1 + h)))) h :=
  ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp h
    ((((hasDerivAt_id h).const_add 1).log (by simp only [id]; linarith)).const_mul shiftRate
      |>.const_sub 2)

variable (g : ℝ → ℝ)

/-- The displacement in `b` of the point `(a, b, z)`. -/
def shift (a b z : ℝ) : ℝ :=
  smoothTransition (6 - |a|) * fade (b ^ 2 + z ^ 2) *
    (g a - DottedUnknot.height (a ^ 2) (b ^ 2 + z ^ 2))

theorem shift_eq_zero {a b z : ℝ} (h : 6 ≤ |a| ∨ shiftWidth ^ 2 ≤ b ^ 2 + z ^ 2) :
    shift g a b z = 0 := by
  rcases h with h | h
  · simp [shift, smoothTransition.zero_of_nonpos (show 6 - |a| ≤ 0 by linarith)]
  · simp [shift, fade_eq_zero h]

theorem continuous_shift (hg : Continuous g) :
    Continuous fun q : ℝ × ℝ × ℝ => shift g q.1 q.2.1 q.2.2 := by
  have hh : Continuous fun q : ℝ × ℝ × ℝ => q.2.1 ^ 2 + q.2.2 ^ 2 := by fun_prop
  have hf : Continuous fun q : ℝ × ℝ × ℝ => fade (q.2.1 ^ 2 + q.2.2 ^ 2) :=
    smoothTransition.continuous.comp (continuous_const.sub (continuous_const.mul
      ((continuous_const.add hh).log fun q => by simp only [Pi.add_apply]; positivity)))
  exact ((smoothTransition.continuous.comp
    (continuous_const.sub continuous_fst.abs)).mul hf).mul ((hg.comp continuous_fst).sub
      (by unfold DottedUnknot.height DottedUnknot.heightSq; fun_prop))

/-- The shift is smooth off the corner point. -/
theorem contDiffAt_shift (hg : ContDiff ℝ ∞ g) {q : ℝ × ℝ × ℝ} (hq : q ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => shift g q.1 q.2.1 q.2.2) q := by
  have hth : 0 < q.2.1 ^ 2 + q.2.2 ^ 2 ∨ 0 < q.1 ^ 2 := by
    by_contra h
    simp only [not_or, not_lt] at h
    exact hq (Prod.ext ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h.2 (sq_nonneg _)))
      (Prod.ext (by simp; nlinarith) (by simp; nlinarith)))
  have hl : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => smoothTransition (6 - |q.1|)) q := by
    rcases eq_or_ne q.1 0 with h | h
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.abs.continuousAt.eventually
        (eventually_lt_nhds (show |q.1| < 1 by simp [h]))] with u hu
      exact smoothTransition.one_of_one_le (by linarith)
    · exact smoothTransition.contDiffAt.comp q
        (contDiffAt_const.sub ((contDiffAt_abs h).comp q contDiffAt_fst))
  have hh : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.1 ^ 2 + q.2.2 ^ 2) q := by fun_prop
  have hf : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => fade (q.2.1 ^ 2 + q.2.2 ^ 2)) q :=
    smoothTransition.contDiffAt.comp q (contDiffAt_const.sub (contDiffAt_const.mul
      ((contDiffAt_const.add hh).log (by positivity))))
  refine (hl.mul hf).mul ((hg.contDiffAt.comp q contDiffAt_fst).sub ?_)
  have hs := DottedUnknot.heightSq_pos hth
  have hr := DottedUnknot.radicand_pos hth
  unfold DottedUnknot.height DottedUnknot.heightSq at *
  have ht : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => 1023 / 1024 * q.1 ^ 2) q := by fun_prop
  exact ((ht.add (((ht.pow 2).add ((hh.pow 2).div_const 256)).sqrt hr.ne')).div_const 2).sqrt hs.ne'

variable {g}

/-- The shift in `b` has slope above `-3/4`. -/
theorem exists_hasDerivAt_shift (hg : ∀ a, |a| ≤ 6 → |g a| ≤ 6) {a b z : ℝ}
    (hth : 0 < b ^ 2 + z ^ 2 ∨ 0 < a ^ 2) :
    ∃ d, -(3 / 4) ≤ d ∧ HasDerivAt (fun b => shift g a b z) d b := by
  set h := b ^ 2 + z ^ 2 with hh
  have h0 : 0 ≤ h := by positivity
  have hd : HasDerivAt (fun b => b ^ 2 + z ^ 2) (2 * b) b := by
    simpa using (hasDerivAt_pow 2 b).add_const (z ^ 2)
  have hH : HasDerivAt (fun b => DottedUnknot.height (a ^ 2) (b ^ 2 + z ^ 2))
      (DottedUnknot.heightDeriv (a ^ 2) h * (2 * b)) b :=
    HasDerivAt.comp (h₂ := DottedUnknot.height (a ^ 2)) b (DottedUnknot.hasDerivAt_height hth) hd
  have hF : HasDerivAt (fun b => fade (b ^ 2 + z ^ 2))
      (deriv smoothTransition (2 - shiftRate * log (1 + h)) * -(shiftRate * (1 / (1 + h))) *
        (2 * b)) b := HasDerivAt.comp (h₂ := fade) b (hasDerivAt_fade h0) hd
  refine ⟨_, ?_, (hF.const_mul (smoothTransition (6 - |a|))).mul (hH.const_sub (g a))⟩
  simp only [← hh]
  rcases le_or_gt 6 |a| with ha | ha
  · simp [smoothTransition.zero_of_nonpos (show 6 - |a| ≤ 0 by linarith)]
    norm_num
  set l := smoothTransition (6 - |a|)
  set s := deriv smoothTransition (2 - shiftRate * log (1 + h))
  set e := DottedUnknot.heightDeriv (a ^ 2) h
  set σ := DottedUnknot.height (a ^ 2) h
  have hl : l ∈ Icc (0 : ℝ) 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hf : fade h ∈ Icc (0 : ℝ) 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have he : h * e ^ 2 ≤ 1 / 64 := DottedUnknot.heightDeriv_bound h0 hth
  have hbe : |2 * b * e| ≤ 1 / 4 := by
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right (show b ^ 2 ≤ h by nlinarith) (sq_nonneg e)]
  have hσ : σ ^ 2 ≤ 36 + h / 32 := by
    rw [DottedUnknot.sq_height]
    refine (DottedUnknot.heightSq_le h0).trans (add_le_add_left (max_le ?_ (by norm_num)) _)
    nlinarith [abs_nonneg a, sq_abs a]
  have hσ' : |g a - σ| ≤ 12 + √h := by
    have : σ ≤ 6 + √h := by
      nlinarith [sqrt_nonneg h, sq_sqrt h0, DottedUnknot.height_nonneg (a ^ 2) h]
    rw [abs_le]
    have := abs_le.1 (hg a ha.le)
    have := DottedUnknot.height_nonneg (a ^ 2) h
    constructor <;> linarith [sqrt_nonneg h]
  have hs : |s| * shiftRate ≤ 1 / 64 := by
    have h1 := (exists_slope_bound.choose_spec.2 (2 - shiftRate * log (1 + h)))
    have h2 : shiftRate ≤ 1 / (64 * exists_slope_bound.choose) := min_le_left _ _
    rw [le_div_iff₀ (mul_pos (by norm_num) slopeBound_pos)] at h2
    nlinarith [mul_le_mul_of_nonneg_right h1 shiftRate_pos.le]
  have hb : |2 * b| * |g a - σ| ≤ 26 * (1 + h) := by
    have h1 : |b| ≤ √h := abs_le_sqrt (by nlinarith)
    rw [abs_mul, abs_two]
    calc 2 * |b| * |g a - σ| ≤ 2 * √h * (12 + √h) := by gcongr
      _ ≤ 26 * (1 + h) := by nlinarith [sq_sqrt h0, sq_nonneg (√h - 1)]
  have hB : |l * (s * -(shiftRate * (1 / (1 + h))) * (2 * b)) * (g a - σ)| ≤ 26 / 64 := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_mul, abs_of_pos shiftRate_pos,
      abs_of_pos (show 0 < 1 / (1 + h) by positivity), abs_of_nonneg hl.1]
    calc l * (|s| * (shiftRate * (1 / (1 + h))) * |2 * b|) * |g a - σ|
        = l * (|s| * shiftRate) * ((1 / (1 + h)) * (|2 * b| * |g a - σ|)) := by ring
      _ ≤ 1 * (1 / 64) * (1 / (1 + h) * (26 * (1 + h))) := by
          exact mul_le_mul (mul_le_mul hl.2 hs (mul_nonneg (abs_nonneg _) shiftRate_pos.le)
              zero_le_one)
            (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity) (by norm_num)
      _ = 26 / 64 := by field_simp
  have hA : |l * fade h * -(e * (2 * b))| ≤ 1 / 4 := by
    rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hl.1, abs_of_nonneg hf.1, mul_comm e]
    exact (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ hl.2 hf.1 hf.2)).trans hbe
  linarith [neg_abs_le (l * (s * -(shiftRate * (1 / (1 + h))) * (2 * b)) * (g a - σ)),
    neg_abs_le (l * fade h * -(e * (2 * b)))]

/-- Each line in `b` is mapped increasingly. -/
theorem strictMono_add_shift (hgc : Continuous g) (hg : ∀ a, |a| ≤ 6 → |g a| ≤ 6) (a z : ℝ) :
    StrictMono fun b => b + shift g a b z := by
  have hc : Continuous fun b => b + shift g a b z :=
    continuous_id.add ((continuous_shift g hgc).comp (by fun_prop : Continuous fun b => (a, b, z)))
  have hd : ∀ s : Set ℝ, Convex ℝ s → (0 : ℝ) ∉ interior s →
      StrictMonoOn (fun b => b + shift g a b z) s := fun s hs h0 =>
    strictMonoOn_of_deriv_pos hs hc.continuousOn fun b hb => by
      have hb0 : b ≠ 0 := fun e => h0 (e ▸ hb)
      obtain ⟨d, hd, hD⟩ := exists_hasDerivAt_shift hg (a := a) (b := b) (z := z)
        (.inl (by positivity))
      rw [((hasDerivAt_id' b).fun_add hD).deriv]
      linarith
  exact StrictMonoOn.Iic_union_Ici (a := (0 : ℝ)) (hd (Iic 0) (convex_Iic 0) (by simp))
    (hd (Ici 0) (convex_Ici 0) (by simp))

/-- The corner goes onto the graph. -/
theorem add_shift_eq_iff (hgc : Continuous g) (hg : ∀ a, |a| ≤ 6 → |g a| ≤ 6)
    (habs : ∀ a, 5 ≤ |a| → g a = |a|) (a b : ℝ) : b + shift g a b 0 = g a ↔ b = |a| := by
  have hh : DottedUnknot.height (a ^ 2) (|a| ^ 2) = |a| := by
    rw [DottedUnknot.height, DottedUnknot.heightSq, sq_abs,
      show (1023 / 1024 * a ^ 2) ^ 2 + (a ^ 2) ^ 2 / 256 = (1025 / 1024 * a ^ 2) ^ 2 by ring,
      sqrt_sq (by positivity),
      show (1023 / 1024 * a ^ 2 + 1025 / 1024 * a ^ 2) / 2 = a ^ 2 by ring, sqrt_sq_eq_abs]
  have hv : |a| + shift g a |a| 0 = g a := by
    rw [shift, zero_pow two_ne_zero, add_zero, hh]
    rcases le_or_gt 5 |a| with h | h
    · simp [habs a h]
    · rw [smoothTransition.one_of_one_le (by linarith), fade_eq_one (sq_nonneg _)
        (by nlinarith [abs_nonneg a])]
      ring
  exact ⟨fun h => (strictMono_add_shift hgc hg a 0).injective (h.trans hv.symm),
    fun h => h ▸ hv⟩

end Canon.DottedBirth

end

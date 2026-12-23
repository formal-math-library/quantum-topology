import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Moving real points of the closed disc, chord by chord

An increasing bijection `f` of `[-1, 1]` onto itself extends to a homeomorphism of the closed unit
disc that maps the vertical chord over `x` linearly onto the chord over `f x`.  With the piecewise
linear `f` it moves any increasing family of points of `(-1, 1)` to any other one, and it keeps
vertical lines, the two half planes and the boundary circle.

## Main definitions and results

* `Knots.interpolate`: the piecewise linear function through given knots.
* `Complex.chordHomeomorph`: the homeomorphism of the disc.
-/

open Set Metric Filter Topology

namespace Knots

/-- The piecewise linear function with the values `Q k` at the increasing knots `P k`, constant
outside their range. -/
noncomputable def interpolate {m : ℕ} (P Q : Fin (m + 1) → ℝ) (x : ℝ) : ℝ :=
  Q 0 + ∑ k : Fin m, (Q k.succ - Q k.castSucc) *
    max 0 (min 1 ((x - P k.castSucc) / (P k.succ - P k.castSucc)))

variable {m : ℕ} {P Q : Fin (m + 1) → ℝ}

/-- The interpolation is continuous. -/
theorem continuous_interpolate (P Q : Fin (m + 1) → ℝ) : Continuous (interpolate P Q) := by
  unfold interpolate
  fun_prop

/-- The interpolation has the given values at the knots. -/
theorem interpolate_apply (hP : StrictMono P) (j : Fin (m + 1)) :
    interpolate P Q (P j) = Q j := by
  have h : ∀ k : Fin m, max 0 (min 1 ((P j - P k.castSucc) / (P k.succ - P k.castSucc))) =
      if (k : ℕ) < j then 1 else 0 := by
    intro k
    have hk : 0 < P k.succ - P k.castSucc := sub_pos.2 (hP Fin.castSucc_lt_succ)
    split_ifs with h
    · have h1 : P k.succ ≤ P j := hP.monotone (Fin.le_iff_val_le_val.2 (by simpa using h))
      rw [min_eq_left ((one_le_div hk).2 (by linarith)), max_eq_right zero_le_one]
    · have h1 : P j ≤ P k.castSucc := hP.monotone (Fin.le_iff_val_le_val.2 (by simp; omega))
      rw [max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith)
        hk.le))]
  simp only [interpolate, h, mul_ite, mul_one, mul_zero]
  rw [← eq_sub_iff_add_eq']
  clear h
  induction j using Fin.induction with
  | zero => simp
  | succ i ih =>
    have e : ∀ k : Fin m, (if (k : ℕ) < (i.succ : Fin (m + 1)) then Q k.succ - Q k.castSucc
        else 0) = (if (k : ℕ) < (i.castSucc : Fin (m + 1)) then Q k.succ - Q k.castSucc else 0) +
        if k = i then Q k.succ - Q k.castSucc else 0 := by
      intro k
      simp only [Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
      split_ifs <;> first | omega | simp
    rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_add_distrib, ih,
      Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]
    ring

/-- Between the extreme knots the interpolation of increasing values is strictly increasing. -/
theorem strictMonoOn_interpolate (hP : StrictMono P) (hQ : StrictMono Q) :
    StrictMonoOn (interpolate P Q) (Icc (P 0) (P (Fin.last m))) := by
  intro x hx y hy hxy
  have hd : ∀ k : Fin m, 0 < P k.succ - P k.castSucc := fun k =>
    sub_pos.2 (hP Fin.castSucc_lt_succ)
  have hq : ∀ k : Fin m, 0 < Q k.succ - Q k.castSucc := fun k =>
    sub_pos.2 (hQ Fin.castSucc_lt_succ)
  have hmono : ∀ k : Fin m, max 0 (min 1 ((x - P k.castSucc) / (P k.succ - P k.castSucc))) ≤
      max 0 (min 1 ((y - P k.castSucc) / (P k.succ - P k.castSucc))) := fun k =>
    max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) (hd k).le))
  -- the interval of `x` below `y`
  obtain ⟨k, hk1, hk2⟩ : ∃ k : Fin m, P k.castSucc ≤ x ∧ x < P k.succ := by
    by_contra! hno
    have h : ∀ j : Fin (m + 1), P j ≤ x := fun j => by
      induction j using Fin.induction with
      | zero => exact hx.1
      | succ i ih => exact hno i ih
    linarith [h (Fin.last m), hy.2]
  refine add_lt_add_right (Finset.sum_lt_sum
    (fun i _ => mul_le_mul_of_nonneg_left (hmono i) (hq i).le)
    ⟨k, Finset.mem_univ k, mul_lt_mul_of_pos_left ?_ (hq k)⟩) _
  have h0 : 0 ≤ (x - P k.castSucc) / (P k.succ - P k.castSucc) :=
    div_nonneg (by linarith) (hd k).le
  have h1 : (x - P k.castSucc) / (P k.succ - P k.castSucc) < 1 :=
    (div_lt_one (hd k)).2 (by linarith)
  rw [min_eq_right h1.le, max_eq_right h0]
  exact lt_max_of_lt_right (lt_min h1 (div_lt_div_of_pos_right (by linarith) (hd k)))

/-- The knots `-1, p₀, …, p_{d-1}, 1`. -/
def withEnds {d : ℕ} (p : Fin d → ℝ) : Fin (d + 1 + 1) → ℝ :=
  Fin.cons (-1) (Fin.snoc p 1)

/-- An increasing family in `(-1, 1)` with the two ends added is increasing. -/
theorem strictMono_withEnds {d : ℕ} {p : Fin d → ℝ} (hp : StrictMono p)
    (hmem : ∀ j, p j ∈ Ioo (-1 : ℝ) 1) : StrictMono (withEnds p) := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  induction i using Fin.cases with
  | zero =>
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [withEnds, Fin.snoc]
    · have e : (0 : Fin (d + 1)) = (⟨0, hd⟩ : Fin d).castSucc := rfl
      simp only [withEnds, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
      rw [e, Fin.snoc_castSucc]
      exact (hmem _).1
  | succ i =>
    simp only [withEnds, ← Fin.succ_castSucc, Fin.cons_succ, Fin.snoc_castSucc]
    by_cases h : (i : ℕ) + 1 < d
    · have e : i.succ = (⟨i + 1, h⟩ : Fin d).castSucc := Fin.ext rfl
      rw [e, Fin.snoc_castSucc]
      exact hp (Nat.lt_succ_self (i : ℕ))
    · have e : i.succ = Fin.last d := Fin.ext (show (i : ℕ) + 1 = d by omega)
      rw [e, Fin.snoc_last]
      exact (hmem i).2

/-- An increasing family in `(-1, 1)` is carried onto another one by an increasing continuous
bijection of `[-1, 1]`, the piecewise linear one. -/
theorem interpolate_withEnds {d : ℕ} {p q : Fin d → ℝ} (hp : StrictMono p) (hq : StrictMono q)
    (hpm : ∀ j, p j ∈ Ioo (-1 : ℝ) 1) (hqm : ∀ j, q j ∈ Ioo (-1 : ℝ) 1) :
    interpolate (withEnds p) (withEnds q) (-1) = -1 ∧
      interpolate (withEnds p) (withEnds q) 1 = 1 ∧
      StrictMonoOn (interpolate (withEnds p) (withEnds q)) (Icc (-1) 1) ∧
      ∀ j, interpolate (withEnds p) (withEnds q) (p j) = q j := by
  have hP := strictMono_withEnds hp hpm
  have hQ := strictMono_withEnds hq hqm
  have h0 : ∀ r : Fin d → ℝ, withEnds r 0 = -1 := fun r => by simp [withEnds]
  have h1 : ∀ r : Fin d → ℝ, withEnds r (Fin.last (d + 1)) = 1 := fun r => by
    simp [withEnds, ← Fin.succ_last]
  have hj : ∀ (r : Fin d → ℝ) (j : Fin d), withEnds r j.castSucc.succ = r j := fun r j => by
    simp [withEnds]
  refine ⟨?_, ?_, ?_, fun j => ?_⟩
  · simpa [h0] using interpolate_apply (Q := withEnds q) hP 0
  · simpa [h1] using interpolate_apply (Q := withEnds q) hP (Fin.last (d + 1))
  · simpa [h0, h1] using strictMonoOn_interpolate hP hQ
  · simpa [hj] using interpolate_apply (Q := withEnds q) hP j.castSucc.succ

end Knots

namespace Complex

variable {f : ℝ → ℝ}

/-- The map that carries the vertical chord over `x` linearly onto the chord over `f x`. -/
noncomputable def chordMap (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ⟨f z.re, z.im * (√(1 - f z.re ^ 2) / √(1 - z.re ^ 2))⟩

/-- The square of the imaginary part of a point of the disc is at most `1 - x ^ 2`. -/
theorem im_sq_le {z : ℂ} (hz : ‖z‖ ≤ 1) : z.im ^ 2 ≤ 1 - z.re ^ 2 := by
  have h1 : normSq z ≤ 1 := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg z]
  rw [normSq_apply] at h1
  nlinarith

/-- The real part of a point of the disc lies in `[-1, 1]`. -/
theorem re_mem_Icc {z : ℂ} (hz : ‖z‖ ≤ 1) : z.re ∈ Icc (-1 : ℝ) 1 :=
  abs_le.1 ((abs_re_le_norm z).trans hz)

/-- The image of a point of the disc has imaginary part at most that of the new chord. -/
theorem abs_im_chordMap_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    |(chordMap f z).im| ≤ √(1 - f z.re ^ 2) := by
  show |z.im * (√(1 - f z.re ^ 2) / √(1 - z.re ^ 2))| ≤ _
  have h : |z.im| ≤ √(1 - z.re ^ 2) := Real.abs_le_sqrt (im_sq_le hz)
  rw [abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (1 - z.re ^ 2)) with h0 | h0
  · simp [← h0]
  · calc |z.im| * (√(1 - f z.re ^ 2) / √(1 - z.re ^ 2))
        ≤ √(1 - z.re ^ 2) * (√(1 - f z.re ^ 2) / √(1 - z.re ^ 2)) :=
          mul_le_mul_of_nonneg_right h (div_nonneg (Real.sqrt_nonneg _) h0.le)
      _ = √(1 - f z.re ^ 2) := mul_div_cancel₀ _ h0.ne'

/-- The map keeps the disc when `f` keeps `[-1, 1]`. -/
theorem norm_chordMap_le (hf : MapsTo f (Icc (-1) 1) (Icc (-1) 1)) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖chordMap f z‖ ≤ 1 := by
  have hx := hf (re_mem_Icc hz)
  have h := abs_im_chordMap_le (f := f) hz
  have h2 : (chordMap f z).im ^ 2 ≤ 1 - f z.re ^ 2 := by
    rw [← Real.sq_sqrt (show 0 ≤ 1 - f z.re ^ 2 by nlinarith [hx.1, hx.2]),
      ← sq_abs (chordMap f z).im]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [Complex.norm_def, Real.sqrt_le_one, normSq_apply]
  show f z.re * f z.re + (chordMap f z).im * (chordMap f z).im ≤ 1
  nlinarith

/-- The map is continuous on the disc. -/
theorem continuousOn_chordMap (hf : Continuous f) (h0 : f (-1) = -1) (h1 : f 1 = 1) :
    ContinuousOn (chordMap f) (closedBall 0 1) := by
  have hcast : (chordMap f : ℂ → ℂ) = fun z => (f z.re : ℂ) +
      ((z.im * (√(1 - f z.re ^ 2) / √(1 - z.re ^ 2)) : ℝ) : ℂ) * I := by
    funext z
    exact Complex.ext (by simp [chordMap]) (by simp [chordMap])
  rw [hcast]
  intro z₀ hz₀
  refine ((continuous_ofReal.comp (hf.comp continuous_re)).continuousWithinAt).add
    (ContinuousWithinAt.mul (continuous_ofReal.continuousAt.comp_continuousWithinAt ?_)
      continuousWithinAt_const)
  rcases eq_or_ne (√(1 - z₀.re ^ 2)) 0 with hz | hz
  · -- at the two ends of the diameter the chords shrink to points
    have hx : z₀.re = -1 ∨ z₀.re = 1 := by
      have hm := re_mem_Icc (mem_closedBall_zero_iff.1 hz₀)
      rw [Real.sqrt_eq_zero (by nlinarith [hm.1, hm.2])] at hz
      have h2 : (z₀.re - 1) * (z₀.re + 1) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    have hlim : √(1 - f z₀.re ^ 2) = 0 := by
      rcases hx with h | h <;> simp [h, h0, h1]
    have hval : z₀.im * (√(1 - f z₀.re ^ 2) / √(1 - z₀.re ^ 2)) = 0 := by simp [hlim]
    show Tendsto _ _ _
    dsimp only
    rw [hval]
    refine squeeze_zero_norm' ?_ (?_ : Tendsto (fun z : ℂ => √(1 - f z.re ^ 2)) _ (𝓝 0))
    · filter_upwards [self_mem_nhdsWithin] with z hz'
      exact (Real.norm_eq_abs _).trans_le (abs_im_chordMap_le (mem_closedBall_zero_iff.1 hz'))
    · have : ContinuousWithinAt (fun z : ℂ => √(1 - f z.re ^ 2)) (closedBall 0 1) z₀ :=
        (by fun_prop : Continuous fun z : ℂ => √(1 - f z.re ^ 2)).continuousWithinAt
      rwa [ContinuousWithinAt, hlim] at this
  · exact (continuous_im.continuousWithinAt).mul
      ((by fun_prop : Continuous fun z : ℂ => √(1 - f z.re ^ 2)).continuousWithinAt.div
        (by fun_prop : Continuous fun z : ℂ => √(1 - z.re ^ 2)).continuousWithinAt hz)

/-- A point of a chord with interior real part is recovered from its image. -/
theorem chordMap_injOn (hinj : InjOn f (Icc (-1) 1)) (h0 : f (-1) = -1) (h1 : f 1 = 1)
    (hf : MapsTo f (Icc (-1) 1) (Icc (-1) 1)) : InjOn (chordMap f) (closedBall 0 1) := by
  intro z hz w hw h
  rw [mem_closedBall_zero_iff] at hz hw
  have hre : z.re = w.re := hinj (re_mem_Icc hz) (re_mem_Icc hw) (congrArg Complex.re h)
  refine Complex.ext hre ?_
  rcases eq_or_ne (√(1 - z.re ^ 2)) 0 with h2 | h2
  · have hz2 : 1 - z.re ^ 2 ≤ 0 := Real.sqrt_eq_zero'.1 h2
    have hzi : z.im = 0 :=
      sq_eq_zero_iff.1 (le_antisymm (by linarith [im_sq_le hz]) (sq_nonneg _))
    have hwi : w.im = 0 :=
      sq_eq_zero_iff.1 (le_antisymm (by rw [hre] at hz2; linarith [im_sq_le hw]) (sq_nonneg _))
    rw [hzi, hwi]
  · have h3 : √(1 - f z.re ^ 2) ≠ 0 := by
      intro h4
      have hm := hf (re_mem_Icc hz)
      rw [Real.sqrt_eq_zero (by nlinarith [hm.1, hm.2])] at h4
      have h5 : (f z.re - 1) * (f z.re + 1) = 0 := by linarith
      rcases mul_eq_zero.1 h5 with h6 | h6
      · exact h2 (by
          simp [hinj (re_mem_Icc hz) (right_mem_Icc.2 (by norm_num))
            (by linarith [h1] : f z.re = f 1)])
      · exact h2 (by
          simp [hinj (re_mem_Icc hz) (left_mem_Icc.2 (by norm_num))
            (by linarith [h0] : f z.re = f (-1))])
    have him := congrArg Complex.im h
    simp only [chordMap, ← hre] at him
    exact mul_right_cancel₀ (div_ne_zero h3 h2) him

/-- The map is onto the disc when `f` is onto `[-1, 1]`. -/
theorem surjOn_chordMap (hf : SurjOn f (Icc (-1) 1) (Icc (-1) 1)) (h0 : f (-1) = -1)
    (h1 : f 1 = 1) : SurjOn (chordMap f) (closedBall 0 1) (closedBall 0 1) := by
  intro w hw
  rw [mem_closedBall_zero_iff] at hw
  obtain ⟨x, hx, hfx⟩ := hf (re_mem_Icc hw)
  have hw2 := im_sq_le hw
  have hb : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  refine ⟨⟨x, w.im * (√(1 - x ^ 2) / √(1 - w.re ^ 2))⟩, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, Complex.norm_def, Real.sqrt_le_one, normSq_apply]
    show x * x + w.im * (√(1 - x ^ 2) / √(1 - w.re ^ 2)) *
      (w.im * (√(1 - x ^ 2) / √(1 - w.re ^ 2))) ≤ 1
    rcases eq_or_lt_of_le ((sq_nonneg w.im).trans hw2) with h | h
    · simp [← h]
      nlinarith
    · have e : w.im * (√(1 - x ^ 2) / √(1 - w.re ^ 2)) *
          (w.im * (√(1 - x ^ 2) / √(1 - w.re ^ 2))) =
          w.im ^ 2 / (1 - w.re ^ 2) * (1 - x ^ 2) := by
        field_simp
        rw [Real.sq_sqrt hb, Real.sq_sqrt h.le]
      rw [e]
      nlinarith [(div_le_one h).2 hw2]
  · refine Complex.ext hfx ?_
    show w.im * (√(1 - x ^ 2) / √(1 - w.re ^ 2)) * (√(1 - f x ^ 2) / √(1 - x ^ 2)) = w.im
    rw [hfx]
    rcases eq_or_ne (√(1 - w.re ^ 2)) 0 with h | h
    · have : 1 - w.re ^ 2 ≤ 0 := Real.sqrt_eq_zero'.1 h
      rw [sq_eq_zero_iff.1 (le_antisymm (by linarith : w.im ^ 2 ≤ 0) (sq_nonneg _))]
      simp
    · have h2 : √(1 - x ^ 2) ≠ 0 := by
        intro h3
        have h4 : x ^ 2 = 1 := le_antisymm (by linarith) (by linarith [Real.sqrt_eq_zero'.1 h3])
        rcases sq_eq_one_iff.1 h4 with h5 | h5 <;> subst h5 <;>
          simp [← hfx, h0, h1] at h
      field_simp

variable (hf : Continuous f) (h0 : f (-1) = -1) (h1 : f 1 = 1)
  (hmono : StrictMonoOn f (Icc (-1) 1))

include h0 h1 hmono in
/-- An increasing function fixing `-1` and `1` keeps `[-1, 1]`. -/
theorem mapsTo_Icc_of_strictMonoOn : MapsTo f (Icc (-1) 1) (Icc (-1) 1) := fun x hx =>
  ⟨h0 ▸ hmono.monotoneOn (left_mem_Icc.2 (by norm_num)) hx hx.1,
    h1 ▸ hmono.monotoneOn hx (right_mem_Icc.2 (by norm_num)) hx.2⟩

/-- The homeomorphism of the disc that rescales vertical chords over an increasing continuous
bijection of `[-1, 1]`. -/
noncomputable def chordHomeomorph : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
  have hm : MapsTo (chordMap f) (closedBall 0 1) (closedBall 0 1) := fun z hz =>
    mem_closedBall_zero_iff.2
      (norm_chordMap_le (mapsTo_Icc_of_strictMonoOn h0 h1 hmono) (mem_closedBall_zero_iff.1 hz))
  have hs : SurjOn f (Icc (-1) 1) (Icc (-1) 1) := by
    have := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hf.continuousOn
    rwa [h0, h1] at this
  Continuous.homeoOfEquivCompactToT2 (f := Set.BijOn.equiv (chordMap f)
    ⟨hm, chordMap_injOn hmono.injOn h0 h1 (mapsTo_Icc_of_strictMonoOn h0 h1 hmono),
      surjOn_chordMap hs h0 h1⟩)
    (ContinuousOn.mapsToRestrict (continuousOn_chordMap hf h0 h1) hm)

/-- The values of the homeomorphism. -/
@[simp]
theorem coe_chordHomeomorph (z : closedBall (0 : ℂ) 1) :
    (chordHomeomorph hf h0 h1 hmono z : ℂ) = chordMap f z :=
  rfl

include h0 h1 hmono in
/-- Off the two ends of the diameter the imaginary part keeps its sign. -/
theorem im_chordMap_eq_mul {z : ℂ} (hx : z.re ∈ Ioo (-1 : ℝ) 1) :
    ∃ r : ℝ, 0 < r ∧ (chordMap f z).im = r * z.im := by
  have hl := hmono (left_mem_Icc.2 (by norm_num)) ⟨hx.1.le, hx.2.le⟩ hx.1
  have hr := hmono ⟨hx.1.le, hx.2.le⟩ (right_mem_Icc.2 (by norm_num)) hx.2
  rw [h0] at hl
  rw [h1] at hr
  exact ⟨_, div_pos (Real.sqrt_pos.2 (by nlinarith)) (Real.sqrt_pos.2 (by nlinarith [hx.1, hx.2])),
    mul_comm _ _⟩

include h0 h1 hmono in
/-- A point of the boundary circle goes to the boundary circle. -/
theorem norm_chordMap_eq_one {z : ℂ} (hz : ‖z‖ = 1) : ‖chordMap f z‖ = 1 := by
  have hm := mapsTo_Icc_of_strictMonoOn h0 h1 hmono (re_mem_Icc hz.le)
  have hb : 0 ≤ 1 - f z.re ^ 2 := by nlinarith [hm.1, hm.2]
  have hn : z.im * z.im = 1 - z.re ^ 2 := by
    have h : normSq z = 1 := by rw [← Complex.sq_norm, hz, one_pow]
    rw [normSq_apply] at h
    linarith [sq z.re]
  rw [Complex.norm_def, Real.sqrt_eq_one, normSq_apply]
  show f z.re * f z.re + z.im * (√(1 - f z.re ^ 2) / √(1 - z.re ^ 2)) *
    (z.im * (√(1 - f z.re ^ 2) / √(1 - z.re ^ 2))) = 1
  rcases eq_or_ne (1 - z.re ^ 2) 0 with h | h
  · have hi : z.im = 0 := mul_self_eq_zero.1 (hn.trans h)
    rcases sq_eq_one_iff.1 (by linarith : z.re ^ 2 = 1) with h5 | h5 <;>
      simp [h5, h0, h1, hi]
  · have hp : 0 ≤ 1 - z.re ^ 2 := hn ▸ mul_self_nonneg _
    have hne : √(1 - z.re ^ 2) ≠ 0 := (Real.sqrt_ne_zero hp).2 h
    field_simp
    rw [Real.sq_sqrt hb, Real.sq_sqrt hp]
    linear_combination (1 - f z.re ^ 2) * hn

end Complex

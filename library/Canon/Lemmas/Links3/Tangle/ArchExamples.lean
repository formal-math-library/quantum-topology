/-
An arch with a closed curve beside it, and an arch whose projection has a cusp.
-/
import Canon.Lemmas.Links3.Tangle.PlanarArcs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Two arches

Two tangles between two points of the bottom line, for tests: an arch with a closed curve beside it,
and an arch whose projection to the plane has a cusp.

## Main definitions

* `Published3.ArchExamples.withCircle`, `Published3.ArchExamples.cusped`: the two tangles.
-/

namespace Published3.ArchExamples

open Set Real
open scoped ContDiff

/-- A circle of radius `1 / 4` in the plane `y = 0`. -/
noncomputable def ring (t : ℝ) : ℝ × ℝ × ℝ :=
  (3 + cos (2 * π * t) / 4, 0, 1 / 2 + sin (2 * π * t) / 4)

theorem deriv_ring (t : ℝ) :
    deriv ring t = (-sin (2 * π * t) * (2 * π) / 4, 0, cos (2 * π * t) * (2 * π) / 4) := by
  have h : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  exact ((h.cos.div_const 4).const_add 3 |>.prodMk
    ((hasDerivAt_const t (0 : ℝ)).prodMk ((h.sin.div_const 4).const_add (1 / 2)))).deriv

theorem deriv_ring_ne_zero (t : ℝ) : (deriv ring t).1 ≠ 0 ∨ (deriv ring t).2.2 ≠ 0 := by
  rw [deriv_ring]
  by_contra! h
  obtain ⟨h1, h2⟩ := h
  have h3 : sin (2 * π * t) = 0 := by
    simpa [pi_ne_zero] using h1
  have h4 : cos (2 * π * t) = 0 := by
    simpa [pi_ne_zero] using h2
  simpa [h3, h4] using sin_sq_add_cos_sq (2 * π * t)

theorem ring_mem (t : ℝ) : 11 / 4 ≤ (ring t).1 ∧ (ring t).1 ≤ 13 / 4 ∧
    1 / 4 ≤ (ring t).2.2 ∧ (ring t).2.2 ≤ 3 / 4 := by
  simp only [ring]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    linarith [neg_one_le_cos (2 * π * t), cos_le_one (2 * π * t), neg_one_le_sin (2 * π * t),
      sin_le_one (2 * π * t)]

theorem ring_injOn : InjOn ring (Ico 0 1) := by
  intro t ht t' ht' h
  have h1 : cos (2 * π * t) = cos (2 * π * t') := by
    have := congrArg Prod.fst h
    simp only [ring] at this
    linarith
  have h2 : sin (2 * π * t) = sin (2 * π * t') := by
    have := congrArg (fun p => p.2.2) h
    simp only [ring] at this
    linarith
  have h3 : ((2 * π * t : ℝ) : Real.Angle) = ((2 * π * t' : ℝ) : Real.Angle) :=
    Real.Angle.cos_sin_inj h1 h2
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h3
  have h4 : t - t' = n := by
    have : 2 * π * (t - t') = 2 * π * n := by linarith
    exact mul_left_cancel₀ (by positivity) this
  have h5 : (n : ℝ) < 1 := by linarith [ht.2, ht'.1]
  have h6 : (-1 : ℝ) < n := by linarith [ht.1, ht'.2]
  have h7 : n = 0 := by
    have h8 : n < 1 := by exact_mod_cast h5
    have h9 : -1 < n := by exact_mod_cast h6
    omega
  rw [h7] at h4
  simpa [sub_eq_zero] using h4

/-- The tangle of an arch in the plane `y = 0` and a circle beside it. -/
noncomputable def archAndRing : TangleB 1 1 where
  width := 4
  height := 1
  width_pos := by norm_num
  height_pos := one_pos
  arc _ t := (1 + t, 0, t * (1 - t))
  circle _ := ring
  arc_contDiff _ := (contDiff_const.add contDiff_id).prodMk (contDiff_const.prodMk
    (contDiff_id.mul (contDiff_const.sub contDiff_id)))
  circle_contDiff _ := by
    unfold ring
    fun_prop
  circle_periodic _ t := by
    have h : 2 * π * (t + 1) = 2 * π * t + 2 * π := by ring
    simp only [ring, h, cos_add_two_pi, sin_add_two_pi]
  arc_deriv_ne_zero _ t _ h := by
    have h1 : HasDerivAt (fun t : ℝ => ((1 + t, 0, t * (1 - t)) : ℝ × ℝ × ℝ))
        (1, 0, 1 * (1 - t) + t * (-1)) t :=
      ((hasDerivAt_id t).const_add 1).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk
        ((hasDerivAt_id' t).fun_mul ((hasDerivAt_id' t).const_sub 1)))
    rw [h1.deriv] at h
    exact one_ne_zero (congrArg Prod.fst h)
  circle_deriv_ne_zero _ t h := by
    rcases deriv_ring_ne_zero t with h1 | h1 <;> exact h1 (by rw [h]; rfl)
  arc_injective i i' t _ t' _ h := ⟨Subsingleton.elim _ _, add_left_cancel (congrArg Prod.fst h)⟩
  circle_injective j j' t ht t' ht' h := ⟨Subsingleton.elim _ _, ring_injOn ht ht' h⟩
  arc_ne_circle _ _ t ht t' h := by
    have h1 : 1 + t = (ring t').1 := congrArg Prod.fst h
    linarith [ht.2, (ring_mem t').1]
  arc_mem_openBox _ t ht := by
    obtain ⟨h0, h1⟩ := ht
    exact ⟨show 0 < 1 + t by linarith, show 1 + t < 4 by linarith, show (-1 : ℝ) < 0 by norm_num,
      show (0 : ℝ) < 1 by norm_num, mul_pos h0 (sub_pos.2 h1), show t * (1 - t) < 1 by nlinarith⟩
  circle_mem_openBox _ t := by
    obtain ⟨h1, h2, h3, h4⟩ := ring_mem t
    exact ⟨by linarith, by linarith, show (-1 : ℝ) < 0 by norm_num,
      show (0 : ℝ) < 1 by norm_num, by linarith, by linarith⟩
  arc_zero_mem _ := by simp [TangleB.endLines]
  arc_one_mem _ := by
    simp [TangleB.endLines]
    norm_num

/-- The set of the end points of an arc between the places `1` and `2` of the bottom line. -/
theorem range_endPoint {c : ℕ} (T : TangleB 1 c) (h0 : T.arc 0 0 = (1, 0, 0))
    (h1 : T.arc 0 1 = (2, 0, 0)) : range T.endPoint =
      (fun k : ℕ => ((k : ℝ), (0 : ℝ), (0 : ℝ))) '' Icc 1 2 ∪
        (fun k : ℕ => ((k : ℝ), (0 : ℝ), (1 : ℝ))) '' Icc 1 0 := by
  have h0' : T.endPoint (0, false) = (((1 : ℕ) : ℝ), 0, 0) := by
    simpa [TangleB.endPoint] using h0
  have h1' : T.endPoint (0, true) = (((2 : ℕ) : ℝ), 0, 0) := by
    simpa [TangleB.endPoint] using h1
  apply Subset.antisymm
  · rintro _ ⟨⟨i, b⟩, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rcases b with _ | _
    exacts [.inl ⟨1, ⟨le_rfl, by omega⟩, h0'.symm⟩, .inl ⟨2, ⟨by omega, le_rfl⟩, h1'.symm⟩]
  · rintro _ (⟨j, ⟨hj1, hj2⟩, rfl⟩ | ⟨j, ⟨hj1, hj2⟩, rfl⟩)
    · interval_cases j
      exacts [⟨_, h0'⟩, ⟨_, h1'⟩]
    · omega

/-- An arch between the places `1` and `2` of the bottom line with a circle beside it. -/
noncomputable def withCircle : OrientedTangle 2 0 :=
  ⟨1, 1, archAndRing, rfl, range_endPoint _ (by simp [archAndRing])
    (by simp [archAndRing]; norm_num)⟩

/-- An arch between the places `1` and `2` of the bottom line that comes to the front at its top. -/
noncomputable def cuspedCurve (t : ℝ) : ℝ × ℝ × ℝ :=
  (3 / 2 + 4 * (t - 1 / 2) ^ 3, (t - 1 / 2) * (t * (1 - t)), t * (1 - t))

theorem deriv_cuspedCurve (t : ℝ) : deriv cuspedCurve t =
    (12 * (t - 1 / 2) ^ 2, t * (1 - t) + (t - 1 / 2) * (1 - 2 * t), 1 - 2 * t) := by
  have h : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 - 2 * t) t :=
    ((hasDerivAt_id' t).fun_mul ((hasDerivAt_id' t).const_sub 1)).congr_deriv (by ring)
  have h' : HasDerivAt (fun t : ℝ => t - 1 / 2) 1 t := (hasDerivAt_id' t).sub_const _
  refine HasDerivAt.deriv (HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ h))
  · exact (((h'.fun_pow 3).const_mul 4).const_add (3 / 2)).congr_deriv (by push_cast; ring)
  · exact (h'.fun_mul h).congr_deriv (by ring)

theorem cuspedCurve_injective : Function.Injective fun t => (cuspedCurve t).1 := by
  intro t t' h
  have h1 : (t - 1 / 2) ^ 3 = (t' - 1 / 2) ^ 3 := by
    simp only [cuspedCurve] at h
    linarith
  have h2 := (Odd.strictMono_pow (R := ℝ) (n := 3) (by decide)).injective h1
  linarith

/-- The tangle of the arch that comes to the front. -/
noncomputable def cuspedArch : TangleB 1 0 where
  width := 4
  height := 1
  width_pos := by norm_num
  height_pos := one_pos
  arc _ := cuspedCurve
  circle j := j.elim0
  arc_contDiff _ := by
    unfold cuspedCurve
    fun_prop
  circle_contDiff j := j.elim0
  circle_periodic j := j.elim0
  arc_deriv_ne_zero _ t _ h := by
    rw [deriv_cuspedCurve] at h
    have h1 : 1 - 2 * t = 0 := congrArg (fun p => p.2.2) h
    have h2 : t * (1 - t) + (t - 1 / 2) * (1 - 2 * t) = 0 := congrArg (fun p => p.2.1) h
    obtain rfl : t = 1 / 2 := by linarith
    norm_num at h2
  circle_deriv_ne_zero j := j.elim0
  arc_injective i i' t _ t' _ h :=
    ⟨Subsingleton.elim _ _, cuspedCurve_injective (congrArg Prod.fst h)⟩
  circle_injective j := j.elim0
  arc_ne_circle _ j := j.elim0
  arc_mem_openBox _ t ht := by
    obtain ⟨h0, h1⟩ := ht
    have h2 : 0 < t * (1 - t) := mul_pos h0 (sub_pos.2 h1)
    have h3 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * t - 1)]
    have h4 : (t - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
    refine ⟨?_, ?_, ?_, ?_, h2, show t * (1 - t) < 1 by linarith⟩
    · change 0 < 3 / 2 + 4 * (t - 1 / 2) ^ 3
      nlinarith [mul_nonneg h0.le (sq_nonneg (t - 1 / 2))]
    · change 3 / 2 + 4 * (t - 1 / 2) ^ 3 < 4
      nlinarith [mul_nonneg (sub_nonneg.2 h1.le) (sq_nonneg (t - 1 / 2))]
    · change -1 < (t - 1 / 2) * (t * (1 - t))
      nlinarith
    · change (t - 1 / 2) * (t * (1 - t)) < 1
      nlinarith
  circle_mem_openBox j := j.elim0
  arc_zero_mem _ := by
    simp [TangleB.endLines, cuspedCurve]
    norm_num
  arc_one_mem _ := by
    simp [TangleB.endLines, cuspedCurve]
    norm_num

/-- An arch between the places `1` and `2` of the bottom line whose projection has a cusp. -/
noncomputable def cusped : OrientedTangle 2 0 :=
  ⟨1, 0, cuspedArch, rfl, range_endPoint _ (by simp [cuspedArch, cuspedCurve]; norm_num)
    (by simp [cuspedArch, cuspedCurve]; norm_num)⟩

end Published3.ArchExamples

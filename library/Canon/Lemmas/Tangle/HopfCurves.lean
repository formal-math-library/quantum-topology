/-
Two explicit pairs of round circles in the box `(0, 3) × (-1, 1) × (0, 2)`: the two circles of a
Hopf link, and two circles lying side by side.  Nothing here depends on the definition of a
tangle, so the file can be used to build examples over any variant of that definition.
-/
import Canon.Lemmas.Tangle.Curves
import Canon.Lemmas.Tangle.HelixCurves

open Set
open scoped ContDiff

namespace TangleB

/-! ### The two circles of a Hopf link -/

/-- The two circles of a Hopf link in the box of width `3` and height `2`: the horizontal circle
of radius `1/2` around `(1, 0, 1)`, and the circle of radius `1/2` around `(3/2, 0, 1)` in the
plane `y = 0`, which passes through the centre of the first. -/
noncomputable def hopfCircle : Fin 2 → ℝ → ℝ × ℝ × ℝ :=
  ![ringCurve 1 (1 / 2) 1, Curve.circle (3 / 2) 1 (1 / 2)]

/-- The first circle of the Hopf link in the box is horizontal. -/
theorem hopfCircle_zero : hopfCircle 0 = ringCurve 1 (1 / 2) 1 := rfl

/-- The second circle of the Hopf link in the box lies in the plane `y = 0`. -/
theorem hopfCircle_one : hopfCircle 1 = Curve.circle (3 / 2) 1 (1 / 2) := rfl

/-- The circles of the Hopf link in the box are smooth. -/
theorem contDiff_hopfCircle (j : Fin 2) : ContDiff ℝ ∞ (hopfCircle j) := by
  revert j
  exact Fin.forall_fin_two.2 ⟨ringCurve_contDiff _ _ _, Curve.contDiff_circle _ _ _⟩

/-- The circles of the Hopf link in the box have period `1`. -/
theorem hopfCircle_periodic (j : Fin 2) : Function.Periodic (hopfCircle j) 1 := by
  revert j
  exact Fin.forall_fin_two.2 ⟨ringCurve_periodic _ _ _, Curve.circle_periodic _ _ _⟩

/-- The circles of the Hopf link in the box are nowhere stationary. -/
theorem deriv_hopfCircle_ne_zero (j : Fin 2) (t : ℝ) : deriv (hopfCircle j) t ≠ 0 := by
  revert j
  exact Fin.forall_fin_two.2 ⟨deriv_ringCurve_ne_zero _ _ t (by norm_num),
    Curve.deriv_circle_ne_zero _ _ (by norm_num) t⟩

/-- The two circles of the Hopf link in the box do not meet. -/
theorem hopfCircle_zero_ne_one (s t : ℝ) : hopfCircle 0 s ≠ hopfCircle 1 t := by
  intro e
  rw [hopfCircle_zero, hopfCircle_one] at e
  have e1 : 1 + 1 / 2 * Real.cos (2 * Real.pi * s) = 3 / 2 + 1 / 2 * Real.cos (2 * Real.pi * t) :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.1) e
  have e2 : 1 / 2 * Real.sin (2 * Real.pi * s) = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
  have e3 : (1 : ℝ) = 1 + 1 / 2 * Real.sin (2 * Real.pi * t) :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
  have hs := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  have ht := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  have hs0 : Real.sin (2 * Real.pi * s) = 0 := by linarith
  have ht0 : Real.sin (2 * Real.pi * t) = 0 := by linarith
  rw [hs0] at hs
  rw [ht0] at ht
  have hc : Real.cos (2 * Real.pi * s) = 1 + Real.cos (2 * Real.pi * t) := by linarith
  rw [hc] at hs
  nlinarith

/-- Together the two circles of the Hopf link in the box are injective on a period. -/
theorem hopfCircle_injective : ∀ j j', ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1,
    hopfCircle j t = hopfCircle j' t' → j = j' ∧ t = t' :=
  Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2
      ⟨fun _ ht _ ht' e => ⟨rfl, ringCurve_injOn _ _ (by norm_num) ht ht' e⟩,
        fun t _ t' _ e => absurd e (hopfCircle_zero_ne_one t t')⟩,
    Fin.forall_fin_two.2
      ⟨fun t _ t' _ e => absurd e.symm (hopfCircle_zero_ne_one t' t),
        fun _ ht _ ht' e => ⟨rfl, Curve.circle_injOn _ _ (by norm_num) ht ht' e⟩⟩⟩

/-- The circles of the Hopf link lie in the open box `(0, 3) × (-1, 1) × (0, 2)`. -/
theorem hopfCircle_mem_box (j : Fin 2) (t : ℝ) :
    0 < (hopfCircle j t).1 ∧ (hopfCircle j t).1 < 3 ∧ -1 < (hopfCircle j t).2.1 ∧
      (hopfCircle j t).2.1 < 1 ∧ 0 < (hopfCircle j t).2.2 ∧ (hopfCircle j t).2.2 < 2 := by
  revert j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · exact ringCurve_mem_box t (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])
      (by norm_num [abs_of_pos]) (by norm_num) (by norm_num)
  · have hx := Curve.circle_fst_mem_Icc (3 / 2) 1 (1 / 2) t
    have hz := Curve.circle_snd_snd_mem_Icc (3 / 2) 1 (1 / 2) t
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hx hz
    rw [hopfCircle_one, Curve.circle_snd_fst]
    exact ⟨by linarith [hx.1], by linarith [hx.2], by norm_num, by norm_num, by linarith [hz.1],
      by linarith [hz.2]⟩

/-! ### Two circles side by side -/

/-- Two horizontal circles of radius `1/4` at height `1`, around `(1, 0, 1)` and around
`(2, 0, 1)`. -/
noncomputable def splitCircle : Fin 2 → ℝ → ℝ × ℝ × ℝ :=
  ![ringCurve 1 (1 / 4) 1, ringCurve 2 (1 / 4) 1]

/-- The first of the two circles lying side by side. -/
theorem splitCircle_zero : splitCircle 0 = ringCurve 1 (1 / 4) 1 := rfl

/-- The second of the two circles lying side by side. -/
theorem splitCircle_one : splitCircle 1 = ringCurve 2 (1 / 4) 1 := rfl

/-- The two circles lying side by side stay at height `1`. -/
theorem splitCircle_snd_snd (j : Fin 2) (t : ℝ) : (splitCircle j t).2.2 = 1 := by
  revert j
  exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩

/-- The two circles lying side by side are smooth. -/
theorem contDiff_splitCircle (j : Fin 2) : ContDiff ℝ ∞ (splitCircle j) := by
  revert j
  exact Fin.forall_fin_two.2 ⟨ringCurve_contDiff _ _ _, ringCurve_contDiff _ _ _⟩

/-- The two circles lying side by side have period `1`. -/
theorem splitCircle_periodic (j : Fin 2) : Function.Periodic (splitCircle j) 1 := by
  revert j
  exact Fin.forall_fin_two.2 ⟨ringCurve_periodic _ _ _, ringCurve_periodic _ _ _⟩

/-- The two circles lying side by side are nowhere stationary. -/
theorem deriv_splitCircle_ne_zero (j : Fin 2) (t : ℝ) : deriv (splitCircle j) t ≠ 0 := by
  revert j
  exact Fin.forall_fin_two.2 ⟨deriv_ringCurve_ne_zero _ _ t (by norm_num),
    deriv_ringCurve_ne_zero _ _ t (by norm_num)⟩

/-- The two circles lying side by side do not meet. -/
theorem splitCircle_zero_ne_one (s t : ℝ) : splitCircle 0 s ≠ splitCircle 1 t := by
  intro e
  rw [splitCircle_zero, splitCircle_one] at e
  have e1 : 1 + 1 / 4 * Real.cos (2 * Real.pi * s) = 2 + 1 / 4 * Real.cos (2 * Real.pi * t) :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.1) e
  linarith [Real.cos_le_one (2 * Real.pi * s), Real.neg_one_le_cos (2 * Real.pi * t)]

/-- Together the two circles lying side by side are injective on a period. -/
theorem splitCircle_injective : ∀ j j', ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1,
    splitCircle j t = splitCircle j' t' → j = j' ∧ t = t' :=
  Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2
      ⟨fun _ ht _ ht' e => ⟨rfl, ringCurve_injOn _ _ (by norm_num) ht ht' e⟩,
        fun t _ t' _ e => absurd e (splitCircle_zero_ne_one t t')⟩,
    Fin.forall_fin_two.2
      ⟨fun t _ t' _ e => absurd e.symm (splitCircle_zero_ne_one t' t),
        fun _ ht _ ht' e => ⟨rfl, ringCurve_injOn _ _ (by norm_num) ht ht' e⟩⟩⟩

/-- The two circles lying side by side are in the open box `(0, 3) × (-1, 1) × (0, 2)`. -/
theorem splitCircle_mem_box (j : Fin 2) (t : ℝ) :
    0 < (splitCircle j t).1 ∧ (splitCircle j t).1 < 3 ∧ -1 < (splitCircle j t).2.1 ∧
      (splitCircle j t).2.1 < 1 ∧ 0 < (splitCircle j t).2.2 ∧ (splitCircle j t).2.2 < 2 := by
  revert j
  exact Fin.forall_fin_two.2 ⟨ringCurve_mem_box t (by norm_num [abs_of_pos])
      (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos]) (by norm_num) (by norm_num),
    ringCurve_mem_box t (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])
      (by norm_num [abs_of_pos]) (by norm_num) (by norm_num)⟩

end TangleB

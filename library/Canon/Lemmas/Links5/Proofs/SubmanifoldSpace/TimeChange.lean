import Canon.Lemmas.Links5.Proofs.SubmanifoldSpace.LoopCoordinate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Between the two coordinates of loops

The change of the times of a loop that turns one of the two coordinates into the other is joined
to the identity by changes of the times.

## Main definitions

* `Links5.SubmanifoldSpace.mixTime`, `Links5.SubmanifoldSpace.unmixTime`: the changes of the time.
* `Links5.SubmanifoldSpace.mixPosition`: the positions between the two coordinates.
-/

open Set CobordismProgram.Stages Published5
open scoped unitInterval

noncomputable section

namespace Links5.SubmanifoldSpace

/-- The times between `loopTime.symm t`, at parameter `0`, and `t`, at parameter `1`. -/
def mixTime : C(I × I, I) where
  toFun p := ⟨(1 - (p.1 : ℝ)) * loopTime.symm p.2 + p.1 * p.2, convex_Icc (0 : ℝ) 1
    (loopTime.symm p.2).2 p.2.2 (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel 1 _)⟩
  continuous_toFun := by
    have h := loopTime.symm.continuous
    fun_prop

/-- At parameter `0` the time is changed by the inverse of the first change. -/
theorem mixTime_zero_left (t : I) : mixTime (0, t) = loopTime.symm t :=
  Subtype.ext (by simp [mixTime])

/-- At parameter `1` the time is unchanged. -/
theorem mixTime_one_left (t : I) : mixTime (1, t) = t :=
  Subtype.ext (by simp [mixTime])

/-- The time `0` is kept. -/
theorem mixTime_zero_right (u : I) : mixTime (u, 0) = 0 :=
  Subtype.ext (by simp [mixTime, show loopTime.symm 0 = 0 from map_bot loopTime.symm])

/-- The time `1` is kept. -/
theorem mixTime_one_right (u : I) : mixTime (u, 1) = 1 :=
  Subtype.ext (by simp [mixTime, show loopTime.symm 1 = 1 from map_top loopTime.symm])

/-- Each change of time is strictly increasing. -/
theorem strictMono_mixTime (u : I) : StrictMono fun t => mixTime (u, t) := by
  intro s t hst
  have h1 : (loopTime.symm s : ℝ) < loopTime.symm t := loopTime.symm.strictMono hst
  have h2 : (s : ℝ) < t := hst
  change (1 - (u : ℝ)) * loopTime.symm s + u * s < (1 - (u : ℝ)) * loopTime.symm t + u * t
  rcases u.2.2.eq_or_lt with h | h
  · rw [h]
    linarith
  · have h3 := mul_lt_mul_of_pos_left h1 (sub_pos.2 h)
    have h4 := mul_le_mul_of_nonneg_left h2.le u.2.1
    linarith

/-- The changes of time form a bijection of the square. -/
theorem bijective_mixTime : Function.Bijective fun p : I × I => (p.1, mixTime p) := by
  refine ⟨fun p p' h => ?_, fun p => ?_⟩
  · obtain ⟨u, s⟩ := p
    obtain ⟨u', s'⟩ := p'
    obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
    exact congrArg (Prod.mk u) ((strictMono_mixTime u).injective h)
  · obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge
      (mixTime.continuous.comp (Continuous.prodMk_right p.1))
      ⟨0, (mixTime_zero_right p.1).trans_le p.2.2.1⟩ ⟨1, p.2.2.2.trans (mixTime_one_right p.1).ge⟩
    exact ⟨(p.1, t), Prod.ext rfl ht⟩

/-- The inverse changes of the time. -/
def unmixTime : C(I × I, I) :=
  ⟨fun p => ((Equiv.ofBijective _ bijective_mixTime).symm p).2, continuous_snd.comp
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bijective_mixTime)
      (continuous_fst.prodMk mixTime.continuous)).symm.continuous⟩

/-- Changing the time back and forth. -/
theorem mixTime_unmixTime (u t : I) : mixTime (u, unmixTime (u, t)) = t := by
  have h := (Equiv.ofBijective _ bijective_mixTime).apply_symm_apply (u, t)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  change ((Equiv.ofBijective _ bijective_mixTime).symm (u, t)).1 = u at h1
  refine Eq.trans ?_ h2
  exact congrArg mixTime (Prod.ext h1.symm rfl)

/-- The change back is determined by the change. -/
theorem unmixTime_eq {u s t : I} (h : mixTime (u, s) = t) : unmixTime (u, t) = s :=
  (strictMono_mixTime u).injective ((mixTime_unmixTime u t).trans h.symm)

/-- The position at a time between the two coordinates. -/
def mixPosition (u : I) (c : ℝ) : ℝ :=
  speed (mixTime (u, unitInterval.sigmoid c))

/-- The times inside the interval stay inside. -/
theorem mixTime_mem_Ioo {u t : I} (ht : (t : ℝ) ∈ Ioo 0 1) : (mixTime (u, t) : ℝ) ∈ Ioo 0 1 := by
  have h0 := strictMono_mixTime u (show (0 : I) < t from ht.1)
  have h1 := strictMono_mixTime u (show t < (1 : I) from ht.2)
  simp only [mixTime_zero_right, mixTime_one_right] at h0 h1
  exact ⟨h0, h1⟩

/-- A value of the sigmoid function is inside the unit interval. -/
theorem sigmoid_mem_Ioo (c : ℝ) : (unitInterval.sigmoid c : ℝ) ∈ Ioo 0 1 :=
  ⟨unitInterval.sigmoid_pos c, unitInterval.sigmoid_lt_one c⟩

/-- The mixed position depends continuously on the parameter and the coordinate. -/
theorem continuous_mixPosition : Continuous fun p : I × ℝ => mixPosition p.1 p.2 :=
  continuousOn_speed.comp_continuous (continuous_subtype_val.comp (mixTime.continuous.comp
    (continuous_fst.prodMk (unitInterval.continuous_sigmoid.comp continuous_snd))))
    fun p => mixTime_mem_Ioo (sigmoid_mem_Ioo p.2)

/-- The time that is changed to the sigmoid value of `c` has the coordinate `c`. -/
theorem speed_loopTime_symm (c : ℝ) : speed (loopTime.symm (unitInterval.sigmoid c)) = c := by
  have h : ((loopTime.symm (unitInterval.sigmoid c) : I) : ℝ) ∈ Ioo 0 1 := by
    rw [← mixTime_zero_left]
    exact mixTime_mem_Ioo (sigmoid_mem_Ioo c)
  refine unitInterval.sigmoid_strictMono.injective ?_
  exact (if_pos h).symm.trans (loopTime.apply_symm_apply _)

/-- At parameter `0` the position is the coordinate. -/
theorem mixPosition_zero (c : ℝ) : mixPosition 0 c = c := by
  rw [mixPosition, mixTime_zero_left, speed_loopTime_symm]

/-- At parameter `1` the position is twice the hyperbolic sine of the coordinate. -/
theorem mixPosition_one (c : ℝ) : mixPosition 1 c = 2 * Real.sinh c := by
  have h : (unitInterval.sigmoid c : ℝ) = (1 + Real.exp (-c))⁻¹ := Real.sigmoid_def c
  have h0 : Real.exp c * Real.exp (-c) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h1 := Real.exp_pos (-c)
  have h2 : 1 - (unitInterval.sigmoid c : ℝ) = (1 + Real.exp c)⁻¹ := by
    have h3 := Real.exp_pos c
    rw [h]
    field_simp
    linear_combination h0
  rw [mixPosition, mixTime_one_left, speed_eq (sigmoid_mem_Ioo c), h2, h, inv_inv, inv_inv,
    Real.sinh_eq]
  ring

/-- The mixed position is between the two positions. -/
theorem mixPosition_mem_uIcc (u : I) (c : ℝ) : mixPosition u c ∈ uIcc c (2 * Real.sinh c) := by
  have h0 : ((loopTime.symm (unitInterval.sigmoid c) : I) : ℝ) ∈ Ioo 0 1 := by
    rw [← mixTime_zero_left]
    exact mixTime_mem_Ioo (sigmoid_mem_Ioo c)
  have h1 : uIcc ((loopTime.symm (unitInterval.sigmoid c) : I) : ℝ) (unitInterval.sigmoid c) ⊆
      Ioo 0 1 := ordConnected_Ioo.uIcc_subset h0 (sigmoid_mem_Ioo c)
  have h2 := (strictMonoOn_speed.monotoneOn.mono h1).mapsTo_uIcc
  rw [speed_loopTime_symm] at h2
  rw [← mixPosition_one, mixPosition, mixPosition, mixTime_one_left]
  refine h2 ?_
  rw [← segment_eq_uIcc]
  exact ⟨1 - u, u, sub_nonneg.2 u.2.2, u.2.1, sub_add_cancel 1 _, rfl⟩

/-- The mixed position is on the same side of `0` as the coordinate and at least as far out. -/
theorem mul_le_mul_mixPosition {a c : ℝ} (h : 0 ≤ a * c) (u : I) : a * c ≤ a * mixPosition u c := by
  have hu := mem_uIcc.1 (mixPosition_mem_uIcc u c)
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have h1 : Real.sinh c ≤ c := Real.sinh_le_self_iff.2 hc.le
    exact mul_le_mul_of_nonpos_left (by rcases hu with hu | hu <;> linarith) (by nlinarith)
  · have h1 : mixPosition u 0 = 0 := by simpa using mixPosition_mem_uIcc u 0
    rw [h1]
  · have h1 : c ≤ Real.sinh c := Real.self_le_sinh_iff.2 hc.le
    exact mul_le_mul_of_nonneg_left (by rcases hu with hu | hu <;> linarith) (by nlinarith)

end Links5.SubmanifoldSpace

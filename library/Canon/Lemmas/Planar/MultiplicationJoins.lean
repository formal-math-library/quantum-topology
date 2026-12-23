import Canon.Lemmas.Planar.MultiplicationTangle
import Canon.Lemmas.Planar.MarkOrder

/-!
# Which marks the middle string of the multiplication tangle joins

The middle string of the multiplication `1`-tangle runs from the mark `0` of the lower disc to
the mark `1` of the upper one, and the mark `1` of the lower disc is joined to the outer disc.
-/

open Set Complex Metric PlanarCurve
open scoped Real

namespace PlanarAlgebra.MulPicture

/-- The chart of a disc sends `-1` to its leftmost point. -/
theorem mulChart_symm_leftPt (i : Fin 3) : (mulChart i).symm (leftPt i) = -1 := by
  fin_cases i
  · apply Complex.ext <;> simp [mulChart, leftPt, xy, mulScale, mulCentre]
  · show (quarterAt (axisPt (1 / 2))).symm _ = _
    rw [quarterAt_symm_apply]
    apply Complex.ext <;> simp [leftPt, xy, mulScale, mulCentre, axisPt]
  · show (quarterAt (axisPt (-1 / 2))).symm _ = _
    rw [quarterAt_symm_apply]
    apply Complex.ext <;> simp [leftPt, xy, mulScale, mulCentre, axisPt]

/-- The leftmost point of a disc is in its star. -/
theorem leftPt_mem_mulStar (i : Fin 3) : leftPt i ∈ mulStar i :=
  mem_connectedComponentIn (leftPt_mem i)

/-- The clockwise angle from the leftmost point to the top and to the bottom of a disc. -/
theorem theta_mulTangle (i : Fin 3) (y : ℝ) :
    (mulScale i * (y - mulCentre i) = 1 →
      StarTensor.theta mulTangle i (leftPt i) (axisPt y) = π / 2) ∧
    (mulScale i * (y - mulCentre i) = -1 →
      StarTensor.theta mulTangle i (leftPt i) (axisPt y) = 3 * π / 2) := by
  have hdef : StarTensor.theta mulTangle i (leftPt i) (axisPt y) = toIcoMod Real.two_pi_pos 0
      (arg (-1 / axisPt (mulScale i * (y - mulCentre i)))) := by
    rw [← mulChart_symm_leftPt i, ← mulChart_symm_axisPt i y]
    rfl
  constructor <;> intro h <;> rw [hdef, h]
  · rw [show -1 / axisPt 1 = I by simp [axisPt, div_eq_mul_inv], arg_I,
      (toIcoMod_eq_self Real.two_pi_pos).2 ⟨by positivity, by linarith [Real.pi_pos]⟩]
  · rw [show -1 / axisPt (-1) = -I by simp [axisPt, div_eq_mul_inv], arg_neg_I]
    rw [toIcoMod_eq_iff Real.two_pi_pos]
    exact ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, -1, by simp; ring⟩

/-- On a disc of the multiplication tangle the upper marked point has index `0` and the lower
one index `1`. -/
theorem isMark_mulTangle (i : Fin 3) (y : ℝ) (hy : axisPt y ∈ mulMarks i) (a : ℕ)
    (h : mulScale i * (y - mulCentre i) = 1 ∧ a = 0 ∨
      mulScale i * (y - mulCentre i) = -1 ∧ a = 1) : mulTangle.IsMark i a (axisPt y) := by
  refine StarTensor.isMark_iff.2 ⟨hy, leftPt i, leftPt_mem_mulStar i, ?_⟩
  classical
  have hm : ∀ q ∈ mulMarks i, ∃ z, q = axisPt z ∧
      (mulScale i * (z - mulCentre i) = 1 ∨ mulScale i * (z - mulCentre i) = -1) := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := exists_mulEnd_of_mem_mulMarks hq
    refine ⟨_, rfl, ?_⟩
    subst hx
    obtain ⟨c, b⟩ := x
    fin_cases c <;> cases b <;>
      simp [mulDisc, mulEnd, mulTop, mulBot, mulScale, mulCentre] <;> norm_num
  unfold StarTensor.rank
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rw [(theta_mulTangle i y).1 h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q hq hlt
    obtain ⟨z, rfl, hz | hz⟩ := hm q hq
    · rw [(theta_mulTangle i z).1 hz] at hlt
      exact lt_irrefl _ hlt
    · rw [(theta_mulTangle i z).2 hz] at hlt
      linarith [Real.pi_pos]
  · rw [(theta_mulTangle i y).2 h]
    obtain ⟨z, hz, hzp⟩ : ∃ z, axisPt z ∈ mulMarks i ∧ mulScale i * (z - mulCentre i) = 1 := by
      refine ⟨mulCentre i + 1 / mulScale i, ?_, ?_⟩
      · fin_cases i <;> simp [mulMarks, mulCentre, mulScale] <;> norm_num
      · fin_cases i <;> simp [mulScale]
    rw [Finset.card_eq_one]
    refine ⟨axisPt z, Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨hz, ?_⟩, ?_⟩⟩
    · rw [(theta_mulTangle i z).1 hzp]
      linarith [Real.pi_pos]
    · intro q hq
      obtain ⟨hq, hlt⟩ := Finset.mem_filter.1 hq
      obtain ⟨z', rfl, hz' | hz'⟩ := hm q hq
      · have hne : mulScale i ≠ 0 := by fin_cases i <;> simp [mulScale]
        have := mul_left_cancel₀ hne (hz'.trans hzp.symm)
        rw [sub_left_inj.1 this]
      · rw [(theta_mulTangle i z').2 hz'] at hlt
        exact absurd hlt (lt_irrefl _)

/-- The middle string joins the mark `0` of the lower disc to the mark `1` of the upper disc. -/
theorem mulTangle_joins : mulTangle.Joins 2 0 1 1 := by
  refine ⟨(1 : Fin 3), true, ?_, ?_⟩
  · rw [show mulTangle.diagram.curves.endpoint ((1 : Fin 3), true) = axisPt (-1 / 4) by
      refine (mulCurves_endpoint _ _).trans ?_; simp [mulBot]]
    exact isMark_mulTangle 2 _ (by simp [mulMarks]) 0
      (Or.inl ⟨by simp [mulScale, mulCentre]; norm_num, rfl⟩)
  · rw [show mulTangle.diagram.curves.endpoint ((1 : Fin 3), !true) = axisPt (1 / 4) by
      refine (mulCurves_endpoint _ _).trans ?_; simp [mulTop]]
    exact isMark_mulTangle 1 _ (by simp [mulMarks]) 1
      (Or.inr ⟨by simp [mulScale, mulCentre]; norm_num, rfl⟩)

/-- The mark `1` of the lower disc is not joined to an internal disc. -/
theorem mulTangle_not_joins (j : Fin 2) (a : ℕ) : ¬mulTangle.Joins j.succ a 2 1 := by
  rintro ⟨s, b, h₁, h₂⟩
  have hp : mulTangle.IsMark 2 1 (axisPt (-3 / 4)) :=
    isMark_mulTangle 2 _ (by simp [mulMarks]) 1
      (Or.inr ⟨by simp [mulScale, mulCentre]; norm_num, rfl⟩)
  have he := StarTensor.isMark_unique h₂ hp
  rw [show axisPt (-3 / 4) = mulTangle.diagram.curves.endpoint ((2 : Fin 3), false) by
    refine ((mulCurves_endpoint _ _).trans ?_).symm; simp [mulTop]] at he
  have hsb := mulTangle.diagram.ends.injOn (mem_univ _) (mem_univ _) he
  obtain ⟨rfl, hb⟩ := Prod.mk.injEq .. ▸ hsb
  obtain rfl : b = true := by cases b <;> simp at hb ⊢
  have hd := mulDisc_eq_of_mem (x := ((2 : Fin 3), true)) (i := j.succ) (by
    exact mulCurves_endpoint' ((2 : Fin 3), true) ▸ h₁.1)
  fin_cases j <;> simp [mulDisc] at hd

end PlanarAlgebra.MulPicture

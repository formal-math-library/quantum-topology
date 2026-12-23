import Canon.Other.Proofs.Manifold.SolidTorus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Moving the core off the centre of the disc

The core of the solid torus is carried to a curve over the point one half of the disc, turned
`c` times backwards round the centre, by a homeomorphism fixing the boundary. Near the core the
disc is only translated.

## Main definitions

* `Canon.discSlide`: the translation of the disc, cut off at the boundary;
* `Canon.coreSlide`: the homeomorphism of the solid torus.
-/

noncomputable section

open Set Complex Topology

namespace Canon

open SolidTorus

/-- The cut-off: one on the disc of radius an eighth, zero outside the unit disc. -/
def discSlideWeight (y : ℂ) : ℝ := max 0 (min 1 (8 / 7 * (1 - ‖y‖)))

/-- The cut-off is continuous. -/
theorem continuous_discSlideWeight : Continuous discSlideWeight := by
  unfold discSlideWeight; fun_prop

/-- The cut-off is not negative. -/
theorem discSlideWeight_nonneg (y : ℂ) : 0 ≤ discSlideWeight y := le_max_left _ _

/-- The cut-off is at most one. -/
theorem discSlideWeight_le_one (y : ℂ) : discSlideWeight y ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

/-- The cut-off vanishes outside the unit disc. -/
theorem discSlideWeight_of_one_le {y : ℂ} (hy : 1 ≤ ‖y‖) : discSlideWeight y = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

/-- The cut-off is one on the disc of radius an eighth. -/
theorem discSlideWeight_of_le {y : ℂ} (hy : ‖y‖ ≤ 1 / 8) : discSlideWeight y = 1 := by
  rw [discSlideWeight, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The cut-off is at most eight sevenths of the distance from the rim. -/
theorem discSlideWeight_le {y : ℂ} (hy : ‖y‖ ≤ 1) : discSlideWeight y ≤ 8 / 7 * (1 - ‖y‖) :=
  max_le (by linarith) (min_le_right _ _)

/-- The cut-off has Lipschitz constant eight sevenths. -/
theorem abs_discSlideWeight_sub_le (y y' : ℂ) :
    |discSlideWeight y - discSlideWeight y'| ≤ 8 / 7 * ‖y - y'‖ := by
  simp only [discSlideWeight, max_comm (0 : ℝ)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), ← mul_sub, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 8 / 7), sub_sub_sub_cancel_left, abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by norm_num)

/-- The slide keeps the unit disc. -/
theorem norm_add_discSlideWeight_le {y : ℂ} (hy : ‖y‖ ≤ 1) :
    ‖y + (discSlideWeight y : ℂ) / 2‖ ≤ 1 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (discSlideWeight_nonneg y),
    Complex.norm_ofNat]
  linarith [discSlideWeight_le hy, discSlideWeight_le_one y, norm_nonneg y]

/-- The translation of the disc by one half, cut off at the boundary. -/
def discSlideMap (y : ClosedDisc) : ClosedDisc :=
  ⟨(y : ℂ) + (discSlideWeight y : ℂ) / 2,
    mem_closedBall_zero_iff.2 (norm_add_discSlideWeight_le (mem_closedBall_zero_iff.1 y.2))⟩

/-- The slide of the disc is bijective. -/
theorem bijective_discSlideMap : Function.Bijective discSlideMap := by
  constructor
  · intro y y' e
    have h : (y : ℂ) + (discSlideWeight y : ℂ) / 2 = (y' : ℂ) + (discSlideWeight y' : ℂ) / 2 :=
      congrArg Subtype.val e
    have h' : (y : ℂ) - y' = ((discSlideWeight y' - discSlideWeight y : ℝ) : ℂ) / 2 := by
      push_cast
      linear_combination h
    have hn := congrArg norm h'
    rw [norm_div, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs, abs_sub_comm] at hn
    have := abs_discSlideWeight_sub_le (y : ℂ) y'
    exact Subtype.ext (sub_eq_zero.1 (norm_le_zero_iff.1 (by
      linarith [norm_nonneg ((y : ℂ) - y')])))
  · intro w
    obtain ⟨t, -, ht⟩ : ∃ t ∈ Icc (0 : ℝ) 1, t - discSlideWeight ((w : ℂ) - (t : ℂ) / 2) = 0 := by
      have hc : Continuous fun t : ℝ => t - discSlideWeight ((w : ℂ) - (t : ℂ) / 2) :=
        continuous_id.sub (continuous_discSlideWeight.comp (by fun_prop))
      exact intermediate_value_Icc zero_le_one hc.continuousOn
        ⟨by simpa using discSlideWeight_nonneg _, by simpa using discSlideWeight_le_one _⟩
    have ht' : t = discSlideWeight ((w : ℂ) - (t : ℂ) / 2) := sub_eq_zero.1 ht
    have hy : ‖(w : ℂ) - (t : ℂ) / 2‖ ≤ 1 := not_lt.1 fun hlt => by
      rw [discSlideWeight_of_one_le hlt.le] at ht'
      subst ht'
      rw [Complex.ofReal_zero, zero_div, sub_zero] at hlt
      linarith [mem_closedBall_zero_iff.1 w.2]
    exact ⟨⟨_, mem_closedBall_zero_iff.2 hy⟩, Subtype.ext (by
      simp [discSlideMap, ← ht'])⟩

/-- The slide of the disc as a homeomorphism. -/
def discSlide : ClosedDisc ≃ₜ ClosedDisc :=
  (show Continuous (Equiv.ofBijective discSlideMap bijective_discSlideMap) from
    (continuous_subtype_val.add
       ((Complex.continuous_ofReal.comp
          (continuous_discSlideWeight.comp continuous_subtype_val)).div_const
        2)).subtype_mk _).homeoOfEquivCompactToT2

/-- The direction seen from the centre of the point one half, moved by the cut-off of `y`. -/
def slideAngle (y : ClosedDisc) : Circle :=
  Circle.exp (1 / 2 + (discSlideWeight y : ℂ) * y).arg

/-- The point moved from one half stays off the negative axis. -/
theorem half_add_discSlideWeight_mem_slitPlane (y : ClosedDisc) :
    (1 / 2 + (discSlideWeight y : ℂ) * y) ∈ Complex.slitPlane := by
  refine Or.inl ?_
  have hy := mem_closedBall_zero_iff.1 y.2
  have h1 : ‖(discSlideWeight y : ℂ) * y‖ ≤ 2 / 7 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (discSlideWeight_nonneg _)]
    nlinarith [discSlideWeight_le hy, norm_nonneg (y : ℂ), sq_nonneg (‖(y : ℂ)‖ - 1 / 2)]
  have h2 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h1)).1
  rw [Complex.add_re]
  norm_num [-Complex.mul_re] at h2 ⊢
  linarith

/-- The direction seen from the centre is continuous. -/
theorem continuous_slideAngle : Continuous slideAngle := by
  refine Circle.exp.continuous.comp (continuous_iff_continuousAt.2 fun y => ?_)
  exact (Complex.continuousAt_arg (half_add_discSlideWeight_mem_slitPlane y)).comp
    (f := fun y : ClosedDisc => (1 / 2 + (discSlideWeight y : ℂ) * y : ℂ))
    ((continuous_const.add ((Complex.continuous_ofReal.comp
      (continuous_discSlideWeight.comp continuous_subtype_val)).mul
        continuous_subtype_val)).continuousAt)

/-- The solid torus turned along `slideAngle`. -/
def slideShear (c : ℤ) : SolidTorus ≃ₜ SolidTorus where
  toFun p := (p.1 * slideAngle p.2 ^ (-c), p.2)
  invFun p := (p.1 * slideAngle p.2 ^ c, p.2)
  left_inv p := Prod.ext (by simp [mul_assoc]) rfl
  right_inv p := Prod.ext (by simp [mul_assoc]) rfl
  continuous_toFun := (continuous_fst.mul
    ((continuous_slideAngle.comp continuous_snd).zpow (-c))).prodMk continuous_snd
  continuous_invFun := (continuous_fst.mul
    ((continuous_slideAngle.comp continuous_snd).zpow c)).prodMk continuous_snd

/-- The homeomorphism which moves the core over the point one half, with its turning. -/
def coreSlide (c : ℤ) : SolidTorus ≃ₜ SolidTorus :=
  (slideShear c).trans ((Homeomorph.refl Circle).prodCongr discSlide)

/-- The coordinates of the slide. -/
theorem coreSlide_apply (c : ℤ) (p : SolidTorus) :
    (coreSlide c p).1 = p.1 * slideAngle p.2 ^ (-c) ∧
      ((coreSlide c p).2 : ℂ) = (p.2 : ℂ) + (discSlideWeight p.2 : ℂ) / 2 :=
  ⟨rfl, rfl⟩

/-- Near the core the slide is the translation by one half and its turning. -/
theorem coreSlide_of_le (c : ℤ) {p : SolidTorus} (hp : ‖(p.2 : ℂ)‖ ≤ 1 / 8) :
    (coreSlide c p).1 = p.1 * Circle.exp (1 / 2 + (p.2 : ℂ)).arg ^ (-c) ∧
      ((coreSlide c p).2 : ℂ) = 1 / 2 + (p.2 : ℂ) := by
  simp only [coreSlide_apply, slideAngle, discSlideWeight_of_le hp, Complex.ofReal_one, one_mul,
    add_comm _ ((1 : ℂ) / 2), and_self]

/-- The slide fixes the boundary. -/
theorem coreSlide_boundaryMap (c : ℤ) (t : Torus) :
    coreSlide c (boundaryMap t) = boundaryMap t := by
  have h : discSlideWeight ((boundaryMap t).2 : ℂ) = 0 :=
    discSlideWeight_of_one_le (Circle.norm_coe t.2).ge
  refine Prod.ext ?_ (Subtype.ext ?_)
  · rw [(coreSlide_apply c _).1, slideAngle, h, Complex.ofReal_zero, zero_mul, add_zero,
      show ((1 : ℂ) / 2) = (((1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.arg_ofReal_of_nonneg (by norm_num), Circle.exp_zero, one_zpow, mul_one]
  · rw [(coreSlide_apply c _).2, h, Complex.ofReal_zero, zero_div, add_zero]

/-- The slide takes the disc of radius an eighth away from the centre. -/
theorem three_eighths_le_norm_coreSlide (c : ℤ) {p : SolidTorus} (hp : ‖(p.2 : ℂ)‖ ≤ 1 / 8) :
    3 / 8 ≤ ‖((coreSlide c p).2 : ℂ)‖ := by
  rw [(coreSlide_of_le c hp).2]
  have h := norm_sub_norm_le (1 / 2 : ℂ) (-(p.2 : ℂ))
  simp only [sub_neg_eq_add, norm_neg, norm_div, norm_one, Complex.norm_ofNat] at h
  linarith

end Canon

end

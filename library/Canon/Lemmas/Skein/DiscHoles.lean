/-
The closed unit disc of the complex plane with round holes: it is not simply connected.  The
closed annulus as a disc with one hole.
-/
import Canon.Lemmas.Manifold3.CircleLoop
import Canon.Lemmas.Skein.AnnulusBoundaryCharts
import Mathlib.Analysis.Convex.Contractible

/-!
# The closed unit disc with round holes

The sets of this file are subsets of the complex plane of the form
`closedBall 0 1 \ ⋃ i, ball (c i) (r i)`: the closed unit disc without a family of open discs.

## Main statements

* `Complex.not_simplyConnectedSpace_closedBall_diff_iUnion_ball`: if one of the closed discs
  `closedBall (c i) (r i)` has a positive radius, lies in the open unit disc and is disjoint from
  the other closed discs of the family, then the closed unit disc without the open discs is not
  simply connected: the circle about `c i` of radius `r i` is a loop that winds once around the
  hole.
* `Complex.simplyConnectedSpace_closedBall`: the closed unit disc is simply connected.
* `Surface.CutExamples.annulusDiscHomeomorph`: the closed annulus `circle × [0, 1]` is
  homeomorphic to the closed unit disc without the open disc of radius `1 / 2` about `0`, the
  boundary circle `circle × {0}` going to the unit circle.
* `Surface.CutExamples.not_simplyConnectedSpace_annulus`: the closed annulus is not simply
  connected.
-/

open Metric Set

noncomputable section

namespace Complex

/-- The point at the angle `t` of the circle about `c` of radius `r`. -/
theorem circlePoint_mem_closedBall (c : ℂ) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    c + r * (Circle.exp t : ℂ) ∈ closedBall c r := by
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
    norm_real, Real.norm_of_nonneg hr]

/-- If the closed disc `closedBall (c i) (r i)` has a positive radius, lies in the open unit disc
and is disjoint from the other closed discs of the family, then the closed unit disc without the
open discs `ball (c j) (r j)` is not simply connected. -/
theorem not_simplyConnectedSpace_closedBall_diff_iUnion_ball {ι : Type*} {c : ι → ℂ}
    {r : ι → ℝ} {i : ι} (hr : 0 < r i) (hsub : closedBall (c i) (r i) ⊆ ball 0 1)
    (hd : ∀ j, j ≠ i → Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))) :
    ¬ SimplyConnectedSpace ↥(closedBall (0 : ℂ) 1 \ ⋃ j, ball (c j) (r j)) := by
  intro hs
  have hmem : ∀ t : ℝ, c i + r i * (Circle.exp t : ℂ) ∈
      closedBall (0 : ℂ) 1 \ ⋃ j, ball (c j) (r j) := by
    intro t
    have h1 := circlePoint_mem_closedBall (c i) hr.le t
    refine ⟨ball_subset_closedBall (hsub h1), ?_⟩
    rw [mem_iUnion]
    rintro ⟨j, hj⟩
    by_cases hji : j = i
    · subst hji
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
        norm_real, Real.norm_of_nonneg hr.le] at hj
      exact lt_irrefl _ hj
    · exact Set.disjoint_left.1 (hd j hji) h1 (ball_subset_closedBall hj)
  have hne : ∀ z : ↥(closedBall (0 : ℂ) 1 \ ⋃ j, ball (c j) (r j)), (z : ℂ) - c i ≠ 0 := by
    intro z hz
    have hzc : (z : ℂ) = c i := sub_eq_zero.1 hz
    exact z.2.2 (mem_iUnion.2 ⟨i, by rw [hzc]; exact mem_ball_self hr⟩)
  let ρ : C(↥(closedBall (0 : ℂ) 1 \ ⋃ j, ball (c j) (r j)), Circle) :=
    { toFun := fun z => ⟨((z : ℂ) - c i) / (‖(z : ℂ) - c i‖ : ℂ), by
        rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
          norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hne z))]⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine Continuous.div (by fun_prop) (by fun_prop) fun z => ?_
        exact ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne z)) }
  let x : ↥(closedBall (0 : ℂ) 1 \ ⋃ j, ball (c j) (r j)) :=
    ⟨c i + r i * (Circle.exp (2 * Real.pi * (0 : unitInterval)) : ℂ), hmem _⟩
  let p : Path x x :=
    { toFun := fun t => ⟨c i + r i * (Circle.exp (2 * Real.pi * t) : ℂ), hmem _⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have : Continuous fun t : unitInterval => (Circle.exp (2 * Real.pi * t) : ℂ) :=
          continuous_subtype_val.comp (Circle.exp.continuous.comp (by fun_prop))
        fun_prop
      source' := rfl
      target' := by
        apply Subtype.ext
        change c i + r i * (Circle.exp (2 * Real.pi * ((1 : unitInterval) : ℝ)) : ℂ) =
          c i + r i * (Circle.exp (2 * Real.pi * ((0 : unitInterval) : ℝ)) : ℂ)
        simp }
  refine Path.not_homotopic_refl_of_circle_exp p ρ (fun t => ?_)
    (SimplyConnectedSpace.paths_homotopic _ _)
  apply Circle.ext
  change (c i + r i * (Circle.exp (2 * Real.pi * t) : ℂ) - c i) /
    (‖c i + r i * (Circle.exp (2 * Real.pi * t) : ℂ) - c i‖ : ℂ) = _
  rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, norm_real,
    Real.norm_of_nonneg hr.le, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 hr.ne')]

/-- The closed unit disc of the complex plane is simply connected. -/
theorem simplyConnectedSpace_closedBall : SimplyConnectedSpace ↥(closedBall (0 : ℂ) 1) := by
  have : ContractibleSpace ↥(closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  infer_instance

end Complex

namespace Surface.CutExamples

/-- The norm of the point `(1 - t / 2) z` for a point `z` of the unit circle and `t` in the
unit interval. -/
theorem norm_scale_circle (z : Circle) (t : Set.Icc (0 : ℝ) 1) :
    ‖((1 - (t : ℝ) / 2 : ℝ) : ℂ) * (z : ℂ)‖ = 1 - (t : ℝ) / 2 := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [t.2.2])]

/-- The homeomorphism `(z, t) ↦ (1 - t / 2) z` from the product of the circle and the interval
`[0, 1]` onto the closed unit disc without the open disc of radius `1 / 2` about `0`. -/
def circleIccDiscHomeomorph :
    Circle × Set.Icc (0 : ℝ) 1 ≃ₜ ↥(closedBall (0 : ℂ) 1 \ ball 0 (1 / 2)) where
  toFun p := ⟨((1 - (p.2 : ℝ) / 2 : ℝ) : ℂ) * (p.1 : ℂ), by
    rw [mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, norm_scale_circle]
    exact ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩⟩
  invFun w := (⟨(w : ℂ) / (‖(w : ℂ)‖ : ℂ), by
      have hw : ‖(w : ℂ)‖ ≠ 0 := fun h => w.2.2 (by rw [mem_ball_zero_iff, h]; norm_num)
      rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
        norm_div, Complex.norm_real, norm_norm, div_self hw]⟩,
    ⟨2 * (1 - ‖(w : ℂ)‖), by
      have h1 : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2.1
      have h2 : ¬ ‖(w : ℂ)‖ < 1 / 2 := fun h => w.2.2 (mem_ball_zero_iff.2 h)
      exact ⟨by linarith, by linarith⟩⟩)
  left_inv p := by
    have hpos : (0 : ℝ) < 1 - (p.2 : ℝ) / 2 := by linarith [p.2.2.2]
    refine Prod.ext (Circle.ext ?_) (Subtype.ext ?_)
    · change ((1 - (p.2 : ℝ) / 2 : ℝ) : ℂ) * (p.1 : ℂ) /
        (‖((1 - (p.2 : ℝ) / 2 : ℝ) : ℂ) * (p.1 : ℂ)‖ : ℂ) = p.1
      rw [norm_scale_circle, mul_div_assoc, mul_comm, div_mul_cancel₀ _
        (Complex.ofReal_ne_zero.2 hpos.ne')]
    · change 2 * (1 - ‖((1 - (p.2 : ℝ) / 2 : ℝ) : ℂ) * (p.1 : ℂ)‖) = p.2
      rw [norm_scale_circle]
      ring
  right_inv w := by
    have hw : ‖(w : ℂ)‖ ≠ 0 := fun h => w.2.2 (by rw [mem_ball_zero_iff, h]; norm_num)
    apply Subtype.ext
    change ((1 - 2 * (1 - ‖(w : ℂ)‖) / 2 : ℝ) : ℂ) * ((w : ℂ) / (‖(w : ℂ)‖ : ℂ)) = w
    have h : (1 - 2 * (1 - ‖(w : ℂ)‖) / 2 : ℝ) = ‖(w : ℂ)‖ := by ring
    rw [h, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hw)]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun p : Circle × Set.Icc (0 : ℝ) 1 => (p.1 : ℂ) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun p : Circle × Set.Icc (0 : ℝ) 1 => (p.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    exact (Complex.continuous_ofReal.comp (by fun_prop)).mul h1
  continuous_invFun := by
    have hw : ∀ w : ↥(closedBall (0 : ℂ) 1 \ ball 0 (1 / 2)), (‖(w : ℂ)‖ : ℂ) ≠ 0 := fun w =>
      Complex.ofReal_ne_zero.2 fun h => w.2.2 (by rw [mem_ball_zero_iff, h]; norm_num)
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · exact Continuous.div (by fun_prop) (by fun_prop) hw
    · fun_prop

/-- The homeomorphism from the closed annulus onto the closed unit disc without the open disc
of radius `1 / 2` about `0`. -/
def annulusDiscHomeomorph : Annulus ≃ₜ ↥(closedBall (0 : ℂ) 1 \ ball 0 (1 / 2)) :=
  (Manifold.ModelChange.homeomorph _ (Circle × Set.Icc (0 : ℝ) 1) _).symm.trans
    circleIccDiscHomeomorph

/-- The homeomorphism `annulusDiscHomeomorph` carries the boundary circle `circle × {0}` of the
annulus into the unit circle. -/
theorem norm_annulusDiscHomeomorph_annulusPt (t : ℝ) :
    ‖(annulusDiscHomeomorph (annulusPt t) : ℂ)‖ = 1 := by
  change ‖((1 - ((⊥ : Set.Icc (0 : ℝ) 1) : ℝ) / 2 : ℝ) : ℂ) * (Circle.exp t : ℂ)‖ = 1
  rw [norm_scale_circle, Set.Icc.coe_bot]
  norm_num

/-- The closed annulus is not simply connected. -/
theorem not_simplyConnectedSpace_annulus : ¬ SimplyConnectedSpace Annulus := by
  intro h
  have hset : closedBall (0 : ℂ) 1 \ ball 0 (1 / 2) =
      closedBall (0 : ℂ) 1 \ ⋃ _ : Unit, ball (0 : ℂ) (1 / 2) := by
    rw [iUnion_const]
  have e : Annulus ≃ₜ ↥(closedBall (0 : ℂ) 1 \ ⋃ _ : Unit, ball (0 : ℂ) (1 / 2)) :=
    annulusDiscHomeomorph.trans (Homeomorph.setCongr hset)
  have hs : SimplyConnectedSpace ↥(closedBall (0 : ℂ) 1 \ ⋃ _ : Unit, ball (0 : ℂ) (1 / 2)) :=
    e.symm.toHomotopyEquiv.simplyConnectedSpace
  refine Complex.not_simplyConnectedSpace_closedBall_diff_iUnion_ball (i := ()) (by norm_num)
    (closedBall_subset_ball (by norm_num)) (fun j hj => absurd rfl hj) hs

end Surface.CutExamples

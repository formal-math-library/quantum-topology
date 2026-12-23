/-
Round annuli of the complex plane are homeomorphic to the closed annulus `circle × [0, 1]`.
-/
import Canon.Lemmas.Skein.DiscHoles

/-!
# Round annuli

For `0 < r < 1` the closed unit disc of the complex plane without the open disc of radius `r`
about `0` is a round annulus.  The map `(z, t) ↦ (1 - t (1 - r)) z` is a homeomorphism from the
product of the circle and the interval `[0, 1]` onto it, so every round annulus is homeomorphic
to the closed annulus `Surface.CutExamples.Annulus`.

## Main definitions

* `Surface.CutExamples.circleIccAnnulusHomeomorph`: the homeomorphism from `circle × [0, 1]`
  onto the round annulus of inner radius `r`.
* `Surface.CutExamples.annulusRoundHomeomorph`: the homeomorphism from the closed annulus onto
  the round annulus of inner radius `r`.
-/

open Metric Set

noncomputable section

namespace Surface.CutExamples

/-- The norm of the point `(1 - t (1 - r)) z` for a point `z` of the unit circle, `t` in the
unit interval and `0 < r < 1`. -/
theorem norm_scale_circle_radius {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (z : Circle)
    (t : Set.Icc (0 : ℝ) 1) :
    ‖((1 - (t : ℝ) * (1 - r) : ℝ) : ℂ) * (z : ℂ)‖ = 1 - (t : ℝ) * (1 - r) := by
  have h := mul_le_mul_of_nonneg_right t.2.2 (sub_nonneg.2 hr.2.le)
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [hr.1])]

/-- The homeomorphism `(z, t) ↦ (1 - t (1 - r)) z` from the product of the circle and the
interval `[0, 1]` onto the closed unit disc without the open disc of radius `r` about `0`, for
`0 < r < 1`. -/
def circleIccAnnulusHomeomorph {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Circle × Set.Icc (0 : ℝ) 1 ≃ₜ ↥(closedBall (0 : ℂ) 1 \ ball (0 : ℂ) r) where
  toFun p := ⟨((1 - (p.2 : ℝ) * (1 - r) : ℝ) : ℂ) * (p.1 : ℂ), by
    have h0 := mul_nonneg p.2.2.1 (sub_nonneg.2 hr.2.le)
    have h1 := mul_le_mul_of_nonneg_right p.2.2.2 (sub_nonneg.2 hr.2.le)
    rw [mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, norm_scale_circle_radius hr]
    exact ⟨by linarith, by linarith⟩⟩
  invFun w := (⟨(w : ℂ) / (‖(w : ℂ)‖ : ℂ), by
      have hw : ‖(w : ℂ)‖ ≠ 0 := fun h => w.2.2 (by rw [mem_ball_zero_iff, h]; exact hr.1)
      rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
        norm_div, Complex.norm_real, norm_norm, div_self hw]⟩,
    ⟨(1 - ‖(w : ℂ)‖) / (1 - r), by
      have h1 : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2.1
      have h2 : r ≤ ‖(w : ℂ)‖ := not_lt.1 fun h => w.2.2 (mem_ball_zero_iff.2 h)
      have h3 : 0 < 1 - r := sub_pos.2 hr.2
      exact ⟨div_nonneg (by linarith) h3.le, (div_le_one h3).2 (by linarith)⟩⟩)
  left_inv p := by
    have h1 := mul_le_mul_of_nonneg_right p.2.2.2 (sub_nonneg.2 hr.2.le)
    have hpos : (0 : ℝ) < 1 - (p.2 : ℝ) * (1 - r) := by linarith [hr.1]
    have h3 : (1 - r) ≠ 0 := (sub_pos.2 hr.2).ne'
    refine Prod.ext (Circle.ext ?_) (Subtype.ext ?_)
    · change ((1 - (p.2 : ℝ) * (1 - r) : ℝ) : ℂ) * (p.1 : ℂ) /
        (‖((1 - (p.2 : ℝ) * (1 - r) : ℝ) : ℂ) * (p.1 : ℂ)‖ : ℂ) = p.1
      rw [norm_scale_circle_radius hr, mul_div_assoc, mul_comm, div_mul_cancel₀ _
        (Complex.ofReal_ne_zero.2 hpos.ne')]
    · change (1 - ‖((1 - (p.2 : ℝ) * (1 - r) : ℝ) : ℂ) * (p.1 : ℂ)‖) / (1 - r) = p.2
      rw [norm_scale_circle_radius hr]
      field_simp
      ring
  right_inv w := by
    have hw : ‖(w : ℂ)‖ ≠ 0 := fun h => w.2.2 (by rw [mem_ball_zero_iff, h]; exact hr.1)
    have h3 : (1 - r) ≠ 0 := (sub_pos.2 hr.2).ne'
    apply Subtype.ext
    change ((1 - (1 - ‖(w : ℂ)‖) / (1 - r) * (1 - r) : ℝ) : ℂ) * ((w : ℂ) / (‖(w : ℂ)‖ : ℂ)) = w
    have h : (1 - (1 - ‖(w : ℂ)‖) / (1 - r) * (1 - r) : ℝ) = ‖(w : ℂ)‖ := by
      rw [div_mul_cancel₀ _ h3]
      ring
    rw [h, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hw)]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun p : Circle × Set.Icc (0 : ℝ) 1 => (p.1 : ℂ) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun p : Circle × Set.Icc (0 : ℝ) 1 => (p.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    exact (Complex.continuous_ofReal.comp (by fun_prop)).mul h1
  continuous_invFun := by
    have hw : ∀ w : ↥(closedBall (0 : ℂ) 1 \ ball (0 : ℂ) r), (‖(w : ℂ)‖ : ℂ) ≠ 0 := fun w =>
      Complex.ofReal_ne_zero.2 fun h => w.2.2 (by rw [mem_ball_zero_iff, h]; exact hr.1)
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · exact Continuous.div (by fun_prop) (by fun_prop) hw
    · fun_prop

/-- The homeomorphism from the closed annulus `circle × [0, 1]` onto the closed unit disc
without the open disc of radius `r` about `0`, for `0 < r < 1`. -/
def annulusRoundHomeomorph {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Annulus ≃ₜ ↥(closedBall (0 : ℂ) 1 \ ball (0 : ℂ) r) :=
  (Manifold.ModelChange.homeomorph _ (Circle × Set.Icc (0 : ℝ) 1) _).symm.trans
    (circleIccAnnulusHomeomorph hr)

end Surface.CutExamples

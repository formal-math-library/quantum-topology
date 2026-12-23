/-
The core of a deformed cusp in the model of a deformed end.
-/
import Canon.Bridge.Proofs.Hyperbolic.DeformedEnds
import Canon.Lemmas.RefinedNotions.DeformedVolume.ConeCore

/-!
# The core of a deformed end

The model of a deformed end moves the horospheres along the axis.  Twisted back along its longitude
it closes up with the core of a model cone.

## Main definitions

* `RefinedNotions.endTwist`: the twist at a height.

## Main results

* `RefinedNotions.exists_nhds_dist_core`: the tube about the core is locally isometric to the twisted
  end.
-/

open Set Topology Real
open Hyperbolic Canon.DeformedEnd

noncomputable section

namespace RefinedNotions

/-- How far a deformed end is twisted at the height `t`, so that it closes up. -/
def endTwist (α : ℝ) (T : ℂ) (t₀ t : ℝ) : ℝ :=
  (log √(1 + α ^ 2 * t ^ 2) - log √(1 + α ^ 2 * t₀ ^ 2)) / (α * T.im)

/-- At the first height there is no twist. -/
theorem endTwist_self (α : ℝ) (T : ℂ) (t₀ : ℝ) : endTwist α T t₀ t₀ = 0 := by
  simp [endTwist]

/-- The twist is continuous in the height. -/
theorem continuous_endTwist (α : ℝ) (T : ℂ) (t₀ : ℝ) : Continuous (endTwist α T t₀) :=
  ((Continuous.log (by fun_prop) fun t => (sqrt_pos.2 (by positivity)).ne').sub
    continuous_const).div_const _

variable {α : ℝ} [hα : Fact (0 < α)] {τ T : ℂ} (hτ : τ.im ≠ 0) (hT : T.im ≠ 0)

include hτ

include hT in
/-- The development of a point of the twisted end. -/
theorem endModel_twist (t₀ : ℝ) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    endModel τ T (α * Complex.I) ⟨x + y * τ + endTwist α T t₀ t * (τ - T.re), t, ht⟩ =
      Hyperbolic.UpperHalfSpace.toOther
        (cuspHolMatrix (α * Complex.I) (straightenShift (α * Complex.I) t₀) •
          cuspDev (α * Complex.I) (Hyperbolic.UpperHalfSpace.mk (x + y * T) t ht)) := by
  have h := hα.out
  have hα' : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.ne'
  have hn : ‖(α * Complex.I : ℂ)‖ = α := by simp [abs_of_pos h]
  rw [← cuspDev_shift]
  refine (toOther_cuspDev_straighten hτ hT _ (Hyperbolic.UpperHalfSpace.mk
    (x + y * τ + endTwist α T t₀ t * (τ - T.re)) t ht)).symm.trans (congrArg _ (congrArg _ ?_))
  refine Hyperbolic.UpperHalfSpace.ext ?_ rfl
  show shearBase τ T (x + y * τ + endTwist α T t₀ t * (τ - T.re)) + straightenShift _ t =
    x + y * T + straightenShift _ t₀
  have h1 : endTwist α T t₀ t * (α * T.im) =
      log √(1 + α ^ 2 * t ^ 2) - log √(1 + α ^ 2 * t₀ ^ 2) :=
    div_mul_cancel₀ _ (mul_ne_zero h.ne' hT)
  set s := endTwist α T t₀ t
  have h2 : (x + y * τ + s * (τ - T.re) : ℂ).im / τ.im = y + s := by
    simp
    field_simp
  have h3 : (x + y * τ + s * (τ - T.re) : ℂ).re = x + y * τ.re + s * (τ.re - T.re) := by simp
  have h4 := congrArg ((↑) : ℝ → ℂ) h1
  have h5 := Complex.re_add_im T
  simp only [shearBase, straightenShift, hn, h2, h3]
  push_cast at h4 ⊢
  field_simp
  linear_combination (-1 : ℂ) * h4 - s * α * Complex.I * h5 + s * α * T.im * Complex.I_sq

/-- **The tube about the core is locally isometric to the development of the twisted end.** -/
theorem exists_nhds_dist_core (t₀ : ℝ) (p : ℝ × ℝ × ℝ) : ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U,
    ∀ (h : 0 < q.2.2) (h' : 0 < q'.2.2),
      dist (core α hT (Complex.exp ((2 * π * q.1 : ℝ) * Complex.I) / q.2.2, q.2.1))
          (core α hT (Complex.exp ((2 * π * q'.1 : ℝ) * Complex.I) / q'.2.2, q'.2.1)) =
        dist (endModel τ T (α * Complex.I)
            ⟨q.1 + q.2.1 * τ + endTwist α T t₀ q.2.2 * (τ - T.re), q.2.2, h⟩)
          (endModel τ T (α * Complex.I)
            ⟨q'.1 + q'.2.1 * τ + endTwist α T t₀ q'.2.2 * (τ - T.re), q'.2.2, h'⟩) := by
  have h0 := hα.out
  have hc : Continuous fun q : ℝ × ℝ × ℝ => α * (q.1 + q.2.1 * T.re) := by fun_prop
  have hm : 0 < min (α / 2) π / 2 := half_pos (lt_min (half_pos h0) pi_pos)
  refine ⟨_, hc.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hm),
    fun q hq q' hq' h h' => ?_⟩
  rw [endModel_twist hτ hT, endModel_twist hτ hT, IsometryEquiv.dist_eq, dist_smul]
  refine dist_core hT h h' ?_
  have := (dist_triangle_right _ _ _).trans (add_le_add (le_of_lt hq) (le_of_lt hq'))
  rwa [add_halves] at this

end RefinedNotions

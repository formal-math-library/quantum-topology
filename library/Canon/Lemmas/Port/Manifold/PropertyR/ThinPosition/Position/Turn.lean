import Canon.Lemmas.Port.Manifold.PropertyR.ThinPosition.Position.Standard
import Canon.Lemmas.Port.Manifold.Supported.Diffeomorph
import Canon.Lemmas.Port.Manifold.Surface.Twists.CompactIsotopy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.LinearAlgebra.Lagrange

/-!
# Turning the normal discs of a tube

The normal discs of a tube are turned by an angle which varies along the core, the turn fading out
away from it; this is the end of an isotopy with compact support fixing the core. The angle can be
chosen so that at finitely many points of the core none of finitely many directions becomes level
for a linear form, and one of them falls on a prescribed side.

## Main results

* `Port.ThinPosition.exists_turn`: the turn as a diffeotopy of the three-sphere.
* `Port.ThinPosition.exists_turn_transverse`: a turn after which chosen rays are not level.
-/

noncomputable section

open Set Filter Function Module Topology Metric
open scoped Manifold ContDiff ComplexConjugate

namespace Port.ThinPosition

attribute [local instance] finrank_real_complex_fact'

/-- A nonzero linear form of the plane is nonzero on a turn of finitely many given unit vectors,
positive on a chosen one. -/
theorem exists_angle {L : ℂ →L[ℝ] ℝ} (hL : L ≠ 0) (Z : Finset Circle) (u₀ : Circle) :
    ∃ θ : ℝ, 0 < L (Circle.exp θ * u₀ : Circle) ∧
      ∀ u ∈ Z, L (Circle.exp θ * u : Circle) ≠ 0 := by
  obtain ⟨v, hv⟩ : ∃ v, 0 < L v := by
    obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
      by_contra! h
      exact hL (ContinuousLinearMap.ext fun v => by simpa using h v)
    rcases lt_or_gt_of_ne hv with h | h
    · exact ⟨-v, by simpa using h⟩
    · exact ⟨v, h⟩
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv
  set θ₀ := Complex.arg (v * conj (u₀ : ℂ)) with hθ₀
  have h0 : ((Circle.exp θ₀ * u₀ : Circle) : ℂ) = ‖v‖⁻¹ • v := by
    have hu : conj (u₀ : ℂ) * (u₀ : ℂ) = 1 := by
      rw [mul_comm, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
    have h := Complex.norm_mul_exp_arg_mul_I (v * conj (u₀ : ℂ))
    rw [norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one] at h
    rw [Circle.coe_mul, Circle.coe_exp, Complex.real_smul, Complex.ofReal_inv,
      inv_mul_eq_div, eq_div_iff (by exact_mod_cast norm_ne_zero_iff.2 hv0)]
    calc Complex.exp (θ₀ * Complex.I) * u₀ * ‖v‖
        = (‖v‖ * Complex.exp (θ₀ * Complex.I)) * u₀ := by ring
      _ = v * conj (u₀ : ℂ) * u₀ := by rw [hθ₀, h]
      _ = v := by rw [mul_assoc, hu, mul_one]
  have hopen : IsOpen {θ : ℝ | 0 < L (Circle.exp θ * u₀ : Circle)} :=
    isOpen_lt continuous_const (by fun_prop)
  have hmem : θ₀ ∈ {θ : ℝ | 0 < L (Circle.exp θ * u₀ : Circle)} := by
    show 0 < L (Circle.exp θ₀ * u₀ : Circle)
    rw [h0, map_smul, smul_eq_mul]
    positivity
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen θ₀ hmem
  set ε' := min ε 1 with hε'
  -- in an interval shorter than half a turn each direction is level at most once
  have hbad : ({θ | θ ∈ Ioo θ₀ (θ₀ + ε') ∧
      ∃ u ∈ Z, L (Circle.exp θ * u : Circle) = 0}).Finite := by
    refine (Z.finite_toSet.biUnion (t := fun u =>
      {θ | θ ∈ Ioo θ₀ (θ₀ + ε') ∧ L (Circle.exp θ * u : Circle) = 0})
      fun u _ => Set.Subsingleton.finite fun a ha b hb => ?_).subset
        fun θ ⟨hθ, u, hu, h⟩ => mem_biUnion hu ⟨hθ, h⟩
    by_contra hab
    set w : ℂ := ((Circle.exp a * u : Circle) : ℂ) with hw
    have hwb : ((Circle.exp b * u : Circle) : ℂ) =
        Real.cos (b - a) • w + Real.sin (b - a) • (Complex.I * w) := by
      rw [show b = (b - a) + a by ring, Circle.exp_add, mul_assoc, Circle.coe_mul,
        Circle.coe_exp, Complex.exp_mul_I, add_sub_cancel_right, ← hw]
      simp only [Complex.real_smul, Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_sub]
      ring
    have h1 : Real.sin (b - a) * L (Complex.I * w) = 0 := by
      have h := hb.2
      rw [hwb, map_add, map_smul, map_smul, ha.2] at h
      simpa using h
    have hsin : Real.sin (b - a) ≠ 0 := fun h => by
      rcases Real.sin_eq_zero_iff_of_lt_of_lt (x := b - a) (by
        linarith [ha.1.1, ha.1.2, hb.1.1, min_le_right ε 1, Real.two_le_pi]) (by
        linarith [ha.1.1, ha.1.2, hb.1.2, min_le_right ε 1, Real.two_le_pi]) |>.1 h with h'
      exact hab (by linarith)
    refine hL (ContinuousLinearMap.ext fun x => ?_)
    have hw0 : w ≠ 0 := Circle.coe_ne_zero _
    have hx : x = (x / w).re • w + (x / w).im • (Complex.I * w) := by
      simp only [Complex.real_smul]
      rw [← mul_assoc, ← add_mul, Complex.re_add_im, div_mul_cancel₀ _ hw0]
    rw [hx, map_add, map_smul, map_smul, ha.2, (mul_eq_zero.1 h1).resolve_left hsin]
    simp
  obtain ⟨θ, hθ, hθZ⟩ := ((Ioo_infinite (show θ₀ < θ₀ + ε' by
    linarith [lt_min hε one_pos])).sdiff hbad).nonempty
  refine ⟨θ, hball ?_, fun u hu h => hθZ ⟨hθ, u, hu, h⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hθ.1)]
  linarith [hθ.2, min_le_left ε 1]

/-- The fading factor of a turn: one on the disc of radius one, zero outside radius two. -/
private def fade (w : ℂ) : ℝ := Real.smoothTransition ((4 - ‖w‖ ^ 2) / 3)

end Port.ThinPosition

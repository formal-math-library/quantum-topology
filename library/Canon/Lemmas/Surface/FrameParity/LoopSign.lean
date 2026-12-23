/-
The sign of a loop of frames of three-space.
-/
import Canon.Lemmas.Skein.FrameSign.SurfaceSpin
import Canon.Lemmas.Topology.CircleDegree

/-!
# The sign of a loop of frames

A continuous map from the circle to the frames of `ℝ³` has a sign, the value of the nontrivial
homomorphism from the fundamental group of the frames to `{1, -1}`.  It depends on the free
homotopy class alone, and a homeomorphism of the circle does not change it, whether it keeps or
reverses the direction.

## Main definitions and results

* `Skein.FrameSign.loopSign κ`: the sign of a loop of frames.
* `Skein.FrameSign.loopSign_eq_of_homotopic`, `Skein.FrameSign.loopSign_comp_homeomorph`.
* `Skein.FrameSign.spinPullback_eq_loopSign`: the pull-back of the homomorphism to a space that
  maps to the frames.
-/

open Set FundamentalGroup

noncomputable section

namespace Skein.FrameSign

/-- The sign of a loop of frames of `ℝ³`. -/
def loopSign (κ : C(Circle, Frame)) : ℤˣ :=
  seg (fun t : ℝ => κ (Circle.exp t)) 0 (2 * Real.pi)

/-- Freely homotopic loops of frames have the same sign. -/
theorem loopSign_eq_of_homotopic {κ κ' : C(Circle, Frame)} (h : κ.Homotopic κ') :
    loopSign κ = loopSign κ' := by
  obtain ⟨H⟩ := h
  have := segValue_eq_of_homotopy_loop (φ := spin) (η := spider) (a := 0) (b := 2 * Real.pi)
    (c := 0) (d := 1) (G := fun p : ℝ × ℝ => H (projIcc 0 1 zero_le_one p.2, Circle.exp p.1))
    (Continuous.continuousOn (by fun_prop)) (by simp)
  simpa [loopSign] using this

/-- The sign of a loop of frames, on the unit interval. -/
theorem loopSign_eq_seg_one (κ : C(Circle, Frame)) :
    loopSign κ = seg (fun t : ℝ => κ (Circle.exp (2 * Real.pi * t))) 0 1 := by
  have h := segValue_comp (φ := spin) (η := spider) (s := univ) (a := 0) (b := 1)
    ordConnected_univ (F := fun t : ℝ => κ (Circle.exp t)) (Continuous.continuousOn (by fun_prop))
    (θ := fun t : ℝ => 2 * Real.pi * t) (by fun_prop) (mapsTo_univ _ _)
  rw [mul_zero, mul_one] at h
  exact h.symm

/-- The sign of a loop of frames does not change under a homeomorphism of the circle. -/
theorem loopSign_comp_homeomorph (κ : C(Circle, Frame)) (h : Circle ≃ₜ Circle) :
    loopSign (κ.comp (h : C(Circle, Circle))) = loopSign κ := by
  obtain ⟨F, hF⟩ := Circle.exists_lift (h : C(Circle, Circle))
  have hc : Continuous fun t : ℝ => κ (Circle.exp t) := by fun_prop
  have h1 := segValue_comp (φ := spin) (η := spider) (s := univ) (a := 0) (b := 2 * Real.pi)
    ordConnected_univ hc.continuousOn (θ := F) F.continuous.continuousOn (mapsTo_univ _ _)
  have h2 : loopSign (κ.comp (h : C(Circle, Circle))) =
      seg (fun t : ℝ => κ (Circle.exp t)) (F 0) (F (2 * Real.pi)) :=
    (segValue_congr fun t _ => congrArg κ (hF t).symm).trans h1
  have hper : ∀ t, κ (Circle.exp (t + 2 * Real.pi)) = κ (Circle.exp t) := fun t => by
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
  have h3 := Circle.lift_add_two_pi F.continuous hF 0
  rw [zero_add] at h3
  rcases Circle.degree_homeomorph h with hd | hd
  · rw [h2, h3, hd, Int.cast_one, one_mul]
    exact segValue_add_period_eq hc hper (F 0)
  · have h4 : F 0 = F (2 * Real.pi) + 2 * Real.pi := by rw [h3, hd]; push_cast; ring
    rw [h2, ← seg_symm, h4]
    exact segValue_add_period_eq hc hper _

/-- The pull-back of the homomorphism from the fundamental group of the frames has on the elements
that represent a free loop the sign of the loop of the frames along it. -/
theorem spinPullback_eq_loopSign {X : Type*} [TopologicalSpace X] (κ : C(X, Frame)) {x₀ : X}
    {g : FundamentalGroup X x₀} {c : C(Circle, X)} (hg : RepresentsLoop g c) :
    spinPullback κ x₀ g = loopSign (κ.comp c) := by
  rw [spinPullback_eq_seg κ hg, loopSign_eq_seg_one]
  rfl

end Skein.FrameSign

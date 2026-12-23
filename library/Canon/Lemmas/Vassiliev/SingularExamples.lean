/-
Two singular links with one double point, with explicit unfoldings and resolutions: the plane
figure-eight curve, and two circles meeting in a point.
-/
import Canon.Lemmas.Knot.SingularLink
import Canon.Lemmas.Vassiliev.FigureEightFamily
import Canon.Lemmas.Knot.SingularCurves
import Canon.Knot.Standard

/-!
# Two singular links with one double point

* `Vassiliev.figureEightKnot`: the plane figure-eight curve `t ↦ (cos t, sin 2t, 0)` as a singular
  knot with one double point; it is unfolded by the family `t ↦ (cos t, sin 2t, u sin t)`
  (`Vassiliev.isUnfolding_figureEightFamily`), whose members at `u = ± 1` form the complete
  resolution `Vassiliev.figureEightResolution`.
* `Vassiliev.crossingCircles`: the plane unit circle and a unit circle of the plane `y = 0`
  through the point `(1, 0, 0)` of the first, as a singular link with two components and one
  double point; it is unfolded by pushing the second circle through the first one
  (`Vassiliev.isUnfolding_crossingFamily`), and the members at `u = ± 1` form the complete
  resolution `Vassiliev.crossingResolution`, whose member named `false` is the Hopf link.

For both families the velocities of the two branches and the velocity of separation on the wall
`u = 0` are computed.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Vassiliev

open Knot Knot.MarkedSingularLink

/-! ### The figure-eight curve -/

/-- The plane figure-eight curve `t ↦ (cos t, sin 2t, 0)` as a singular knot with one double
point, the origin, reached at the parameters `π/2` (named `true`) and `3π/2` (named `false`). -/
def figureEightKnot :
    MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 1 :=
  ofContDiff (figureEightFamily 0) figureEightBranch
    (fun _ => contDiff_figureEight_right 0) (deriv_figureEightFamily_ne_zero 0)
    figureEightFamily_zero_eq_iff figureEightBranch_injective
    (linearIndependent_figureEightFamily 0)

theorem figureEightKnot_toFun : figureEightKnot.toFun = figureEightFamily 0 := rfl

theorem figureEightKnot_branch : figureEightKnot.branch = figureEightBranch := rfl

/-- The family `t ↦ (cos t, sin 2t, u sin t)` unfolds the figure-eight curve. -/
theorem isUnfolding_figureEightFamily : figureEightKnot.IsUnfolding figureEightFamily :=
  isUnfolding_of_contDiff figureEightKnot figureEightFamily contDiff_figureEightFamily
    (fun _ _ => rfl) deriv_figureEightFamily_ne_zero figureEightFamily_eq_iff
    fun u j _ => linearIndependent_figureEightFamily_wall u j

/-- The complete resolution of the figure-eight curve by the two curves
`t ↦ (cos t, sin 2t, ± sin t)`, with the sign `+` for `true`. -/
def figureEightResolution (ε : Fin 1 → Bool) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  isUnfolding_figureEightFamily.link (fun j => if ε j then 1 else -1)
    (IsUnfolding.corner_ne_zero ε)

theorem figureEightResolution_apply (ε : Fin 1 → Bool) (i : Fin 1) (t : ℝ) :
    figureEightResolution ε i t = figureEight (if ε 0 then 1 else -1) t := rfl

/-- The two curves `t ↦ (cos t, sin 2t, ± sin t)` form a complete resolution of the figure-eight
curve. -/
theorem isUnsignedResolution_figureEightResolution :
    figureEightKnot.IsUnsignedResolution figureEightResolution :=
  isUnfolding_figureEightFamily.isUnsignedResolution

/-- The velocity of the branch named `true` of a curve of the figure-eight family at the double
point. -/
theorem velocity_figureEightFamily_true (u : Fin 1 → ℝ) (j : Fin 1) :
    velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (figureEightFamily u (figureEightBranch j true).1) (figureEightBranch j true).2 =
        !₂[-1, -2, 0] := by
  rw [velocity_eq_deriv]
  exact deriv_figureEight_pi_div_two (u 0)

/-- The velocity of the branch named `false` of a curve of the figure-eight family at the double
point. -/
theorem velocity_figureEightFamily_false (u : Fin 1 → ℝ) (j : Fin 1) :
    velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (figureEightFamily u (figureEightBranch j false).1) (figureEightBranch j false).2 =
        !₂[1, -2, 0] := by
  rw [velocity_eq_deriv]
  exact deriv_figureEight_three_pi_div_two (u 0)

/-- The velocity at which the branch named `true` of the figure-eight family moves away from the
branch named `false` as the parameter increases. -/
theorem velocity_figureEightFamily_sub (u : Fin 1 → ℝ) (j : Fin 1) :
    velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun s => figureEightFamily (Function.update u j s) (figureEightBranch j true).1
          (figureEightBranch j true).2) 0 -
      velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun s => figureEightFamily (Function.update u j s) (figureEightBranch j false).1
          (figureEightBranch j false).2) 0 = !₂[0, 0, 2] := by
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  have e1 : (fun s => figureEightFamily (Function.update u 0 s) (figureEightBranch 0 true).1
      (figureEightBranch 0 true).2) = fun s => figureEight s (Real.pi / 2) := by
    funext s
    simp [figureEightFamily, figureEightBranch]
  have e2 : (fun s => figureEightFamily (Function.update u 0 s) (figureEightBranch 0 false).1
      (figureEightBranch 0 false).2) = fun s => figureEight s (3 * Real.pi / 2) := by
    funext s
    simp [figureEightFamily, figureEightBranch]
  have hs : Real.sin (3 * Real.pi / 2) = -1 := by
    have h3 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [h3, Real.sin_add_pi, Real.sin_pi_div_two]
  rw [velocity_eq_deriv, velocity_eq_deriv, e1, e2, deriv_figureEight_left,
    deriv_figureEight_left, Real.sin_pi_div_two, hs]
  ext i
  fin_cases i
  · simp
  · simp
  · change (1 : ℝ) - (-1) = 2
    norm_num

/-! ### Two circles meeting in a point -/

/-- The family of pairs of circles `Knot.crossingFamily`, indexed by `u : Fin 1 → ℝ`. -/
def crossingFamilyPi (u : Fin 1 → ℝ) (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  crossingFamily (u 0) i t

/-- The plane unit circle and the unit circle of the plane `y = 0` centred at `(2, 0, 0)`, as a
singular link with two components and one double point, the point `(1, 0, 0)`: it is reached at
the parameter `0` of the first circle (named `true`) and the parameter `π` of the second (named
`false`). -/
def crossingCircles :
    MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 1 :=
  ofContDiff (crossingFamily 0) crossingBranch (contDiff_crossingFamily 0)
    (deriv_crossingFamily_ne_zero 0) crossingFamily_zero_eq_iff_branch crossingBranch_injective
    crossingFamily_zero_transversal

theorem crossingCircles_toFun : crossingCircles.toFun = crossingFamily 0 := rfl

theorem crossingCircles_branch : crossingCircles.branch = crossingBranch := rfl

/-- The velocity of the first circle at the double point. -/
theorem velocity_crossingFamilyPi_true (u : Fin 1 → ℝ) (j : Fin 1) :
    velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (crossingFamilyPi u (crossingBranch j true).1) (crossingBranch j true).2 =
        !₂[0, 1, 0] := by
  rw [velocity_eq_deriv]
  have h : deriv (crossingFamilyPi u (crossingBranch j true).1) (crossingBranch j true).2 = _ :=
    (hasDerivAt_xyCircle 0 0).deriv
  rw [h, Real.sin_zero, Real.cos_zero, neg_zero]

/-- The velocity of the second circle at the double point. -/
theorem velocity_crossingFamilyPi_false (u : Fin 1 → ℝ) (j : Fin 1) :
    velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (crossingFamilyPi u (crossingBranch j false).1) (crossingBranch j false).2 =
        !₂[0, 0, -1] := by
  rw [velocity_eq_deriv]
  have h : deriv (crossingFamilyPi u (crossingBranch j false).1) (crossingBranch j false).2 = _ :=
    (hasDerivAt_xzCircle (crossingCentre (u 0)) Real.pi).deriv
  rw [h, Real.sin_pi, Real.cos_pi, neg_zero]

/-- On the wall `u = 0`, the velocity at which the point of the first circle moves away from the
point of the second circle as the parameter increases. -/
theorem velocity_crossingFamilyPi_sub (u : Fin 1 → ℝ) (j : Fin 1) (hu : u j = 0) :
    velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun s => crossingFamilyPi (Function.update u j s) (crossingBranch j true).1
          (crossingBranch j true).2) 0 -
      velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun s => crossingFamilyPi (Function.update u j s) (crossingBranch j false).1
          (crossingBranch j false).2) 0 = !₂[-2, 0, 0] := by
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  have e1 : (fun s => crossingFamilyPi (Function.update u 0 s) (crossingBranch 0 true).1
      (crossingBranch 0 true).2) = fun s : ℝ => crossingFamily s 0 0 := by
    funext s
    simp [crossingFamilyPi, crossingBranch]
  have e2 : (fun s => crossingFamilyPi (Function.update u 0 s) (crossingBranch 0 false).1
      (crossingBranch 0 false).2) = fun s : ℝ => crossingFamily s 1 Real.pi := by
    funext s
    simp [crossingFamilyPi, crossingBranch]
  rw [velocity_eq_deriv, velocity_eq_deriv, e1, e2,
    (hasDerivAt_crossingFamily_param_zero 0 0).deriv,
    (hasDerivAt_crossingFamily_param_one Real.pi).deriv]
  ext i
  fin_cases i
  · change (0 : ℝ) - 2 = -2
    norm_num
  · simp
  · simp

/-- Pushing the second circle through the first one unfolds the double point of the two
circles. -/
theorem isUnfolding_crossingFamily : crossingCircles.IsUnfolding crossingFamilyPi := by
  refine isUnfolding_of_contDiff crossingCircles crossingFamilyPi
    (fun i => contDiff_comp_pi_zero (contDiff_crossingFamily_uncurry i)) (fun _ _ => rfl)
    (fun u i t => deriv_crossingFamily_ne_zero (u 0) i t) crossingFamily_eq_iff_branch
    fun u j hu => ?_
  have h1 := velocity_crossingFamilyPi_true u j
  have h2 := velocity_crossingFamilyPi_false u j
  have h3 := velocity_crossingFamilyPi_sub u j hu
  simp only [velocity_eq_deriv] at h1 h2 h3
  rw [crossingCircles_branch, h1, h2, h3]
  apply linearIndependent_three
  intro x y z h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp at h0 h1 h2
  exact ⟨h1, h2, h0⟩

/-- The complete resolution of the two circles meeting in a point: for `true` the second circle
is centred at `(3, 0, 0)`, away from the first one; for `false` it is centred at `(1, 0, 0)` and
passes through the disc of the first one. -/
def crossingResolution (ε : Fin 1 → Bool) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  isUnfolding_crossingFamily.link (fun j => if ε j then 1 else -1)
    (IsUnfolding.corner_ne_zero ε)

theorem crossingResolution_apply (ε : Fin 1 → Bool) (i : Fin 2) (t : ℝ) :
    crossingResolution ε i t = crossingFamily (if ε 0 then 1 else -1) i t := rfl

/-- The two pairs of circles form a complete resolution of the two circles meeting in a
point. -/
theorem isUnsignedResolution_crossingResolution : crossingCircles.IsUnsignedResolution crossingResolution :=
  isUnfolding_crossingFamily.isUnsignedResolution

/-- The resolution named `false` of the two circles meeting in a point is the Hopf link. -/
theorem crossingResolution_false : crossingResolution (fun _ => false) = hopfLink := by
  refine Link.ext fun i t => ?_
  show crossingFamily (-1) i t = hopfCurve i t
  rw [crossingFamily_neg_one]

end Vassiliev

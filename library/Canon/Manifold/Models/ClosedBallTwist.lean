/-
The twist of the closed disc about a circle parallel to its boundary.
-/
import Canon.Manifold.Models.ClosedBallOrientation
import Canon.Lemmas.Manifold.CollaredDomain
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The twist of the closed disc

On the closed unit disc `Manifold.ClosedBall 2` the twist by `s` turns rotates the circle of
radius `r` about the origin by the angle `2π s ρ(r²)`, where the smooth profile `ρ` is `1` for
`r² ≤ 1 / 3` and `0` for `r² ≥ 2 / 3`: the inner disc is rotated by `s` turns and a collar of
the boundary circle stays fixed.  The twists form a one-parameter group of diffeomorphisms of
the disc that fix the boundary pointwise and preserve every orientation, so each of them is
joined to the identity through such diffeomorphisms.

* `Manifold.ClosedBallTwist.twist s`: the twist, a self-homeomorphism of the closed disc.
* `Manifold.ClosedBallTwist.contMDiff_twist_joint`: the twist is smooth in the number of turns and the
  point together.
* `Manifold.ClosedBallTwist.twist_apply_of_mem_boundary`: every twist fixes the boundary pointwise.
* `Manifold.ClosedBallTwist.planeTwist_one_of_eq`: the twist by one turn is the half turn on the circle
  of radius `1 / √2`, so it is not the identity.
* `Manifold.ClosedBallTwist.twist_preserves`: a twist preserves every orientation of the disc.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold.ClosedBallTwist

open Manifold

/-- The angle profile of the twist of the disc: a smooth function of the point `v` of the
plane that is `1` for `‖v‖² ≤ 1 / 3` and `0` for `‖v‖² ≥ 2 / 3`. -/
def profile (v : EuclideanSpace ℝ (Fin 2)) : ℝ := Real.smoothTransition (2 - 3 * ‖v‖ ^ 2)

/-- The profile is `1` on the disc `‖v‖² ≤ 1 / 3`. -/
theorem profile_of_le {v : EuclideanSpace ℝ (Fin 2)} (h : ‖v‖ ^ 2 ≤ 1 / 3) : profile v = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The profile vanishes outside the disc `‖v‖² < 2 / 3`. -/
theorem profile_of_ge {v : EuclideanSpace ℝ (Fin 2)} (h : 2 / 3 ≤ ‖v‖ ^ 2) : profile v = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The profile is a smooth function on the plane. -/
theorem contDiff_profile : ContDiff ℝ ∞ profile :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))

/-- The rotation of the plane by the angle `θ` about the origin. -/
def rot (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1]

/-- Rotations preserve the norm. -/
theorem norm_rot (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ‖rot θ v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, rot]
  simp
  linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.sin_sq_add_cos_sq θ

/-- Rotations compose by adding the angles. -/
theorem rot_add (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : rot (a + b) v = rot a (rot b v) := by
  ext i
  fin_cases i
  · simp [rot, Real.cos_add, Real.sin_add]
    ring
  · simp [rot, Real.cos_add, Real.sin_add]
    ring

/-- The rotation by the angle zero is the identity. -/
theorem rot_zero (v : EuclideanSpace ℝ (Fin 2)) : rot 0 v = v := by
  ext i
  fin_cases i <;> simp [rot]

/-- The twist of the plane by `s` turns: the point `v` is rotated by the angle `2π s` times the
profile at `v`. -/
def planeTwist (s : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  rot (2 * Real.pi * s * profile v) v

/-- The twist preserves the norm. -/
theorem norm_planeTwist (s : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ‖planeTwist s v‖ = ‖v‖ :=
  norm_rot _ _

/-- The twist preserves the profile. -/
theorem profile_planeTwist (s : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    profile (planeTwist s v) = profile v := by
  unfold profile
  rw [norm_planeTwist]

/-- Twists compose by adding the numbers of turns. -/
theorem planeTwist_add (s s' : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planeTwist (s + s') v = planeTwist s (planeTwist s' v) := by
  have h : planeTwist s (planeTwist s' v) =
      rot (2 * Real.pi * s * profile v) (rot (2 * Real.pi * s' * profile v) v) := by
    change rot (2 * Real.pi * s * profile (planeTwist s' v)) (planeTwist s' v) = _
    rw [profile_planeTwist]
    rfl
  rw [h, ← rot_add]
  unfold planeTwist
  congr 1
  ring

/-- The twist by no turn is the identity. -/
theorem planeTwist_zero (v : EuclideanSpace ℝ (Fin 2)) : planeTwist 0 v = v := by
  unfold planeTwist
  rw [mul_zero, zero_mul, rot_zero]

/-- Outside the disc `‖v‖² < 2 / 3` every twist is the identity. -/
theorem planeTwist_of_ge (s : ℝ) {v : EuclideanSpace ℝ (Fin 2)} (h : 2 / 3 ≤ ‖v‖ ^ 2) :
    planeTwist s v = v := by
  unfold planeTwist
  rw [profile_of_ge h, mul_zero, rot_zero]

/-- On the disc `‖v‖² ≤ 1 / 3` the twist by `s` turns is the rotation by the angle `2π s`. -/
theorem planeTwist_of_le (s : ℝ) {v : EuclideanSpace ℝ (Fin 2)} (h : ‖v‖ ^ 2 ≤ 1 / 3) :
    planeTwist s v = rot (2 * Real.pi * s) v := by
  unfold planeTwist
  rw [profile_of_le h, mul_one]

/-- On the circle `‖v‖² = 1 / 2` the twist by one turn is the half turn `v ↦ -v`. -/
theorem planeTwist_one_of_eq {v : EuclideanSpace ℝ (Fin 2)} (h : ‖v‖ ^ 2 = 1 / 2) :
    planeTwist 1 v = -v := by
  have hp : profile v = 1 / 2 := by
    unfold profile
    rw [h, show (2 : ℝ) - 3 * (1 / 2) = 1 / 2 by norm_num, Real.smoothTransition_half]
  unfold planeTwist
  rw [hp, show 2 * Real.pi * 1 * (1 / 2) = Real.pi by ring]
  ext i
  fin_cases i <;> simp [rot]

/-- The twist of the plane is smooth in the number of turns and the point together. -/
theorem contDiff_planeTwist :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => planeTwist p.1 p.2 := by
  rw [contDiff_euclidean]
  have h0 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
  have h1 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  have ha : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
      2 * Real.pi * p.1 * profile p.2 :=
    (contDiff_const.mul contDiff_fst).mul (contDiff_profile.comp contDiff_snd)
  have hc : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
      Real.cos (2 * Real.pi * p.1 * profile p.2) := Real.contDiff_cos.comp ha
  have hs : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
      Real.sin (2 * Real.pi * p.1 * profile p.2) := Real.contDiff_sin.comp ha
  intro i
  fin_cases i
  · simpa [planeTwist, rot] using (hc.mul h0).sub (hs.mul h1)
  · simpa [planeTwist, rot] using (hs.mul h0).add (hc.mul h1)

/-- The twist of the closed unit disc by `s` turns: the circle of radius `r` is rotated by the
angle `2π s` times the profile, so the inner disc `r² ≤ 1 / 3` is rotated by `s` full turns and
the collar `r² ≥ 2 / 3` of the boundary circle is left fixed. -/
def twist (s : ℝ) : ClosedBall 2 ≃ₜ ClosedBall 2 where
  toFun x := ClosedBall.mk (planeTwist s x.val) (by rw [norm_planeTwist]; exact x.norm_val_le)
  invFun x := ClosedBall.mk (planeTwist (-s) x.val)
    (by rw [norm_planeTwist]; exact x.norm_val_le)
  left_inv x := ClosedBall.ext (by
    rw [ClosedBall.val_mk, ClosedBall.val_mk, ← planeTwist_add, neg_add_cancel, planeTwist_zero])
  right_inv x := ClosedBall.ext (by
    rw [ClosedBall.val_mk, ClosedBall.val_mk, ← planeTwist_add, add_neg_cancel, planeTwist_zero])
  continuous_toFun := Continuous.subtype_mk
    (contDiff_planeTwist.continuous.comp (continuous_const.prodMk ClosedBall.continuous_val)) _
  continuous_invFun := Continuous.subtype_mk
    (contDiff_planeTwist.continuous.comp (continuous_const.prodMk ClosedBall.continuous_val)) _

/-- The formula for the twist. -/
theorem twist_val (s : ℝ) (x : ClosedBall 2) : (twist s x).val = planeTwist s x.val := rfl

/-- The twist by no turn is the identity. -/
theorem twist_zero : twist 0 = 1 :=
  Homeomorph.ext fun _ => ClosedBall.ext (planeTwist_zero _)

/-- Twists compose by adding the numbers of turns. -/
theorem twist_add (s s' : ℝ) : twist (s + s') = twist s * twist s' :=
  Homeomorph.ext fun _ => ClosedBall.ext (planeTwist_add s s' _)

/-- The inverse of a twist is the opposite twist. -/
theorem twist_symm (s : ℝ) : (twist s).symm = twist (-s) :=
  Homeomorph.ext fun _ => rfl

/-- The twist is smooth in the number of turns and the point together. -/
theorem contMDiff_twist_joint :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun p : ℝ × ClosedBall 2 => twist p.1 p.2) := by
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞
      fun p : ℝ × ClosedBall 2 => (p.1, p.2.val) :=
    contMDiff_fst.prodMk_space (ClosedBall.contMDiff_val.comp contMDiff_snd)
  have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      fun p : ℝ × ClosedBall 2 => planeTwist p.1 p.2.val := by
    have h := contDiff_planeTwist.comp_contMDiff h2
    exact h
  have h4 : ∀ p : ℝ × ClosedBall 2, ‖planeTwist p.1 p.2.val‖ ≤ 1 := fun p => by
    rw [norm_planeTwist]
    exact p.2.norm_val_le
  exact ClosedBall.contMDiff_mk (m := ⊤) h3 h4

/-- Each twist is a smooth map. -/
theorem contMDiff_twist (s : ℝ) : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (twist s) := by
  have h : ContMDiff (𝓡∂ 2) (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ∞ (fun p : ClosedBall 2 => (s, p)) :=
    contMDiff_const.prodMk contMDiff_id
  have h2 := contMDiff_twist_joint.comp h
  exact h2

/-- The inverse of each twist is a smooth map. -/
theorem contMDiff_twist_symm (s : ℝ) : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (twist s).symm := by
  rw [twist_symm]
  exact contMDiff_twist (-s)

/-- Every twist is the identity on the collar `‖x‖² ≥ 2 / 3` of the boundary circle. -/
theorem twist_apply_of_ge (s : ℝ) {x : ClosedBall 2} (h : 2 / 3 ≤ ‖x.val‖ ^ 2) :
    twist s x = x :=
  ClosedBall.ext (planeTwist_of_ge s h)

/-- Every twist fixes every boundary point of the disc. -/
theorem twist_apply_of_mem_boundary (s : ℝ) {x : ClosedBall 2}
    (hx : x ∈ (𝓡∂ 2).boundary (ClosedBall 2)) : twist s x = x := by
  rw [ClosedBall.boundary_eq] at hx
  have h : ‖x.val‖ = 1 := hx
  exact twist_apply_of_ge s (by rw [h]; norm_num)

/-- Near a boundary point of the disc every twist is the identity. -/
theorem twist_eventuallyEq_id (s : ℝ) {x : ClosedBall 2} (hx : ‖x.val‖ = 1) :
    twist s =ᶠ[nhds x] id := by
  have hopen : IsOpen {y : ClosedBall 2 | 2 / 3 < ‖y.val‖ ^ 2} :=
    isOpen_lt continuous_const ((continuous_norm.comp ClosedBall.continuous_val).pow 2)
  have hmem : x ∈ {y : ClosedBall 2 | 2 / 3 < ‖y.val‖ ^ 2} := by
    change 2 / 3 < ‖x.val‖ ^ 2
    rw [hx]
    norm_num
  filter_upwards [hopen.mem_nhds hmem] with y hy
  exact twist_apply_of_ge s (le_of_lt hy)

/-- A twist preserves every orientation of the disc: it is a diffeomorphism of a connected
manifold that is the identity near the boundary circle. -/
theorem twist_preserves (o : Manifold.Orientation (𝓡∂ 2) (ClosedBall 2)) (s : ℝ) :
    o.Preserves o (twist s) := by
  intro x
  have hd : ∀ (r : ℝ) (y : ClosedBall 2), MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (twist r) y :=
    fun r y => (contMDiff_twist r).mdifferentiableAt (by simp)
  have hinv : ∀ (r : ℝ) (y : ClosedBall 2), twist (-r) (twist r y) = y := by
    intro r y
    rw [← Homeomorph.mul_apply, ← twist_add, neg_add_cancel, twist_zero, Homeomorph.one_apply]
  have hbij : ∀ y, Function.Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (twist s) y) := fun y =>
    Manifold.bijective_mfderiv_of_inverse (g := twist (-s)) (hd s y) (hd (-s) _)
      (Filter.Eventually.of_forall fun y => hinv s y)
      (Filter.Eventually.of_forall fun y => by simpa using hinv (-s) y)
  let e : ClosedBall 2 := ClosedBall.mk (EuclideanSpace.single 0 1) (by simp)
  have he : ‖e.val‖ = 1 := by simp [e, ClosedBall.val_mk]
  refine Manifold.Orientation.PreservesAt.of_isPreconnected (U := Set.univ) isPreconnected_univ
    (fun y _ => (contMDiff_twist s).contMDiffAt.of_le (by simp)) (fun y _ => hbij y)
    (Set.mem_univ e) ?_ (Set.mem_univ x)
  exact (Manifold.Orientation.preservesAt_id o _).congr_of_eventuallyEq
    (twist_eventuallyEq_id s he).symm

end Manifold.ClosedBallTwist

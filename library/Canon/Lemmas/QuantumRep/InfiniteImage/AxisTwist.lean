/-
The model of a disc twist: rotation of `ℝ³` about the first axis by an angle depending on the
first coordinate.
-/
import Canon.Lemmas.Surface.StandardSphereRotation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The model twist of three-space

A Dehn twist of a surface along a curve bounding a disc in a handlebody extends to the
handlebody as a *disc twist*.  Its model is the map `Surface.axisTwist θ` of `ℝ³` rotating the
plane `p 0 = t` about the first axis by the angle `θ t`: for an angle function `θ` going from
`0` to `2π` it is the identity off a slab, and on every round sphere about the origin it is the
Dehn twist along the circle in which the sphere meets the slab.

## Main definitions and statements

* `Surface.axisTwist θ`: the twist; `Surface.axisTwist_neg_axisTwist`: its inverse is the twist
  by the opposite angles; `Surface.contDiff_axisTwist`: it is smooth when `θ` is.
* `Surface.twistAngle a`: a smooth angle function, `0` on `(-∞, -a]` and `2π` on `[a, ∞)`.
* `Surface.twistBall δ r`: the part `|p 0| < δ` of the ball `‖p‖² < r`, a convex open set
  preserved by the twists.
* `Surface.coordCycle`: the cyclic permutation `(p₀, p₁, p₂) ↦ (p₁, p₂, p₀)` of the
  coordinates, an isometry carrying the second axis to the first.
-/

open scoped ContDiff

noncomputable section

namespace Surface

/-- The twist of `ℝ³` about the first axis with angle function `θ`: the point `p` is rotated
about the first axis by the angle `θ (p 0)`, by the right-hand rule. -/
def axisTwist (θ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  rotAxis (θ (p 0)) p

/-- The twist about the first axis in coordinates: the first coordinate is kept and the other two
are rotated by the angle `θ (p 0)`. -/
theorem axisTwist_apply (θ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    axisTwist θ p = !₂[p 0, Real.cos (θ (p 0)) * p 1 - Real.sin (θ (p 0)) * p 2,
      Real.sin (θ (p 0)) * p 1 + Real.cos (θ (p 0)) * p 2] :=
  rfl

/-- The twist keeps the first coordinate. -/
@[simp]
theorem axisTwist_apply_zero (θ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    axisTwist θ p 0 = p 0 := by
  simp [axisTwist_apply]

/-- The twist keeps the distance to the origin. -/
@[simp]
theorem norm_axisTwist (θ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ‖axisTwist θ p‖ = ‖p‖ :=
  (rotAxis (θ (p 0))).norm_map p

/-- The twist by the opposite angles undoes the twist. -/
theorem axisTwist_neg_axisTwist (θ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    axisTwist (fun t => -θ t) (axisTwist θ p) = p := by
  unfold axisTwist
  rw [show (rotAxis (θ (p 0)) p) 0 = p 0 from axisTwist_apply_zero θ p]
  show rotAxisLinear (-θ (p 0)) (rotAxisLinear (θ (p 0)) p) = p
  rw [← LinearMap.comp_apply, rotAxisLinear_comp, neg_add_cancel, rotAxisLinear_zero]
  rfl

/-- The twist undoes the twist by the opposite angles. -/
theorem axisTwist_axisTwist_neg (θ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    axisTwist θ (axisTwist (fun t => -θ t) p) = p := by
  have h := axisTwist_neg_axisTwist (fun t => -θ t) p
  simpa using h

/-- Where the angle is `0`, the twist fixes the point. -/
theorem axisTwist_of_eq_zero {θ : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 3)} (h : θ (p 0) = 0) :
    axisTwist θ p = p := by
  ext i
  fin_cases i <;> simp [axisTwist_apply, h]

/-- Where the angle is a full turn, the twist fixes the point. -/
theorem axisTwist_of_eq_two_pi {θ : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : θ (p 0) = 2 * Real.pi) : axisTwist θ p = p := by
  ext i
  fin_cases i <;> simp [axisTwist_apply, h]

/-- The twist with a smooth angle function is smooth. -/
theorem contDiff_axisTwist {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) : ContDiff ℝ ∞ (axisTwist θ) := by
  rw [contDiff_euclidean]
  have h0 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hc : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => Real.cos (θ (p 0)) :=
    Real.contDiff_cos.comp (hθ.comp h0)
  have hs : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => Real.sin (θ (p 0)) :=
    Real.contDiff_sin.comp (hθ.comp h0)
  intro i
  fin_cases i
  · simpa [axisTwist_apply] using h0
  · simpa [axisTwist_apply] using (hc.mul h1).sub (hs.mul h2)
  · simpa [axisTwist_apply] using (hs.mul h1).add (hc.mul h2)

/-- A smooth angle function for a full twist of width `2 a`: it is `0` on `(-∞, -a]` and `2π` on
`[a, ∞)`. -/
def twistAngle (a t : ℝ) : ℝ :=
  2 * Real.pi * Real.smoothTransition ((t + a) / (2 * a))

/-- The angle function of a full twist is smooth. -/
theorem contDiff_twistAngle (a : ℝ) : ContDiff ℝ ∞ (twistAngle a) := by
  unfold twistAngle
  exact contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const _))

/-- The angle of a full twist of width `2 a` is `0` on `(-∞, -a]`. -/
theorem twistAngle_of_le {a t : ℝ} (ha : 0 < a) (h : t ≤ -a) : twistAngle a t = 0 := by
  unfold twistAngle
  rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- The angle of a full twist of width `2 a` is a full turn on `[a, ∞)`. -/
theorem twistAngle_of_ge {a t : ℝ} (ha : 0 < a) (h : a ≤ t) : twistAngle a t = 2 * Real.pi := by
  unfold twistAngle
  rw [Real.smoothTransition.one_of_one_le, mul_one]
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- The twist with angle function `twistAngle a` fixes the points off the slab `|p 0| < a`. -/
theorem axisTwist_twistAngle_of_le {a : ℝ} (ha : 0 < a) {p : EuclideanSpace ℝ (Fin 3)}
    (h : a ≤ |p 0|) : axisTwist (twistAngle a) p = p := by
  rcases le_abs.1 h with h1 | h1
  · exact axisTwist_of_eq_two_pi (twistAngle_of_ge ha h1)
  · exact axisTwist_of_eq_zero (twistAngle_of_le ha (by linarith))

/-- The same for the inverse twist. -/
theorem axisTwist_neg_twistAngle_of_le {a : ℝ} (ha : 0 < a) {p : EuclideanSpace ℝ (Fin 3)}
    (h : a ≤ |p 0|) : axisTwist (fun t => -twistAngle a t) p = p := by
  have h1 := axisTwist_neg_axisTwist (twistAngle a) p
  rwa [axisTwist_twistAngle_of_le ha h] at h1

/-- The part `|p 0| < δ` of the ball of squared radius `r` about the origin of `ℝ³`. -/
def twistBall (δ r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p 0| < δ ∧ ‖p‖ ^ 2 < r}

/-- The slab of a ball is open. -/
theorem isOpen_twistBall (δ r : ℝ) : IsOpen (twistBall δ r) :=
  (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.abs) continuous_const).inter
    (isOpen_lt (continuous_norm.pow 2) continuous_const)

/-- The slab of a ball is convex. -/
theorem convex_twistBall (δ r : ℝ) : Convex ℝ (twistBall δ r) := by
  have h1 : Convex ℝ {p : EuclideanSpace ℝ (Fin 3) | |p 0| < δ} := by
    have h : {p : EuclideanSpace ℝ (Fin 3) | |p 0| < δ} =
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) ⁻¹' Set.Ioo (-δ) δ := by
      ext p
      simp [abs_lt]
    rw [h]
    exact (convex_Ioo _ _).is_linear_preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap.isLinear
  have h2 : Convex ℝ {p : EuclideanSpace ℝ (Fin 3) | ‖p‖ ^ 2 < r} := by
    rcases lt_or_ge 0 r with hr | hr
    · have h : {p : EuclideanSpace ℝ (Fin 3) | ‖p‖ ^ 2 < r} = Metric.ball 0 (√r) := by
        ext p
        rw [Set.mem_ofPred_eq, mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg p)]
      rw [h]
      exact convex_ball 0 _
    · have h : {p : EuclideanSpace ℝ (Fin 3) | ‖p‖ ^ 2 < r} = ∅ := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact hr.trans (sq_nonneg _)
      rw [h]
      exact convex_empty
  exact h1.inter h2

/-- The twists preserve the sets `twistBall δ r`. -/
theorem axisTwist_mem_twistBall (θ : ℝ → ℝ) {δ r : ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : p ∈ twistBall δ r) : axisTwist θ p ∈ twistBall δ r := by
  unfold twistBall at h ⊢
  rw [Set.mem_ofPred_eq, axisTwist_apply_zero, norm_axisTwist]
  exact h

/-- The cyclic permutation `(p₀, p₁, p₂) ↦ (p₁, p₂, p₀)` of the coordinates of `ℝ³`. -/
def coordCycle : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 3).symm

/-- The coordinates of the image of a point under the cyclic permutation of the coordinates. -/
@[simp]
theorem coordCycle_apply (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    coordCycle p i = p (finRotate 3 i) := rfl

/-- The coordinates of the image of a point under the inverse of the cyclic permutation of the
coordinates. -/
@[simp]
theorem coordCycle_symm_apply (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    coordCycle.symm p i = p ((finRotate 3).symm i) := by
  unfold coordCycle
  rw [LinearIsometryEquiv.piLpCongrLeft_symm]
  rfl

/-- The first coordinate after the cyclic permutation is the second coordinate. -/
theorem coordCycle_apply_zero (p : EuclideanSpace ℝ (Fin 3)) : coordCycle p 0 = p 1 := rfl

/-- The second coordinate after the inverse cyclic permutation is the first coordinate. -/
theorem coordCycle_symm_apply_one (p : EuclideanSpace ℝ (Fin 3)) :
    coordCycle.symm p 1 = p 0 := by
  rw [coordCycle_symm_apply]
  rfl

end Surface

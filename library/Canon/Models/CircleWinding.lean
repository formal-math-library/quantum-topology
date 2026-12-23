import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Homotopy.Lifting

open Real Set unitInterval

noncomputable section

namespace CircleWinding

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The rotation of `ℝ²` by a quarter turn, `(x, y) ↦ (-y, x)`. -/
def perp : E2 →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (-w 1) • EuclideanSpace.single 0 1 + (w 0) • EuclideanSpace.single 1 1
      map_add' := fun v w => by
        ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun a w => by
        ext i; fin_cases i <;> simp }

/-- The first coordinate of `perp w` is `-w₁`. -/
@[simp] lemma perp_zero (w : E2) : perp w 0 = -w 1 := by simp [perp]

/-- The second coordinate of `perp w` is `w₀`. -/
@[simp] lemma perp_one (w : E2) : perp w 1 = w 0 := by simp [perp]

/-- The rotation of `ℝ²` by the angle `a` about the point `c`: `q ↦ c + R(a)(q - c)`. -/
def rotAbout (c : E2) (a : ℝ) (q : E2) : E2 := c + cos a • (q - c) + sin a • perp (q - c)

/-- The first coordinate of a rotated point. -/
@[simp] lemma rotAbout_zero (c : E2) (a : ℝ) (q : E2) :
    rotAbout c a q 0 = c 0 + cos a * (q 0 - c 0) - sin a * (q 1 - c 1) := by
  simp [rotAbout]; ring

/-- The second coordinate of a rotated point. -/
@[simp] lemma rotAbout_one (c : E2) (a : ℝ) (q : E2) :
    rotAbout c a q 1 = c 1 + sin a * (q 0 - c 0) + cos a * (q 1 - c 1) := by
  simp [rotAbout]; ring

/-- Two vectors of `ℝ²` with the same coordinates are equal. -/
lemma vec_ext {v w : E2} (h0 : v 0 = w 0) (h1 : v 1 = w 1) : v = w := by
  ext i; fin_cases i <;> assumption

/-- Rotations about `c` keep the distance to `c`. -/
lemma rotAbout_sq (c : E2) (a : ℝ) (q : E2) :
    (rotAbout c a q 0 - c 0) ^ 2 + (rotAbout c a q 1 - c 1) ^ 2 =
      (q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2 := by
  simp only [rotAbout_zero, rotAbout_one]
  linear_combination ((q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2) * sin_sq_add_cos_sq a

/-- The rotation by `-a` undoes the rotation by `a`. -/
lemma rotAbout_neg_rotAbout (c : E2) (a : ℝ) (q : E2) : rotAbout c (-a) (rotAbout c a q) = q := by
  refine vec_ext ?_ ?_ <;> simp only [rotAbout_zero, rotAbout_one, cos_neg, sin_neg]
  · linear_combination (q 0 - c 0) * sin_sq_add_cos_sq a
  · linear_combination (q 1 - c 1) * sin_sq_add_cos_sq a

/-- The rotation by `a` undoes the rotation by `-a`. -/
lemma rotAbout_rotAbout_neg (c : E2) (a : ℝ) (q : E2) : rotAbout c a (rotAbout c (-a) q) = q := by
  simpa using rotAbout_neg_rotAbout c (-a) q

/-- The rotation by the angle `0` is the identity. -/
@[simp] lemma rotAbout_angle_zero (c q : E2) : rotAbout c 0 q = q := by
  simp [rotAbout]

/-- The rotation by a multiple `2πk` of a full turn is the identity. -/
lemma rotAbout_int_mul_two_pi (c q : E2) (k : ℤ) : rotAbout c (k * (2 * π)) q = q := by
  simp [rotAbout, cos_int_mul_two_pi, sin_periodic.int_mul_eq]

/-- The derivative of `(t, q) ↦ rotAbout c (k t) q` at `(t, q)`:
`(α, w) ↦ R(kt) w + kα · perp (rotAbout c (k t) q - c)`. -/
def dRot (c : E2) (k : ℝ) (p : ℝ × E2) : ℝ × E2 →L[ℝ] E2 :=
  cos (k * p.1) • ContinuousLinearMap.snd ℝ ℝ E2 +
    sin (k * p.1) • perp.comp (ContinuousLinearMap.snd ℝ ℝ E2) +
      (k • ContinuousLinearMap.fst ℝ ℝ E2).smulRight (perp (rotAbout c (k * p.1) p.2 - c))

/-- The value of `dRot` on a vector. -/
lemma dRot_apply (c : E2) (k : ℝ) (p v : ℝ × E2) :
    dRot c k p v = cos (k * p.1) • v.2 + sin (k * p.1) • perp v.2 +
      (k * v.1) • perp (rotAbout c (k * p.1) p.2 - c) := by
  simp [dRot]

/-- `(t, q) ↦ rotAbout c (k t) q` has derivative `dRot c k p` at `p`. -/
theorem hasFDerivAt_rotAbout (c : E2) (k : ℝ) (p : ℝ × E2) :
    HasFDerivAt (fun p : ℝ × E2 => rotAbout c (k * p.1) p.2) (dRot c k p) p := by
  have ha : HasFDerivAt (fun p : ℝ × E2 => k * p.1) (k • ContinuousLinearMap.fst ℝ ℝ E2) p := by
    simpa using (hasFDerivAt_fst (p := p)).const_mul k
  have hq : HasFDerivAt (fun p : ℝ × E2 => p.2 - c) (ContinuousLinearMap.snd ℝ ℝ E2) p :=
    hasFDerivAt_snd.sub_const c
  have h1 := ((hasDerivAt_cos (k * p.1)).comp_hasFDerivAt p ha).smul hq
  have h2 := ((hasDerivAt_sin (k * p.1)).comp_hasFDerivAt p ha).smul
    (perp.hasFDerivAt.comp p hq)
  refine ((((h1.add h2).const_add c).congr_fderiv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p => ?_))
  · refine ContinuousLinearMap.ext fun v => vec_ext ?_ ?_
    · simp [dRot]; ring
    · simp [dRot]; ring
  · simp [rotAbout, add_assoc]

/-- `(t, q) ↦ rotAbout c (k t) q` is smooth. -/
theorem contDiff_rotAbout (c : E2) (k : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × E2 => rotAbout c (k * p.1) p.2) := by
  unfold rotAbout
  have : ContDiff ℝ ⊤ (perp : E2 → E2) := perp.contDiff
  fun_prop

/-- On a tangent vector `β perp (q - c)` of the circle through `q`, and time speed `α`, the
derivative is `(kα + β) perp (rotAbout c (k t) q - c)`, tangent to the circle at the image. -/
theorem dRot_apply_perp (c : E2) (k : ℝ) (p : ℝ × E2) (α β : ℝ) :
    dRot c k p (α, β • perp (p.2 - c)) = (k * α + β) • perp (rotAbout c (k * p.1) p.2 - c) := by
  rw [dRot_apply]
  refine vec_ext ?_ ?_
  · simp; ring
  · simp; ring

/-- The point of `ℂ` with coordinates `q - c`. -/
def toC (c q : E2) : ℂ := ((q 0 - c 0 : ℝ) : ℂ) + ((q 1 - c 1 : ℝ) : ℂ) * Complex.I

/-- `q ↦ q - c ∈ ℂ` is continuous. -/
lemma continuous_toC (c : E2) : Continuous (toC c) := by
  unfold toC
  have h0 : Continuous fun q : E2 => q 0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
  have h1 : Continuous fun q : E2 => q 1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  fun_prop

/-- A point at distance `1` from `c` goes to the unit circle of `ℂ`. -/
lemma toC_mem {c q : E2} (h : (q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2 = 1) :
    toC c q ∈ Submonoid.unitSphere ℂ := by
  rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
    Complex.norm_def, Real.sqrt_eq_one]
  simp only [toC, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.mul_im]
  linear_combination h

/-- The loop `t ↦ c + R(2πt)(p - c)` in the unit circle about `c` is not homotopic rel end
points, inside that circle, to the constant path at `p`: it winds once around `c`. -/
theorem not_homotopic_rotation (c p : E2) (hp : (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 = 1) :
    ¬ ∃ F : I × I → E2, Continuous F ∧
      (∀ x, (F x 0 - c 0) ^ 2 + (F x 1 - c 1) ^ 2 = 1) ∧ (∀ t, F (0, t) = p) ∧
      (∀ t, F (1, t) = rotAbout c (2 * π * t) p) ∧ ∀ s, F (s, 0) = p ∧ F (s, 1) = p := by
  rintro ⟨F, hF, hc, h0, h1, he⟩
  let u : Circle := ⟨toC c p, toC_mem hp⟩
  set e : ℝ := Complex.arg u
  have hu : Circle.exp e = u := Circle.exp_arg u
  let Γ : C(I × I, Circle) :=
    ⟨fun x => ⟨toC c (F x), toC_mem (hc x)⟩, ((continuous_toC c).comp hF).subtype_mk _⟩
  have hΓ : ∀ x, F x = p → Γ x = Circle.exp e := fun x hx => by
    rw [hu]; exact Circle.ext (show toC c (F x) = toC c p by rw [hx])
  let γ₀ : C(I, Circle) := ContinuousMap.const I (Circle.exp e)
  let γ₁ : C(I, Circle) := ⟨fun t => Circle.exp (e + 2 * π * t), by fun_prop⟩
  let H : γ₀.HomotopyRel γ₁ {0, 1} :=
    { toFun := Γ
      continuous_toFun := Γ.continuous
      map_zero_left := fun t => hΓ _ (h0 t)
      map_one_left := fun t => by
        refine Circle.ext ?_
        change toC c (F (1, t)) = ((Circle.exp (e + 2 * π * t) : Circle) : ℂ)
        rw [h1 t, Circle.exp_add, Circle.coe_mul, hu, Circle.coe_exp, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        change toC c _ = toC c p * _
        simp only [toC, Complex.ext_iff, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im,
          rotAbout_zero, rotAbout_one]
        constructor <;> ring
      prop' := fun s x hx => by
        rcases hx with rfl | hx
        · exact hΓ _ (he s).1
        · rw [Set.mem_singleton_iff] at hx; subst hx; exact hΓ _ (he s).2 }
  have key := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel ⟨H⟩ e rfl
    (by simp [γ₁])
  have l0 : Circle.isCoveringMap_exp.liftPath γ₀ e rfl = ContinuousMap.const I e :=
    Circle.isCoveringMap_exp.liftPath_const rfl
  have l1 : (fun t : I => e + 2 * π * t) = Circle.isCoveringMap_exp.liftPath γ₁ e (by simp [γ₁]) :=
    (Circle.isCoveringMap_exp.eq_liftPath_iff _).2 ⟨by fun_prop, rfl, by simp⟩
  rw [l0, ← l1] at key
  simp only [ContinuousMap.const_apply, Set.Icc.coe_one, mul_one] at key
  linarith [pi_pos]

end CircleWinding

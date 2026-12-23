/-
The three-sphere as the boundary of an irrational ellipsoid.
-/
import Canon.EmbeddedContact.Homology
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Manifold3.Contact.Sanity
import Canon.Manifold3.ReebOrbit.Sanity

/-!
# The irrational ellipsoid

The boundary of an ellipsoid in `ℂ²` is read on the unit sphere: the standard contact form is
divided by `|z|² + c |w|²`.  The Reeb flow turns the first plane at speed one and the second at
speed `c`.  For irrational `c` the only closed orbits are the great circles in the two planes, both
are elliptic, and no multiple of them is degenerate.  So the orbit sets are the pairs of
multiplicities.

## Main definitions

* `Supplements.EllipsoidSphere.form c`: the contact form.
* `Supplements.EllipsoidSphere.generatorEquiv`: the generators of the embedded contact complex.

## Main results

* `Supplements.EllipsoidSphere.reebOrbits_form`: the two closed orbits.
* `Supplements.EllipsoidSphere.isNondegenerateReeb_form`: the dynamics are nondegenerate.
* `Supplements.EllipsoidSphere.not_isHyperbolicOrbit`: no closed orbit is hyperbolic.
-/

noncomputable section

namespace Supplements.EllipsoidSphere

open scoped Manifold ContDiff
open Set Manifold Manifold3 Manifold3.ContactSanity

variable {c : ℝ}

/-! ### The contact form and its flow -/

/-- The function `y₀² + y₁² + c (y₂² + y₃²)` on four-space. -/
def weight (c : ℝ) (y : E4) : ℝ := y 0 ^ 2 + y 1 ^ 2 + c * (y 2 ^ 2 + y 3 ^ 2)

/-- The contact form of the boundary of an ellipsoid, read on the unit sphere. -/
def form (c : ℝ) : (x : S3) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
  fun x => (weight c x)⁻¹ • ContactSanity.sphereForm x

/-- The function is positive on the sphere. -/
theorem weight_pos (hc : 0 < c) (x : S3) : 0 < weight c x := by
  have hs := sum_sq_of_mem_sphere_fin_four x
  have h0 := add_nonneg (sq_nonneg ((x : E4) 0)) (sq_nonneg ((x : E4) 1))
  have h2 := add_nonneg (sq_nonneg ((x : E4) 2)) (sq_nonneg ((x : E4) 3))
  unfold weight
  rcases h2.eq_or_lt with h | h
  · rw [← h, mul_zero]
    linarith
  · exact add_pos_of_nonneg_of_pos h0 (mul_pos hc h)

/-- The inclusion of the sphere is smooth. -/
theorem contMDiff_val : ContMDiff (𝓡 3) 𝓘(ℝ, E4) ∞ (Subtype.val : S3 → E4) :=
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  contMDiff_coe_sphere

/-- The factor of the form is smooth. -/
theorem contMDiff_weight_inv (hc : 0 < c) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x : S3 => (weight c x)⁻¹ := fun x =>
  have h : ContDiff ℝ ∞ (weight c) := by unfold weight; fun_prop
  ContMDiffAt.comp (g := fun y => (weight c y)⁻¹) x
    (h.contDiffAt.inv (weight_pos hc x).ne').contMDiffAt (contMDiff_val x)

/-- **The form is a positive contact form.** -/
theorem isContactForm_form (hc : 0 < c) : IsContactForm (Manifold.sphereOrientation 3) (form c) :=
  isContactForm_fun_smul (contMDiff_weight_inv hc) (fun x => inv_pos.2 (weight_pos hc x))
    isContactForm_sphereForm

/-- The flow that turns the two planes, the second one `c` times as fast as the first. -/
def flow (c t : ℝ) (x : S3) : S3 :=
  ⟨rotatePlanes t (c * t) x, by
    rw [mem_sphere_zero_iff_norm, norm_rotatePlanes, mem_sphere_zero_iff_norm.1 x.2]⟩

/-- The rotations depend smoothly on the time and the point. -/
theorem contDiff_rotate (c : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × E4 => rotatePlanes q.1 (c * q.1) q.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [rotatePlanes] <;> fun_prop

/-- The flow is smooth. -/
theorem contMDiff_flow (c : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => flow c q.1 q.2 := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, E4) ∞
      ((fun q : ℝ × E4 => rotatePlanes q.1 (c * q.1) q.2) ∘ fun q : ℝ × S3 => (q.1, (q.2 : E4))) :=
    (contDiff_rotate c).contMDiff.comp
      (contMDiff_fst.prodMk_space (contMDiff_val.comp contMDiff_snd))
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  exact ContMDiff.codRestrict_sphere (n := 3) h fun q => (flow c q.1 q.2).2

/-- The velocity of the flow at a point of four-space. -/
def reeb (c : ℝ) (y : E4) : E4 := !₂[-y 1, y 0, -(c * y 3), c * y 2]

/-- The derivative of the factor of the form. -/
theorem mfderiv_weight_inv (hc : 0 < c) (x : S3) (v : TangentSpace (𝓡 3) x) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x : S3 => (weight c x)⁻¹) x v =
      -(2 * ((x : E4) 0 * img x v 0 + (x : E4) 1 * img x v 1 +
        c * ((x : E4) 2 * img x v 2 + (x : E4) 3 * img x v 3))) / weight c x ^ 2 := by
  have hw : HasFDerivAt (weight c)
      ((2 * (x : E4) 0) • (EuclideanSpace.proj (0 : Fin 4) : E4 →L[ℝ] ℝ) +
      (2 * (x : E4) 1) • (EuclideanSpace.proj (1 : Fin 4) : E4 →L[ℝ] ℝ) +
      c • ((2 * (x : E4) 2) • (EuclideanSpace.proj (2 : Fin 4) : E4 →L[ℝ] ℝ) +
        (2 * (x : E4) 3) • (EuclideanSpace.proj (3 : Fin 4) : E4 →L[ℝ] ℝ))) (x : E4) := by
    have h (i : Fin 4) : HasFDerivAt (fun y : E4 => y i ^ 2)
        ((2 * (x : E4) i) • (EuclideanSpace.proj i : E4 →L[ℝ] ℝ)) (x : E4) := by
      have := (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).hasFDerivAt (x := (x : E4)) |>.pow 2
      simpa using this
    exact ((h 0).add (h 1)).add (((h 2).add (h 3)).const_smul c)
  have hinv := (hasDerivAt_inv (weight_pos hc x).ne').comp_hasFDerivAt (x : E4) hw
  have hval : HasMFDerivAt (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) x
      (mfderiv (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) x) :=
    (contMDiff_val.mdifferentiable (by simp) x).hasMFDerivAt
  have h := (HasMFDerivAt.comp x hinv.hasMFDerivAt hval).mfderiv
  refine (DFunLike.congr_fun h v).trans ?_
  show (-(weight c x ^ 2)⁻¹ • _ : E4 →L[ℝ] ℝ) (img x v) = _
  simp
  ring

/-- The velocity of the flow is the Reeb vector. -/
theorem isReebVector_of_img (hc : 0 < c) {x : S3} {v : TangentSpace (𝓡 3) x}
    (h : img x v = reeb c x) : IsReebVector (form c) x v := by
  have hw := (weight_pos hc x).ne'
  have hi (i : Fin 4) : img x v i = reeb c x i := by rw [h]
  have h0 : img x v 0 = -(x : E4) 1 := hi 0
  have h1 : img x v 1 = (x : E4) 0 := hi 1
  have h2 : img x v 2 = -(c * (x : E4) 3) := hi 2
  have h3 : img x v 3 = c * (x : E4) 2 := hi 3
  refine ⟨?_, fun w => ?_⟩
  · show (weight c x)⁻¹ * sphereForm x (fun _ => v) = 1
    rw [sphereForm_apply x v _ rfl, h0, h1, h2, h3]
    field_simp
    unfold weight
    ring
  · show Manifold.extDeriv (𝓡 3) (fun x : S3 => (weight c x)⁻¹ • ContactSanity.sphereForm x) x
      ![v, w] = 0
    rw [extDeriv_fun_smul (contMDiff_weight_inv hc) isContactForm_sphereForm.1]
    have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun x : S3 => (weight c x)⁻¹) x :=
      (contMDiff_weight_inv hc).mdifferentiable (by simp) x
    simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, wedgeOne_apply_one, ContinuousLinearMap.mul_apply',
      smul_eq_mul]
    rw [differential_apply hd, differential_apply hd, mfderiv_weight_inv hc, mfderiv_weight_inv hc,
      extDeriv_sphereForm, sphereForm_apply x v ![v] rfl, sphereForm_apply x w ![w] rfl, h0, h1,
      h2, h3]
    field_simp
    unfold weight
    ring

/-- The velocity of a curve in the sphere, read in four-space. -/
theorem img_mfderiv {γ : ℝ → S3} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ t) {w : E4}
    (h : HasDerivAt (fun t => (γ t : E4)) w t) :
    img (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)) = w := by
  have hval := (contMDiff_val.mdifferentiable (by simp) (γ t)).hasMFDerivAt
  have h1 := (HasMFDerivAt.comp t hval hγ.hasMFDerivAt).mfderiv
  have h2 := h.hasFDerivAt.hasMFDerivAt.mfderiv
  exact (DFunLike.congr_fun (h1.symm.trans h2) (1 : ℝ)).trans (one_smul ℝ w)

/-- The velocity of the rotations. -/
theorem hasDerivAt_rotate (c t : ℝ) (y : E4) :
    HasDerivAt (fun t => rotatePlanes t (c * t) y) (reeb c (rotatePlanes t (c * t) y)) t := by
  have hc : HasDerivAt (fun t => c * t) c t := by simpa using (hasDerivAt_id t).const_mul c
  have h1 := Real.hasDerivAt_cos t
  have h2 := Real.hasDerivAt_sin t
  have h3 := hc.cos
  have h4 := hc.sin
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    (f := fun t i => rotatePlanes t (c * t) y i) (hasDerivAt_pi.2 fun i => ?_)
  fin_cases i
  · refine ((h1.mul_const (y 0)).sub (h2.mul_const (y 1))).congr_deriv ?_
    simp [rotatePlanes]; ring
  · refine ((h2.mul_const (y 0)).add (h1.mul_const (y 1))).congr_deriv ?_
    simp [rotatePlanes]; ring
  · refine ((h3.mul_const (y 2)).sub (h4.mul_const (y 3))).congr_deriv ?_
    simp [rotatePlanes]; ring
  · refine ((h4.mul_const (y 2)).add (h3.mul_const (y 3))).congr_deriv ?_
    simp [rotatePlanes]; ring

/-- **The flow is the Reeb flow.** -/
theorem isReebFlow_flow (hc : 0 < c) : IsReebFlow (form c) (flow c) := by
  refine ⟨contMDiff_flow c, fun x => Subtype.ext ?_, fun x => ?_⟩
  · show rotatePlanes 0 (c * 0) (x : E4) = x
    rw [mul_zero, rotatePlanes_zero]
  · have h : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 3) fun t => flow c t x :=
      ((contMDiff_flow c).comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)
    exact ⟨h, fun t => isReebVector_of_img hc (img_mfderiv (h t) (hasDerivAt_rotate c t x))⟩

/-! ### Closed orbits -/

/-- The great circle of the first plane. -/
def firstCircle : Set S3 := {x | (x : E4) 2 = 0 ∧ (x : E4) 3 = 0}

/-- The great circle of the second plane. -/
def secondCircle : Set S3 := {x | (x : E4) 0 = 0 ∧ (x : E4) 1 = 0}

/-- A rotation of the plane that fixes a vector other than zero is the identity. -/
theorem cos_eq_one_of_fixed {θ a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0)
    (h1 : Real.cos θ * a - Real.sin θ * b = a) (h2 : Real.sin θ * a + Real.cos θ * b = b) :
    Real.cos θ = 1 := by
  have hp : 0 < a ^ 2 + b ^ 2 := by
    rcases h with h | h
    · exact add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg b)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (by positivity)
  have : (Real.cos θ - 1) * (a ^ 2 + b ^ 2) = 0 := by linear_combination a * h1 + b * h2
  linarith [(mul_eq_zero.1 this).resolve_right hp.ne']

/-- For irrational `c` both planes are turned by full turns at the time zero only. -/
theorem eq_zero_of_cos_eq_one (hc : Irrational c) {t : ℝ} (h : Real.cos t = 1)
    (h' : Real.cos (c * t) = 1) : t = 0 := by
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff t).1 h
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff (c * t)).1 h'
  by_contra ht
  have hn0 : (n : ℝ) ≠ 0 := fun h0 => ht (by rw [← hn, h0, zero_mul])
  refine hc ⟨m / n, ?_⟩
  push_cast
  rw [div_eq_iff hn0]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  exact mul_right_cancel₀ hpi (by rw [hm, ← hn]; ring)

/-- A point of the sphere has a part other than zero in one of the planes. -/
theorem coord_ne_zero (x : S3) :
    ((x : E4) 0 ≠ 0 ∨ (x : E4) 1 ≠ 0) ∨ ((x : E4) 2 ≠ 0 ∨ (x : E4) 3 ≠ 0) := by
  have hs := sum_sq_of_mem_sphere_fin_four x
  by_contra h
  push Not at h
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := h
  norm_num [h0, h1, h2, h3] at hs

/-- The first plane of a point that returns after the time `t`. -/
theorem cos_eq_one_first {t : ℝ} {y : E4} (h : rotatePlanes t (c * t) y = y)
    (hy : y 0 ≠ 0 ∨ y 1 ≠ 0) : Real.cos t = 1 :=
  cos_eq_one_of_fixed hy (congrArg (fun z : E4 => z 0) h) (congrArg (fun z : E4 => z 1) h)

/-- The second plane of a point that returns after the time `t`. -/
theorem cos_eq_one_second {t : ℝ} {y : E4} (h : rotatePlanes t (c * t) y = y)
    (hy : y 2 ≠ 0 ∨ y 3 ≠ 0) : Real.cos (c * t) = 1 :=
  cos_eq_one_of_fixed hy (congrArg (fun z : E4 => z 2) h) (congrArg (fun z : E4 => z 3) h)

/-- Only the points of the two great circles return. -/
theorem mem_circle_of_flow_eq (hc : Irrational c) {t : ℝ} (ht : t ≠ 0) {x : S3}
    (h : flow c t x = x) : x ∈ firstCircle ∨ x ∈ secondCircle := by
  have h' : rotatePlanes t (c * t) (x : E4) = x := congrArg Subtype.val h
  by_contra hx
  rw [not_or] at hx
  have h1 : (x : E4) 2 ≠ 0 ∨ (x : E4) 3 ≠ 0 := by
    have := hx.1
    simp only [firstCircle, mem_ofPred_eq] at this
    tauto
  have h0 : (x : E4) 0 ≠ 0 ∨ (x : E4) 1 ≠ 0 := by
    have := hx.2
    simp only [secondCircle, mem_ofPred_eq] at this
    tauto
  exact ht (eq_zero_of_cos_eq_one hc (cos_eq_one_first h' h0) (cos_eq_one_second h' h1))

/-- The rotations of the plane move a unit vector to every other one. -/
theorem exists_rotation {a b a' b' : ℝ} (h : a ^ 2 + b ^ 2 = 1) (h' : a' ^ 2 + b' ^ 2 = 1) :
    ∃ θ, Real.cos θ * a - Real.sin θ * b = a' ∧ Real.sin θ * a + Real.cos θ * b = b' := by
  let z : ℂ := ⟨a * a' + b * b', a * b' - b * a'⟩
  have hz : ‖z‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    show (a * a' + b * b') * (a * a' + b * b') + (a * b' - b * a') * (a * b' - b * a') = 1 ^ 2
    linear_combination (a' ^ 2 + b' ^ 2) * h + h'
  have h1 := Complex.norm_mul_cos_arg z
  have h2 := Complex.norm_mul_sin_arg z
  rw [hz, one_mul] at h1 h2
  refine ⟨z.arg, ?_, ?_⟩ <;> rw [h1, h2]
  · show (a * a' + b * b') * a - (a * b' - b * a') * b = a'
    linear_combination a' * h
  · show (a * b' - b * a') * a + (a * a' + b * b') * b = b'
    linear_combination b' * h

/-- The flow runs through the whole first circle. -/
theorem range_flow_first {x : S3} (hx : x ∈ firstCircle) :
    range (fun t => flow c t x) = firstCircle := by
  have key {y : S3} (hy : y ∈ firstCircle) : (y : E4) 0 ^ 2 + (y : E4) 1 ^ 2 = 1 := by
    have hs := sum_sq_of_mem_sphere_fin_four y
    rw [hy.1, hy.2] at hs
    linarith
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨t, rfl⟩
    constructor <;> simp [flow, rotatePlanes, hx.1, hx.2]
  · obtain ⟨t, h0, h1⟩ := exists_rotation (key hx) (key hy)
    refine ⟨t, Subtype.ext ?_⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · simp [flow, rotatePlanes, hx.1, hx.2, hy.1]
    · simp [flow, rotatePlanes, hx.1, hx.2, hy.2]

/-- The flow runs through the whole second circle. -/
theorem range_flow_second (hc : 0 < c) {x : S3} (hx : x ∈ secondCircle) :
    range (fun t => flow c t x) = secondCircle := by
  have key {y : S3} (hy : y ∈ secondCircle) : (y : E4) 2 ^ 2 + (y : E4) 3 ^ 2 = 1 := by
    have hs := sum_sq_of_mem_sphere_fin_four y
    rw [hy.1, hy.2] at hs
    linarith
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨t, rfl⟩
    constructor <;> simp [flow, rotatePlanes, hx.1, hx.2]
  · obtain ⟨t, h0, h1⟩ := exists_rotation (key hx) (key hy)
    have ht : c * (t / c) = t := mul_div_cancel₀ t hc.ne'
    refine ⟨t / c, Subtype.ext ?_⟩
    ext i
    fin_cases i
    · simp [flow, rotatePlanes, hx.1, hx.2, hy.1]
    · simp [flow, rotatePlanes, hx.1, hx.2, hy.2]
    · simpa [flow, rotatePlanes, ht] using h0
    · simpa [flow, rotatePlanes, ht] using h1

/-- The closed orbits lie in the two circles. -/
theorem range_eq_of_isReebOrbit (hc : 0 < c) (hi : Irrational c) {γ : ℝ → S3} {T : ℝ}
    (h : IsReebOrbit (form c) γ T) :
    (γ 0 ∈ firstCircle ∧ range γ = firstCircle) ∨
      (γ 0 ∈ secondCircle ∧ range γ = secondCircle) := by
  have hγ : γ = fun t => flow c t (γ 0) := funext fun t => by
    simpa using (Reeb.flow_trajectory (isContactForm_form hc) (isReebFlow_flow hc) h.2.1 t 0).symm
  have h0 : flow c T (γ 0) = γ 0 := by
    rw [← congrFun hγ T]
    exact h.2.2.1.eq
  refine (mem_circle_of_flow_eq hi h.1.ne' h0).imp (fun hx => ⟨hx, ?_⟩) fun hx => ⟨hx, ?_⟩
  · rw [hγ, range_flow_first hx]
  · rw [hγ, range_flow_second hc hx]

/-- The flow turns the two planes by angles that add up. -/
theorem flow_add (c s t : ℝ) (x : S3) : flow c (s + t) x = flow c s (flow c t x) :=
  Subtype.ext (by
    show rotatePlanes (s + t) (c * (s + t)) (x : E4) =
      rotatePlanes s (c * s) (rotatePlanes t (c * t) x)
    rw [rotatePlanes_add, mul_add])

/-- At the time zero nothing moves. -/
theorem flow_zero (c : ℝ) (x : S3) : flow c 0 x = x :=
  Subtype.ext (by
    show rotatePlanes 0 (c * 0) (x : E4) = x
    rw [mul_zero, rotatePlanes_zero])

/-- A flow line with the least period `T` is a closed orbit. -/
theorem isReebOrbit_flow (hc : 0 < c) {x : S3} {T : ℝ} (hT : 0 < T) (h : flow c T x = x)
    (hmin : ∀ t, 0 < t → t < T → flow c t x ≠ x) :
    IsReebOrbit (form c) (fun t => flow c t x) T := by
  have key {s t : ℝ} (hs : 0 ≤ s) (ht : t < T) (hst : s < t)
      (e : flow c s x = flow c t x) : False := by
    refine hmin (t - s) (sub_pos.2 hst) (by linarith) ?_
    rw [sub_eq_neg_add, flow_add, ← e, ← flow_add, neg_add_cancel, flow_zero]
  refine ⟨hT, (isReebFlow_flow hc).2.2 x, fun t => ?_, fun s hs t ht e => ?_⟩
  · show flow c (t + T) x = flow c t x
    rw [flow_add, h]
  · rcases lt_trichotomy s t with hst | hst | hst
    · exact (key hs.1 ht.2 hst e).elim
    · exact hst
    · exact (key ht.1 hs.2 hst e.symm).elim

/-- A number between zero and a full turn is no full turn. -/
theorem cos_ne_one_of_lt {t : ℝ} (h0 : 0 < t) (h1 : t < 2 * Real.pi) : Real.cos t ≠ 1 := fun h =>
  h0.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) h1).1 h)

/-- The first circle is a closed orbit of period `2 π`. -/
theorem isReebOrbit_first (hc : 0 < c) {x : S3} (hx : x ∈ firstCircle) :
    IsReebOrbit (form c) (fun t => flow c t x) (2 * Real.pi) := by
  refine isReebOrbit_flow hc (by positivity) (Subtype.ext ?_) fun t h0 h1 h => ?_
  · ext i
    fin_cases i <;> simp [flow, rotatePlanes, hx.1, hx.2]
  · exact cos_ne_one_of_lt h0 h1 (cos_eq_one_first (congrArg Subtype.val h)
      ((coord_ne_zero x).resolve_right (by simp [hx.1, hx.2])))

/-- The second circle is a closed orbit of period `2 π / c`. -/
theorem isReebOrbit_second (hc : 0 < c) {x : S3} (hx : x ∈ secondCircle) :
    IsReebOrbit (form c) (fun t => flow c t x) (2 * Real.pi / c) := by
  have hT : c * (2 * Real.pi / c) = 2 * Real.pi := mul_div_cancel₀ _ hc.ne'
  refine isReebOrbit_flow hc (by positivity) (Subtype.ext ?_) fun t h0 h1 h => ?_
  · ext i
    fin_cases i <;> simp [flow, rotatePlanes, hx.1, hx.2, hT]
  · exact cos_ne_one_of_lt (mul_pos hc h0) ((lt_div_iff₀' hc).1 h1)
      (cos_eq_one_second (congrArg Subtype.val h)
        ((coord_ne_zero x).resolve_left (by simp [hx.1, hx.2])))

/-- The point `(1, 0, 0, 0)`. -/
def firstPoint : S3 := ⟨!₂[1, 0, 0, 0], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_four]⟩

/-- The point `(0, 0, 1, 0)`. -/
def secondPoint : S3 := ⟨!₂[0, 0, 1, 0], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_four]⟩

/-- It lies on the first circle. -/
theorem firstPoint_mem : firstPoint ∈ firstCircle := by simp [firstPoint, firstCircle]

/-- It lies on the second circle. -/
theorem secondPoint_mem : secondPoint ∈ secondCircle := by simp [secondPoint, secondCircle]

/-- The two circles are different. -/
theorem firstCircle_ne_secondCircle : firstCircle ≠ secondCircle := fun h => by
  have := h ▸ firstPoint_mem
  simp [firstPoint, secondCircle] at this

/-- **There are exactly two closed orbits**, the two great circles. -/
theorem reebOrbits_form (hc : 0 < c) (hi : Irrational c) :
    reebOrbits (form c) = {firstCircle, secondCircle} := by
  ext C
  constructor
  · rintro ⟨γ, T, h, rfl⟩
    exact (range_eq_of_isReebOrbit hc hi h).imp And.right And.right
  · rintro (rfl | rfl)
    · exact ⟨_, _, isReebOrbit_first hc firstPoint_mem, range_flow_first firstPoint_mem⟩
    · exact ⟨_, _, isReebOrbit_second hc secondPoint_mem, range_flow_second hc secondPoint_mem⟩

/-! ### The linearised flow -/

/-- The rotation of the two planes, as a linear map. -/
def rotation (a b : ℝ) : E4 →L[ℝ] E4 :=
  LinearMap.toContinuousLinearMap
    { toFun := rotatePlanes a b
      map_add' := fun x y => by ext i; fin_cases i <;> simp [rotatePlanes] <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [rotatePlanes] <;> ring }

/-- In four-space the differential of the flow is the rotation. -/
theorem img_flowDifferential (c t : ℝ) (x : S3) (v : E3) :
    img (flow c t x) (flowDifferential (flow c) t x v) = rotatePlanes t (c * t) (img x v) := by
  have hφ : MDifferentiableAt (𝓡 3) (𝓡 3) (flow c t) x :=
    ((contMDiff_flow c).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) x
  have hval (y : S3) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) y :=
    contMDiff_val.mdifferentiable (by simp) y
  have h1 := (HasMFDerivAt.comp x (hval (flow c t x)).hasMFDerivAt hφ.hasMFDerivAt).mfderiv
  have h2 := (HasMFDerivAt.comp x (rotation t (c * t)).hasFDerivAt.hasMFDerivAt
    (hval x).hasMFDerivAt).mfderiv
  exact DFunLike.congr_fun (h1.symm.trans h2) v

/-- A tangent vector is determined by its image in four-space. -/
theorem img_injective (x : S3) : Function.Injective (img x) :=
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  injective_mvfderiv_subtypeVal_sphere x

/-- In the plane of the form the differential of a return map has no fixed vector but zero. -/
theorem eq_zero_of_flowDifferential_eq (hc : 0 < c) (hi : Irrational c) {x : S3} {T : ℝ}
    (hT : T ≠ 0) (hx : flow c T x = x) {v : E3} (hv : form c x (fun _ => v) = 0)
    (h : flowDifferential (flow c) T x v = v) : v = 0 := by
  have hx' : rotatePlanes T (c * T) (x : E4) = x := congrArg Subtype.val hx
  have hr : rotatePlanes T (c * T) (img x v) = img x v := by
    rw [← img_flowDifferential, h, hx]
  have hα : (x : E4) 0 * img x v 1 - (x : E4) 1 * img x v 0 + (x : E4) 2 * img x v 3 -
      (x : E4) 3 * img x v 2 = 0 := by
    rw [← sphereForm_apply x v (fun _ => v) rfl]
    exact (mul_eq_zero.1 hv).resolve_left (inv_ne_zero (weight_pos hc x).ne')
  have hn := inner_img x v
  have hs := sum_sq_of_mem_sphere_fin_four x
  refine img_injective x (Eq.trans ?_ (map_zero _).symm)
  rcases mem_circle_of_flow_eq hi hT hx with ⟨h2, h3⟩ | ⟨h0, h1⟩
  · have hp := (coord_ne_zero x).resolve_right (by simp [h2, h3])
    have hw : img x v 2 = 0 ∧ img x v 3 = 0 := by
      by_contra hw
      rw [not_and_or] at hw
      exact hT (eq_zero_of_cos_eq_one hi (cos_eq_one_first hx' hp) (cos_eq_one_second hr hw))
    rw [h2, h3] at hα hn hs
    have e0 : img x v 0 = 0 := by
      linear_combination (x : E4) 0 * hn - (x : E4) 1 * hα - img x v 0 * hs
    have e1 : img x v 1 = 0 := by
      linear_combination (x : E4) 1 * hn + (x : E4) 0 * hα - img x v 1 * hs
    ext i
    fin_cases i
    exacts [e0, e1, hw.1, hw.2]
  · have hp := (coord_ne_zero x).resolve_left (by simp [h0, h1])
    have hw : img x v 0 = 0 ∧ img x v 1 = 0 := by
      by_contra hw
      rw [not_and_or] at hw
      exact hT (eq_zero_of_cos_eq_one hi (cos_eq_one_first hr hw) (cos_eq_one_second hx' hp))
    rw [h0, h1] at hα hn hs
    have e2 : img x v 2 = 0 := by
      linear_combination (x : E4) 2 * hn - (x : E4) 3 * hα - img x v 2 * hs
    have e3 : img x v 3 = 0 := by
      linear_combination (x : E4) 3 * hn + (x : E4) 2 * hα - img x v 3 * hs
    ext i
    fin_cases i
    exacts [hw.1, hw.2, e2, e3]

/-- **The dynamics are nondegenerate.** -/
theorem isNondegenerateReeb_form (hc : 0 < c) (hi : Irrational c) : IsNondegenerateReeb (form c) :=
  ⟨flow c, isReebFlow_flow hc, fun _ _ hT hx _ => eq_zero_of_flowDifferential_eq hc hi hT hx⟩

/-- **Both closed orbits are elliptic**: the return maps are rotations. -/
theorem not_isHyperbolicOrbit (hc : 0 < c) (C : Set S3) : ¬ IsHyperbolicOrbit (form c) C := by
  rintro ⟨γ, T, φ, hγ, rfl, h⟩
  obtain ⟨v, r, hv, h1, h2, -, h⟩ := (Reeb.isHyperbolicOrbit_range_iff (isContactForm_form hc)
    (isReebFlow_flow hc) hγ).1 ⟨γ, T, φ, hγ, rfl, h⟩
  have hn : ‖img (flow c T (γ 0)) (r • v)‖ = ‖img (γ 0) v‖ := by
    rw [← h, img_flowDifferential, norm_rotatePlanes]
  have hx : flow c T (γ 0) = γ 0 := by
    have e := Reeb.flow_trajectory (isContactForm_form hc) (isReebFlow_flow hc) hγ.2.1 T 0
    rw [e, add_zero]
    exact hγ.2.2.1.eq
  rw [hx] at hn
  have hne : img (γ 0) v ≠ 0 := fun h0 => hv (img_injective (γ 0) (h0.trans (map_zero _).symm))
  have hr : |r| * ‖img (γ 0) v‖ = 1 * ‖img (γ 0) v‖ := by
    rw [one_mul, ← Real.norm_eq_abs, ← norm_smul]
    exact (congrArg norm (map_smul _ r v).symm).trans hn
  rcases eq_or_eq_neg_of_abs_eq (mul_right_cancel₀ (norm_ne_zero_iff.2 hne) hr) with h | h
  exacts [h1 h, h2 h]

/-! ### Generators -/

/-- First homology with integer coefficients. -/
abbrev H1 : Type :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S3)

/-- The first homology of the three-sphere is zero. -/
instance : Subsingleton H1 :=
  ModuleCat.subsingleton_of_isZero (AlgebraicTopology.isZero_singularHomologyFunctor_sphere
    (C := ModuleCat.{0} ℤ) (A := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := 1) (d := 3) one_ne_zero
      (by norm_num))

/-- The orbit sets are the pairs of multiplicities of the two circles. -/
def generatorEquiv (hc : 0 < c) (hi : Irrational c) (Γ : H1) :
    EmbeddedContact.Generator (form c) Γ ≃ ℕ × ℕ where
  toFun g := (g.1 firstCircle, g.1 secondCircle)
  invFun p := ⟨Finsupp.single firstCircle p.1 + Finsupp.single secondCircle p.2, by
    have h : IsOrbitSet (form c)
        (Finsupp.single firstCircle p.1 + Finsupp.single secondCircle p.2) := by
      intro C hC
      rw [reebOrbits_form hc hi]
      by_contra h
      rw [mem_insert_iff, mem_singleton_iff, not_or] at h
      exact Finsupp.mem_support_iff.1 hC (by simp [Ne.symm h.1, Ne.symm h.2])
    obtain ⟨Γ', hΓ⟩ := ReebOrbitSanity.exists_hasOrbitSetClass h
    exact ⟨⟨h, fun C hC => absurd hC (not_isHyperbolicOrbit hc C)⟩, Subsingleton.elim Γ' Γ ▸ hΓ⟩⟩
  left_inv g := Subtype.ext (Finsupp.ext fun C => by
    by_cases h1 : C = firstCircle
    · subst h1
      simp [firstCircle_ne_secondCircle.symm]
    by_cases h2 : C = secondCircle
    · subst h2
      simp [firstCircle_ne_secondCircle]
    have hC : g.1 C = 0 := by
      by_contra hC
      have := g.2.1.1 C (Finsupp.mem_support_iff.2 hC)
      rw [reebOrbits_form hc hi] at this
      exact this.elim h1 h2
    simp [Ne.symm h1, Ne.symm h2, hC])
  right_inv p := by
    simp [firstCircle_ne_secondCircle, firstCircle_ne_secondCircle.symm]

end Supplements.EllipsoidSphere

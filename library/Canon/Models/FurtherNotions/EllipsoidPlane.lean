/-
The holomorphic plane over a closed orbit of the irrational ellipsoid.
-/
import Canon.Lemmas.ComplementaryLemmas.ECHIndex.FrameStructure
import Canon.Lemmas.EmbeddedContact.StandardTube
import Canon.Lemmas.FloerAnalysis.SpinClass.SphereVectorField
import Canon.Models.FurtherNotions.EllipsoidSphere

/-!
# The plane of the ellipsoid

The three-sphere carries the contact form of the boundary of an ellipsoid with the ratio `c > 1`.
The fields `(z, w) ↦ (-w̄, z̄)` and `(z, w) ↦ (-i w̄, i z̄)` frame its contact planes, and the
structure that turns the first to the second is compatible with the form.  For it the points
`(s, (exp (-s) w, exp (-c s)))` with `|w|² = exp (2 s) - exp (2 (1 - c) s)` make up a holomorphic
plane, whose end is the first circle.

## Main definitions

* `ComplementaryLemmas.EllipsoidPlane.structureMap c`: the complex structure on the contact planes.
* `ComplementaryLemmas.EllipsoidPlane.plane hc`: the plane.

## Main results

* `ComplementaryLemmas.EllipsoidPlane.isCompatibleStructure_structureMap`: the structure is compatible.
* `ComplementaryLemmas.EllipsoidPlane.isCurve_plane`: the plane is a holomorphic curve.
* `ComplementaryLemmas.EllipsoidPlane.hasEnds_plane`: its end is the first circle, covered once.
-/

noncomputable section

namespace ComplementaryLemmas.EllipsoidPlane

open scoped Manifold ContDiff Topology
open Complex Filter Supplements.EllipsoidSphere Manifold Manifold3 Manifold3.ContactSanity Set

variable {c : ℝ}

/-! ### The height -/

/-- The square of the distance from the centre of the plane, by the height. -/
def growth (c s : ℝ) : ℝ := Real.exp (2 * s) - Real.exp (2 * (1 - c) * s)

/-- The derivative of the square of the distance. -/
theorem hasDerivAt_growth (c s : ℝ) : HasDerivAt (growth c)
    (2 * Real.exp (2 * s) + 2 * (c - 1) * Real.exp (2 * (1 - c) * s)) s := by
  have h (a : ℝ) : HasDerivAt (fun s => Real.exp (a * s)) (a * Real.exp (a * s)) s := by
    simpa [mul_comm] using ((hasDerivAt_id s).const_mul a).exp
  refine ((h 2).sub (h (2 * (1 - c)))).congr_deriv ?_
  ring

/-- The derivative is positive. -/
theorem growth_deriv_pos (hc : 1 < c) (s : ℝ) :
    0 < 2 * Real.exp (2 * s) + 2 * (c - 1) * Real.exp (2 * (1 - c) * s) :=
  add_pos (by positivity) (mul_pos (mul_pos two_pos (sub_pos.2 hc)) (Real.exp_pos _))

/-- The distance grows with the height. -/
theorem strictMono_growth (hc : 1 < c) : StrictMono (growth c) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_growth c) (growth_deriv_pos hc)

/-- Every number is taken. -/
theorem surjective_growth (hc : 1 < c) : Function.Surjective (growth c) := by
  have hcont : Continuous (growth c) :=
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_growth c s).continuousAt
  refine hcont.surjective ?_ ?_
  · refine tendsto_atTop_mono' atTop (f₁ := fun s => 2 * s) ?_ (tendsto_id.const_mul_atTop two_pos)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    have h1 := Real.add_one_le_exp (2 * s)
    have h2 : Real.exp (2 * (1 - c) * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    unfold growth
    linarith
  · refine tendsto_atBot_mono' atBot (f₁ := fun s => -(2 * (1 - c) * s)) ?_ ?_
    · filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
      have h1 := Real.add_one_le_exp (2 * (1 - c) * s)
      have h2 : Real.exp (2 * s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      unfold growth
      linarith
    · refine (tendsto_id.const_mul_atBot (show 0 < 2 * (c - 1) by linarith)).congr fun s => ?_
      simp only [id]
      ring

/-- The square of the distance as a coordinate of the height. -/
def growthHomeo (hc : 1 < c) : ℝ ≃ₜ ℝ :=
  ((strictMono_growth hc).orderIsoOfSurjective _ (surjective_growth hc)).toHomeomorph

/-- The height of a point of the plane. -/
def height (hc : 1 < c) (w : ℂ) : ℝ := (growthHomeo hc).symm (normSq w)

/-- The height has the given distance. -/
theorem growth_height (hc : 1 < c) (w : ℂ) : growth c (height hc w) = normSq w :=
  (growthHomeo hc).apply_symm_apply (normSq w)

/-- The height is smooth. -/
theorem contDiff_height (hc : 1 < c) : ContDiff ℝ ∞ (height hc) := by
  have h1 : ContDiff ℝ ∞ (growthHomeo hc) := by
    show ContDiff ℝ ∞ (growth c)
    unfold growth
    fun_prop
  have h2 : ContDiff ℝ ∞ fun w : ℂ => normSq w := by
    simp only [normSq_apply]
    exact (reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)
  exact ((growthHomeo hc).contDiff_symm_deriv (fun s => (growth_deriv_pos hc s).ne')
    (hasDerivAt_growth c) h1).comp h2

/-- The factor of the first coordinate. -/
def first (hc : 1 < c) (w : ℂ) : ℝ := Real.exp (-height hc w)

/-- The second coordinate. -/
def second (hc : 1 < c) (w : ℂ) : ℝ := Real.exp (-(c * height hc w))

/-- The exponentials in the distance. -/
theorem sq_first_mul (hc : 1 < c) (w : ℂ) : first hc w ^ 2 * Real.exp (2 * height hc w) = 1 ∧
    first hc w ^ 2 * Real.exp (2 * (1 - c) * height hc w) = second hc w ^ 2 := by
  constructor
  · rw [first, ← Real.exp_nat_mul, ← Real.exp_add]
    simp
  · rw [first, second, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring

/-- The coordinates are those of a point of the sphere. -/
theorem sq_first_add (hc : 1 < c) (w : ℂ) :
    first hc w ^ 2 * (w.re ^ 2 + w.im ^ 2) + second hc w ^ 2 = 1 := by
  have h := growth_height hc w
  obtain ⟨h1, h2⟩ := sq_first_mul hc w
  rw [normSq_apply, growth] at h
  linear_combination h1 - h2 - first hc w ^ 2 * h

/-- The inclusion of the plane in four-space. -/
def planeMap : ℂ →L[ℝ] E4 := reCLM.smulRight !₂[1, 0, 0, 0] + imCLM.smulRight !₂[0, 1, 0, 0]

/-- The point of the sphere over a point of the plane, in four-space. -/
def coords (hc : 1 < c) (w : ℂ) : E4 := first hc w • planeMap w + second hc w • !₂[0, 0, 1, 0]

/-- The point of the sphere in coordinates. -/
theorem coords_eq (hc : 1 < c) (w : ℂ) :
    coords hc w = !₂[first hc w * w.re, first hc w * w.im, second hc w, 0] := by
  ext i
  fin_cases i <;> simp [coords, planeMap]

/-- The point of the sphere over a point of the plane. -/
def point (hc : 1 < c) (w : ℂ) : S3 :=
  ⟨coords hc w, by
    have h := sq_first_add hc w
    rw [mem_sphere_zero_iff_norm, coords_eq, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [Fin.sum_univ_four]
    linear_combination h⟩

/-- The weight of the point. -/
theorem weight_point (hc : 1 < c) (w : ℂ) : weight c (point hc w) =
    first hc w ^ 2 * (w.re ^ 2 + w.im ^ 2) + c * second hc w ^ 2 := by
  show weight c (coords hc w) = _
  rw [coords_eq]
  simp [weight]
  ring

/-- The derivative of the height. -/
def rise (hc : 1 < c) (w : ℂ) : ℂ →L[ℝ] ℝ :=
  (first hc w ^ 2 / weight c (point hc w)) • (w.re • reCLM + w.im • imCLM)

/-- The height has this derivative. -/
theorem hasFDerivAt_height (hc : 1 < c) (w : ℂ) : HasFDerivAt (height hc) (rise hc w) w := by
  have h1 := ((contDiff_height hc).differentiable (by simp) w).hasFDerivAt
  have h2 := (hasDerivAt_growth c (height hc w)).comp_hasFDerivAt w h1
  have h3 : HasFDerivAt (fun w : ℂ => normSq w) ((2 * w.re) • reCLM + (2 * w.im) • imCLM) w := by
    have h4 := (reCLM.hasFDerivAt (x := w)).mul reCLM.hasFDerivAt
    have h5 := (imCLM.hasFDerivAt (x := w)).mul imCLM.hasFDerivAt
    refine ((h4.add h5).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)).congr_fderiv ?_
    · simp [normSq_apply]
    · ext v
      simp
      ring
  have h4 := (h2.congr_of_eventuallyEq
    (Eventually.of_forall fun v => (growth_height hc v).symm)).unique h3
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have h5 := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) h4
  obtain ⟨h6, h7⟩ := sq_first_mul hc w
  have h8 := (weight_pos (zero_lt_one.trans hc) (point hc w)).ne'
  have h9 := weight_point hc w
  have h10 := sq_first_add hc w
  simp only [smul_apply, add_apply, smul_eq_mul, reCLM_apply, imCLM_apply] at h5
  simp only [rise, smul_apply, add_apply, smul_eq_mul, reCLM_apply, imCLM_apply]
  rw [div_mul_eq_mul_div, eq_div_iff h8, h9]
  linear_combination first hc w ^ 2 / 2 * h5 + fderiv ℝ (height hc) w v * (h10 - h6 - (c - 1) * h7)

/-- The derivative of the point of the sphere, in four-space. -/
def coordsDeriv (hc : 1 < c) (w : ℂ) : ℂ →L[ℝ] E4 :=
  first hc w • planeMap - (first hc w • rise hc w).smulRight (planeMap w) -
    ((c * second hc w) • rise hc w).smulRight !₂[0, 0, 1, 0]

/-- The coordinates have this derivative. -/
theorem hasFDerivAt_coords (hc : 1 < c) (w : ℂ) :
    HasFDerivAt (coords hc) (coordsDeriv hc w) w := by
  have h := hasFDerivAt_height hc w
  have h1 : HasFDerivAt (first hc) (first hc w • -rise hc w) w := h.neg.exp
  have h2 : HasFDerivAt (second hc) (second hc w • -(c • rise hc w)) w := (h.const_mul c).neg.exp
  refine ((h1.smul planeMap.hasFDerivAt).add
    (h2.smul_const (!₂[0, 0, 1, 0] : E4))).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [coordsDeriv, add_apply, sub_apply, smul_apply, neg_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  module

/-- The derivative in coordinates. -/
theorem coordsDeriv_apply (hc : 1 < c) (w v : ℂ) : coordsDeriv hc w v =
    !₂[first hc w * (v.re - rise hc w v * w.re), first hc w * (v.im - rise hc w v * w.im),
      -(c * second hc w * rise hc w v), 0] := by
  ext i
  fin_cases i <;> simp [coordsDeriv, planeMap] <;> ring

/-- The point of the sphere depends smoothly on the point of the plane. -/
theorem contMDiff_point (hc : 1 < c) : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (point hc) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have h := contDiff_height hc
  have h1 : ContDiff ℝ ∞ (coords hc) :=
    (h.neg.exp.smul planeMap.contDiff).add ((contDiff_const.mul h).neg.exp.smul contDiff_const)
  exact ContMDiff.codRestrict_sphere (n := 3) h1.contMDiff fun w => (point hc w).2

/-- The derivative of a map to the sphere, read in four-space. -/
theorem img_mfderiv {f : ℂ → S3} {w : ℂ} (hf : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) f w)
    {L : ℂ →L[ℝ] E4} (h : HasFDerivAt (fun v => (f v : E4)) L w) (v : ℂ) :
    img (f w) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) f w v) = L v := by
  have hval := (contMDiff_val.mdifferentiable (by simp) (f w)).hasMFDerivAt
  have h1 := (HasMFDerivAt.comp w hval hf.hasMFDerivAt).mfderiv
  exact DFunLike.congr_fun (h1.symm.trans h.hasMFDerivAt.mfderiv) v

/-- The derivative of the point of the sphere. -/
theorem img_mfderiv_point (hc : 1 < c) (w v : ℂ) :
    img (point hc w) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (point hc) w v) = coordsDeriv hc w v :=
  img_mfderiv ((contMDiff_point hc).mdifferentiable (by simp) w) (hasFDerivAt_coords hc w) v

/-! ### The frame and the complex structure -/

/-- The map `(z, w) ↦ (-w̄, z̄)`. -/
def turned (y : E4) : E4 := !₂[-y 2, y 3, y 0, -y 1]

/-- The map `(z, w) ↦ (-i w̄, i z̄)`. -/
def turned' (y : E4) : E4 := !₂[-y 3, -y 2, y 1, y 0]

/-- The first field of the frame. -/
def field : (x : S3) → TangentSpace (𝓡 3) x := FloerAnalysis.SphereVectorField.field turned

/-- The second field of the frame. -/
def field' : (x : S3) → TangentSpace (𝓡 3) x := FloerAnalysis.SphereVectorField.field turned'

/-- The first field in four-space. -/
theorem img_field (x : S3) : img x (field x) = turned x :=
  FloerAnalysis.SphereVectorField.mvfderiv_coe_field (V := turned)
    (fun q => by simp [turned]; ring) x

/-- The second field in four-space. -/
theorem img_field' (x : S3) : img x (field' x) = turned' x :=
  FloerAnalysis.SphereVectorField.mvfderiv_coe_field (V := turned')
    (fun q => by simp [turned']; ring) x

/-- The first field is smooth. -/
theorem contMDiff_field :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, field x⟩ : TangentBundle (𝓡 3) S3) :=
  FloerAnalysis.SphereVectorField.contMDiff_field (fun q => by simp [turned]; ring) (by
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp [turned] <;> fun_prop)

/-- The second field is smooth. -/
theorem contMDiff_field' :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, field' x⟩ : TangentBundle (𝓡 3) S3) :=
  FloerAnalysis.SphereVectorField.contMDiff_field (fun q => by simp [turned']; ring) (by
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp [turned'] <;> fun_prop)

/-- The contact form in coordinates. -/
theorem form_apply (c : ℝ) (x : S3) (v : TangentSpace (𝓡 3) x) : form c x (fun _ => v) =
    ((x : E4) 0 * img x v 1 - (x : E4) 1 * img x v 0 + (x : E4) 2 * img x v 3 -
      (x : E4) 3 * img x v 2) / weight c x := by
  show (weight c x)⁻¹ * sphereForm x (fun _ => v) = _
  rw [sphereForm_apply x v _ rfl]
  ring

/-- The derivative of the contact form in coordinates. -/
theorem extDeriv_form (hc : 0 < c) (x : S3) (u v : TangentSpace (𝓡 3) x) :
    Manifold.extDeriv (𝓡 3) (form c) x ![u, v] =
      2 / weight c x * (img x u 0 * img x v 1 - img x u 1 * img x v 0 + img x u 2 * img x v 3 -
        img x u 3 * img x v 2) -
      2 * ((x : E4) 0 * img x u 0 + (x : E4) 1 * img x u 1 + c * ((x : E4) 2 * img x u 2 +
        (x : E4) 3 * img x u 3)) / weight c x * form c x (fun _ => v) +
      2 * ((x : E4) 0 * img x v 0 + (x : E4) 1 * img x v 1 + c * ((x : E4) 2 * img x v 2 +
        (x : E4) 3 * img x v 3)) / weight c x * form c x (fun _ => u) := by
  have hw := (weight_pos hc x).ne'
  rw [form_apply, form_apply]
  show Manifold.extDeriv (𝓡 3) (fun x : S3 => (weight c x)⁻¹ • sphereForm x) x ![u, v] = _
  rw [extDeriv_fun_smul (contMDiff_weight_inv hc) isContactForm_sphereForm.1]
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun x : S3 => (weight c x)⁻¹) x :=
    (contMDiff_weight_inv hc).mdifferentiable (by simp) x
  simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, wedgeOne_apply_one, ContinuousLinearMap.mul_apply',
    smul_eq_mul]
  rw [differential_apply hd, differential_apply hd, mfderiv_weight_inv hc, mfderiv_weight_inv hc,
    extDeriv_sphereForm, sphereForm_apply x u ![u] rfl, sphereForm_apply x v ![v] rfl]
  field_simp
  ring

/-- The fields are a positive frame of the contact planes. -/
theorem frame_spec (hc : 0 < c) (x : S3) :
    form c x (fun _ => field x) = 0 ∧ form c x (fun _ => field' x) = 0 ∧
      Manifold.extDeriv (𝓡 3) (form c) x ![field x, field' x] = 2 / weight c x := by
  have h : form c x (fun _ => field x) = 0 := by
    rw [form_apply, img_field, div_eq_zero_iff]
    left
    simp [turned]
    ring
  have h' : form c x (fun _ => field' x) = 0 := by
    rw [form_apply, img_field', div_eq_zero_iff]
    left
    simp [turned']
    ring
  refine ⟨h, h', ?_⟩
  have hs := sum_sq_of_mem_sphere_fin_four x
  rw [extDeriv_form hc, h, h', img_field, img_field']
  simp [turned, turned']
  linear_combination 2 / weight c x * hs

/-- The complex structure on the contact planes that turns the frame. -/
def structureMap (c : ℝ) (x : S3) : TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x :=
  ECHIndex.frameStructure (form c) field field' x

/-- **The structure is compatible with the contact form.** -/
theorem isCompatibleStructure_structureMap (hc : 0 < c) :
    EmbeddedContact.IsCompatibleStructure (form c) (structureMap c) :=
  ECHIndex.isCompatibleStructure_frameStructure (isContactForm_form hc) contMDiff_field
    contMDiff_field' fun x => ⟨(frame_spec hc x).1, (frame_spec hc x).2.1,
      (div_pos two_pos (weight_pos hc x)).trans_eq (frame_spec hc x).2.2.symm⟩

/-- The Reeb field. -/
def reebField (c : ℝ) : (x : S3) → TangentSpace (𝓡 3) x :=
  FloerAnalysis.SphereVectorField.field (reeb c)

/-- A combination of the Reeb field and the frame in four-space. -/
theorem img_combination (x : S3) (r a b : ℝ) :
    img x (r • reebField c x + (a • field x + b • field' x)) =
      r • reeb c x + (a • turned x + b • turned' x) := by
  have h : img x (reebField c x) = reeb c x :=
    FloerAnalysis.SphereVectorField.mvfderiv_coe_field (V := reeb c)
      (fun q => by simp [reeb]; ring) x
  rw [← h, ← img_field, ← img_field']
  refine (map_add (mfderiv (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) x) _ _).trans ?_
  rw [map_add, map_smul, map_smul, map_smul]
  rfl

/-- The structure turns the frame and kills the Reeb vector. -/
theorem structureMap_combination (hc : 0 < c) (x : S3) (r a b : ℝ) :
    structureMap c x (r • reebField c x + (a • field x + b • field' x)) =
      a • field' x - b • field x := by
  have h := ECHIndex.turn_frame (E := E3) (GaugeAnalysis.isContactPair (isContactForm_form hc) x)
    (p := field x) (q := field' x) ((GaugeAnalysis.bilinear_apply _ _ _).trans_ne
      ((frame_spec hc x).2.2.trans_ne (div_pos two_pos (weight_pos hc x)).ne'))
  have h1 : structureMap c x (field x) = field' x := h.1
  have h2 : structureMap c x (field' x) = -field x := h.2
  have h3 : structureMap c x (reebField c x) = 0 :=
    (isCompatibleStructure_structureMap hc).2.1 x _ (isReebVector_of_img hc (by
      simpa using img_combination (c := c) x 1 0 0))
  rw [map_add, map_add, map_smul, map_smul, map_smul, h1, h2, h3, smul_zero, zero_add, smul_neg,
    sub_eq_add_neg]

/-- The contact form reads the Reeb direction. -/
theorem form_combination (hc : 0 < c) (x : S3) (r a b : ℝ) :
    form c x (fun _ => r • reebField c x + (a • field x + b • field' x)) = r := by
  have h := (weight_pos hc x).ne'
  rw [form_apply, img_combination, div_eq_iff h]
  simp [reeb, turned, turned', weight]
  ring

/-- The derivative of the contact form does not see the Reeb direction. -/
theorem extDeriv_smul_reebField (hc : 0 < c) (x : S3) (r : ℝ) (u : E3) :
    Manifold.extDeriv (𝓡 3) (form c) x ![r • reebField c x, u] = 0 := by
  have h := (isReebVector_of_img hc (v := reebField c x) (by
    simpa using img_combination (c := c) x 1 0 0)).2 u
  let η : E3 →L[ℝ] E3 →L[ℝ] ℝ := GaugeAnalysis.curvatureAt (form c) x
  let R : E3 := reebField c x
  have h' : η R u = 0 := (GaugeAnalysis.bilinear_apply _ _ _).trans h
  refine (GaugeAnalysis.bilinear_apply _ _ _).symm.trans (show η (r • R) u = 0 from ?_)
  rw [map_smul, smul_apply, h', smul_zero]

/-- The coefficient of the frame in the derivative of the plane. -/
def slope (hc : 1 < c) (w : ℂ) : ℝ := -(c * second hc w * first hc w / weight c (point hc w))

/-- The derivative of the plane in the frame. -/
theorem mfderiv_point (hc : 1 < c) (w v : ℂ) :
    (show E3 from mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (point hc) w v) =
      (first hc w ^ 2 * (w.re * v.im - w.im * v.re) / weight c (point hc w)) •
        reebField c (point hc w) +
      ((slope hc w * v.re) • field (point hc w) + (slope hc w * v.im) • field' (point hc w)) := by
  refine img_injective (point hc w) ((img_mfderiv_point hc w v).trans
    (Eq.trans ?_ (img_combination _ _ _ _).symm))
  have h := weight_point hc w
  have h0 := (weight_pos (zero_lt_one.trans hc) (point hc w)).ne'
  show _ = _ • reeb c (coords hc w) + (_ • turned (coords hc w) + _ • turned' (coords hc w))
  rw [coordsDeriv_apply, coords_eq]
  ext i
  fin_cases i <;> simp [reeb, turned, turned', slope, rise] <;> field_simp <;> (try rw [h]) <;> ring

/-! ### The plane -/

/-- The height tends to infinity with the distance. -/
theorem tendsto_height (hc : 1 < c) : Tendsto (growthHomeo hc).symm atTop atTop :=
  OrderIso.tendsto_atTop
    ((strictMono_growth hc).orderIsoOfSurjective _ (surjective_growth hc)).symm

section Sphere

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace

/-- The plane as a map of the once punctured sphere. -/
def sphereMap (hc : 1 < c) (x : OnePoint ℂ) : ℝ × S3 :=
  x.elim (0, firstPoint) fun w => (height hc w, point hc w)

/-- **The plane over the first circle.** -/
abbrev plane (hc : 1 < c) : EmbeddedContact.Parametrisation S3 where
  Domain := OnePoint ℂ
  chartedSpace := Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  punctures := {OnePoint.infty}
  map := sphereMap hc

/-- The once punctured sphere is the coordinate plane. -/
theorem mem_interior_iff (hc : 1 < c) {x : OnePoint ℂ} :
    x ∈ (plane hc).interior ↔ ∃ w : ℂ, (w : OnePoint ℂ) = x := by
  show x ∈ ((({OnePoint.infty} : Finset (OnePoint ℂ)) : Set (OnePoint ℂ))ᶜ) ↔ _
  induction x using OnePoint.rec with
  | infty => simp
  | coe w => simp

/-- The plane is smooth off the puncture. -/
theorem contMDiffOn_map (hc : 1 < c) :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (plane hc).map (plane hc).interior := by
  intro x hx
  obtain ⟨w, rfl⟩ := (mem_interior_iff hc).1 hx
  exact (EmbeddedContact.StandardTube.contMDiffAt_of_coe
    ((contDiff_height hc).contMDiff.contMDiffAt.prodMk
      (contMDiff_point hc).contMDiffAt)).contMDiffWithinAt

/-- The derivative of the height of the plane. -/
theorem heightDeriv_plane (hc : 1 < c) (w v : ℂ) :
    (plane hc).heightDeriv (w : OnePoint ℂ) v = rise hc w v :=
  congrArg (fun L : ℂ →L[ℝ] ℝ => L v)
    (EmbeddedContact.StandardTube.hasMFDerivAt_of_coe (g := fun z => ((plane hc).map z).1)
      (hasFDerivAt_height hc w).hasMFDerivAt).mfderiv

/-- The derivative of the point of the plane. -/
theorem projDeriv_plane (hc : 1 < c) (w v : ℂ) : (plane hc).projDeriv (w : OnePoint ℂ) v =
    (first hc w ^ 2 * (w.re * v.im - w.im * v.re) / weight c (point hc w)) •
        reebField c (point hc w) +
      ((slope hc w * v.re) • field (point hc w) + (slope hc w * v.im) • field' (point hc w)) :=
  (congrArg (fun L : ℂ →L[ℝ] E3 => L v)
    (EmbeddedContact.StandardTube.hasMFDerivAt_of_coe (g := fun z => ((plane hc).map z).2)
      ((contMDiff_point hc).mdifferentiable (by simp) w).hasMFDerivAt).mfderiv).trans
    (mfderiv_point hc w v)

/-- The plane is holomorphic. -/
theorem isHolomorphicAt_plane (hc : 1 < c) (w : ℂ) :
    (plane hc).IsHolomorphicAt (form c) (structureMap c) (w : OnePoint ℂ) := by
  have h0 : 0 < c := zero_lt_one.trans hc
  refine fun v => ⟨?_, fun u => ?_⟩
  · rw [heightDeriv_plane, projDeriv_plane]
    refine Eq.trans ?_ (congrArg Neg.neg (form_combination h0 (point hc w) _ _ _).symm)
    simp [rise]
    ring
  · rw [projDeriv_plane, projDeriv_plane]
    refine Eq.trans ?_ (extDeriv_smul_reebField h0 (point hc w)
      (first hc w ^ 2 * (w.re * (I * v).im - w.im * (I * v).re) / weight c (point hc w)) u)
    congr 2
    refine (congrArg (_ - ·) (structureMap_combination h0 (point hc w) _ _ _)).trans ?_
    simp only [I_mul_re, I_mul_im, mul_neg, neg_smul]
    abel

/-- The point on the flow line of the first circle. -/
theorem flow_firstPoint (c t : ℝ) :
    (flow c t firstPoint : E4) = !₂[Real.cos t, Real.sin t, 0, 0] := by
  ext i
  fin_cases i <;> simp [flow, firstPoint, rotatePlanes]

/-- Far out the plane is near to the first circle. -/
theorem dist_point_le (hc : 1 < c) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    dist (point hc (EmbeddedContact.StandardTube.polar r t))
      (flow c (2 * Real.pi * t) firstPoint) ^ 2 ≤
        2 * second hc (EmbeddedContact.StandardTube.polar r t) ^ 2 := by
  set w := EmbeddedContact.StandardTube.polar r t with hw
  have hre : w.re = r * Real.cos (2 * Real.pi * t) := by
    simp [hw, EmbeddedContact.StandardTube.polar, Complex.exp_ofReal_mul_I_re, -ofReal_mul]
  have him : w.im = r * Real.sin (2 * Real.pi * t) := by
    simp [hw, EmbeddedContact.StandardTube.polar, Complex.exp_ofReal_mul_I_im, -ofReal_mul]
  have h := sq_first_add hc w
  have h0 : 0 < first hc w := Real.exp_pos _
  have hs := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
  rw [Subtype.dist_eq, flow_firstPoint]
  show dist (coords hc w) _ ^ 2 ≤ _
  rw [coords_eq, EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp only [Fin.sum_univ_four, Real.dist_eq, sq_abs]
  simp [hre, him] at h ⊢
  set C := Real.cos (2 * Real.pi * t)
  set S := Real.sin (2 * Real.pi * t)
  set a := first hc w * r with ha
  have ha0 : 0 < a := mul_pos h0 hr
  have h1 : a ^ 2 + second hc w ^ 2 = 1 := by
    rw [ha]
    linear_combination h - first hc w ^ 2 * r ^ 2 * hs
  have h2 : (first hc w * (r * C) - C) ^ 2 + (first hc w * (r * S) - S) ^ 2 = (a - 1) ^ 2 := by
    rw [ha]
    linear_combination (first hc w * r - 1) ^ 2 * hs
  rw [h2]
  nlinarith [sq_nonneg (second hc w)]

/-- **The plane has a positive end at the first circle**, covered once. -/
theorem isEnd_plane (hc : 1 < c) :
    (plane hc).IsEnd (form c) OnePoint.infty 1 firstCircle 1 := by
  have e (r t : ℝ) (hr : 0 < r) : sphereMap hc ((plane hc).endPoint OnePoint.infty 1 (r, t)) =
      (height hc (EmbeddedContact.StandardTube.polar r⁻¹ t),
        point hc (EmbeddedContact.StandardTube.polar r⁻¹ t)) := by
    have he : (plane hc).endPoint OnePoint.infty 1 (r, t) =
        (EmbeddedContact.StandardTube.polar r⁻¹ t : OnePoint ℂ) := by
      refine Eq.trans ?_ (EmbeddedContact.StandardTube.chartInfty_symm_polar hr t)
      show Canon.Models.RiemannSphereOnePoint.chartInfty.symm _ = _
      congr 3
      simp
    rw [he]
    rfl
  have hh : Tendsto (fun r : ℝ => (growthHomeo hc).symm (r⁻¹ ^ 2)) (𝓝[>] 0) atTop :=
    (tendsto_height hc).comp ((tendsto_pow_atTop two_ne_zero).comp tendsto_inv_nhdsGT_zero)
  have hn {r : ℝ} (hr : 0 < r) (t : ℝ) : height hc (EmbeddedContact.StandardTube.polar r⁻¹ t) =
      (growthHomeo hc).symm (r⁻¹ ^ 2) := by
    rw [height, normSq_eq_norm_sq, EmbeddedContact.StandardTube.norm_polar (inv_pos.2 hr)]
  refine ⟨one_pos, fun t => flow c t firstPoint, 2 * Real.pi, 0,
    isReebOrbit_first (zero_lt_one.trans hc) firstPoint_mem, range_flow_first firstPoint_mem, ?_,
    fun W hW => ?_⟩
  · refine (hh.comp tendsto_fst).congr' ?_
    filter_upwards [tendsto_fst.eventually (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with q hq
    rw [show q = (q.1, q.2) from rfl, e q.1 q.2 hq]
    simp [hn hq]
  · rw [nhdsSet_diagonal_eq_uniformity] at hW
    obtain ⟨ε, hε, h⟩ := Metric.mem_uniformity_dist.1 hW
    have hk : Tendsto (fun r : ℝ => Real.exp (-(c * (growthHomeo hc).symm (r⁻¹ ^ 2)))) (𝓝[>] 0)
        (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (hh.const_mul_atTop (zero_lt_one.trans hc))
    filter_upwards [self_mem_nhdsWithin, hk.eventually_lt_const (half_pos hε)] with r (hr : 0 < r)
      hr' t
    rw [e r t hr, Nat.cast_one, one_mul, zero_add]
    refine h (lt_of_pow_lt_pow_left₀ 2 hε.le ((dist_point_le hc (inv_pos.2 hr) t).trans_lt ?_))
    have h1 : second hc (EmbeddedContact.StandardTube.polar r⁻¹ t) < ε / 2 := by
      rw [second, hn hr]
      exact hr'
    have h2 : 0 < second hc (EmbeddedContact.StandardTube.polar r⁻¹ t) := Real.exp_pos _
    nlinarith

/-- The plane is embedded. -/
theorem eq_of_point_eq (hc : 1 < c) {w w' : ℂ} (h : height hc w = height hc w')
    (h' : point hc w = point hc w') : w = w' := by
  have h1 : coords hc w = coords hc w' := congrArg Subtype.val h'
  have h2 : first hc w = first hc w' := by rw [first, first, h]
  have h3 : first hc w' ≠ 0 := (Real.exp_pos _).ne'
  rw [coords_eq, coords_eq, h2] at h1
  refine Complex.ext (mul_left_cancel₀ h3 ?_) (mul_left_cancel₀ h3 ?_)
  · simpa using congrArg (fun y : E4 => y 0) h1
  · simpa using congrArg (fun y : E4 => y 1) h1

/-- **The plane is a holomorphic curve.** -/
theorem isCurve_plane (hc : 1 < c) : (plane hc).IsCurve (form c) (structureMap c) := by
  refine ⟨inferInstanceAs (CompactSpace (OnePoint ℂ)), inferInstanceAs (T2Space (OnePoint ℂ)),
    inferInstanceAs (ConnectedSpace (OnePoint ℂ)),
    Canon.Models.RiemannSphereOnePoint.sphere_isManifold, contMDiffOn_map hc, fun x hx => ?_,
    fun x hx => ?_, ((0 : ℂ) : OnePoint ℂ), (mem_interior_iff hc).2 ⟨0, rfl⟩, fun x hx he => ?_,
    fun h _ h2 => ?_⟩
  · obtain ⟨w, rfl⟩ := (mem_interior_iff hc).1 hx
    exact isHolomorphicAt_plane hc w
  · obtain rfl := Finset.mem_singleton.1 hx
    exact ⟨1, _, 1, isEnd_plane hc⟩
  · obtain ⟨w, rfl⟩ := (mem_interior_iff hc).1 hx
    exact congrArg _ (eq_of_point_eq hc (congrArg Prod.fst he) (congrArg Prod.snd he))
  · have h3 := (mfderiv_point hc 0 h).trans ((projDeriv_plane hc 0 h).symm.trans h2)
    have h4 : coordsDeriv hc 0 h = 0 :=
      (img_mfderiv_point hc 0 h).symm.trans ((congrArg (img (point hc 0)) h3).trans
        (map_zero (mfderiv (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) (point hc 0))))
    have h5 : first hc 0 ≠ 0 := (Real.exp_pos _).ne'
    rw [coordsDeriv_apply] at h4
    refine Complex.ext ?_ ?_
    · simpa [h5] using congrArg (fun y : E4 => y 0) h4
    · simpa [h5] using congrArg (fun y : E4 => y 1) h4

/-- The ends of the plane. -/
theorem hasEnds_plane (hc : 1 < c) :
    (plane hc).HasEnds (form c) (Finsupp.single firstCircle 1) 0 := by
  refine ⟨fun _ => 1, fun _ => firstCircle, fun _ => 1, fun z hz => ?_, ?_, ?_⟩
  · obtain rfl := Finset.mem_singleton.1 hz
    exact isEnd_plane hc
  · simp
  · simp

end Sphere

end ComplementaryLemmas.EllipsoidPlane

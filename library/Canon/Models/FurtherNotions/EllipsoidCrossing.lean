/-
The plane over a closed orbit of the ellipsoid meets a pushed copy of itself once.
-/
import Canon.EmbeddedContact.Index
import Canon.Lemmas.EmbeddedContact.Reparametrisation.Sign
import Canon.Models.FurtherNotions.EllipsoidPlane

/-!
# The plane of the ellipsoid and its pushed copy

The vector field `(z, w) ↦ (-w̄, z̄)` frames the contact planes of the ellipsoid.  The rotations it
generates move the plane over the first circle off its end, and the moved plane meets the plane in
one point, negatively.

## Main results

* `ComplementaryLemmas.EllipsoidPlane.hasRelativeIntersection_plane`: in this frame the relative
  self-intersection number of the plane is `-1`.
-/

noncomputable section

namespace ComplementaryLemmas.EllipsoidPlane

open scoped Manifold ContDiff Topology
open Complex EmbeddedContact Filter Supplements.EllipsoidSphere Manifold Manifold3
open Manifold3.ContactSanity Set

variable {c : ℝ}

/-! ### The frame -/

/-- The field has no zeros. -/
theorem field_ne_zero (x : S3) : field x ≠ 0 := fun h => by
  have h1 : turned x = 0 := (img_field x).symm.trans ((congrArg (img x) h).trans
    (map_zero (mfderiv (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) x)))
  have h2 := sum_sq_of_mem_sphere_fin_four x
  have h3 (i : Fin 4) : turned x i = 0 := by rw [h1]; rfl
  have := h3 0
  have := h3 1
  have := h3 2
  have := h3 3
  simp_all [turned]

section Sphere

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace

/-- The field frames the contact planes over the end of the plane. -/
theorem isFramedSurface_plane (hc : 1 < c) : IsFramedSurface (form c) field (plane hc) := by
  obtain ⟨h1, h2, -, h3, h4, -, h5, -⟩ := isCurve_plane hc
  refine ⟨h3, h1, h2, h4, fun p hp => ?_⟩
  obtain ⟨σ, C, m, h⟩ := h5 p hp
  exact ⟨σ, C, m, h, fun y _ => ⟨(frame_spec (zero_lt_one.trans hc) y).1, field_ne_zero y⟩,
    fun _ _ => contMDiff_field.continuous.continuousAt⟩

end Sphere

/-! ### The motion along the frame -/

/-- The map of four-space that moves by the angle `ε` along the field. -/
def pushCoords (ε : ℝ) (y : E4) : E4 := Real.cos ε • y + Real.sin ε • turned y

/-- The motion of the sphere along the field. -/
def push (ε : ℝ) (x : S3) : S3 :=
  ⟨pushCoords ε x, by
    have h := sum_sq_of_mem_sphere_fin_four x
    have h1 := Real.cos_sq_add_sin_sq ε
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [pushCoords, turned, Fin.sum_univ_four]
    linear_combination h + ((x : E4) 0 ^ 2 + (x : E4) 1 ^ 2 + (x : E4) 2 ^ 2 + (x : E4) 3 ^ 2) * h1⟩

/-- The motion is smooth. -/
theorem contMDiff_push :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun r : ℝ × S3 => push r.1 r.2 := by
  have h : ContDiff ℝ ∞ fun q : ℝ × E4 => pushCoords q.1 q.2 := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp [pushCoords, turned] <;> fun_prop
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, E4) ∞
      ((fun q : ℝ × E4 => pushCoords q.1 q.2) ∘ fun q : ℝ × S3 => (q.1, (q.2 : E4))) :=
    h.contMDiff.comp (contMDiff_fst.prodMk_space (contMDiff_val.comp contMDiff_snd))
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  exact ContMDiff.codRestrict_sphere (n := 3) h1 fun q => (push q.1 q.2).2

/-- The motion starts at the identity. -/
theorem push_zero (x : S3) : push 0 x = x := Subtype.ext (by simp [push, pushCoords])

/-- The motion starts along the field. -/
theorem hasMFDerivAt_push (x : S3) : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => push t x) 0
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (show E3 from field x)) := by
  have h : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => push t x) 0 :=
    (contMDiff_push.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) 0
  have h1 : HasDerivAt (fun t => (push t x : E4)) (turned x) 0 := by
    have h2 := (Real.hasDerivAt_cos 0).smul_const (x : E4) |>.add
      ((Real.hasDerivAt_sin 0).smul_const (turned x))
    refine h2.congr_deriv ?_
    simp
  have key (y : S3) (hy : y = x) (v : E3) (hv : img y v = turned x) : v = field x := by
    subst hy
    exact img_injective y (hv.trans (img_field y).symm)
  have h3 := key _ (push_zero x) _ (Supplements.EllipsoidSphere.img_mfderiv h h1)
  have h4 : (show ℝ →L[ℝ] E3 from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => push t x) 0) =
      (ContinuousLinearMap.id ℝ ℝ).smulRight (show E3 from field x) :=
    ContinuousLinearMap.ext_ring (h3.trans (one_smul ℝ _).symm)
  exact h4 ▸ h.hasMFDerivAt

/-- The volume form on the tangent vectors at a crossing. -/
theorem volume_crossing (hc : 0 < c) {x : S3} {σ κ τ a h C S : ℝ}
    (hx : (x : E4) = !₂[-σ, 0, κ, 0]) {A B A' D : E3}
    (hA : img x A = !₂[a * κ, 0, a * σ, 0]) (hB : img x B = !₂[0, τ, 0, 0])
    (hA' : img x A' = !₂[a * κ, 0, a * σ, 0]) (hD : img x D = !₂[0, τ * C, 0, -(τ * S)]) :
    volume (form c) x ![(-h, A), (0, B), (h, A'), (0, D)] =
      -(4 * h * a * τ ^ 2 * S / weight c x ^ 2) := by
  have hw := (weight_pos hc x).ne'
  have h1 := sum_sq_of_mem_sphere_fin_four x
  obtain rfl : A' = A := img_injective x (hA'.trans hA.symm)
  have fA : GaugeAnalysis.formAt (form c) x A' = 0 := by
    refine (GaugeAnalysis.covector_apply _ _).trans ((form_apply c x A').trans ?_)
    rw [hA, hx]
    simp
  have fB : GaugeAnalysis.formAt (form c) x B = -(σ * τ) / weight c x := by
    refine (GaugeAnalysis.covector_apply _ _).trans ((form_apply c x B).trans ?_)
    rw [hB, hx]
    simp
  have fD : GaugeAnalysis.formAt (form c) x D = -(σ * τ * C + κ * τ * S) / weight c x := by
    refine (GaugeAnalysis.covector_apply _ _).trans ((form_apply c x D).trans ?_)
    rw [hD, hx]
    simp
    ring
  have form_eq (v : E3) : form c x (fun _ => v) = GaugeAnalysis.formAt (form c) x v :=
    (GaugeAnalysis.covector_apply _ _).symm
  have cB : GaugeAnalysis.curvatureAt (form c) x A' B = 2 * (a * κ * τ) / weight c x +
      2 * (a * σ * κ * (c - 1)) / weight c x * (σ * τ / weight c x) := by
    refine (GaugeAnalysis.bilinear_apply _ _ _).trans ((extDeriv_form hc x A' B).trans ?_)
    rw [form_eq, form_eq, fA, fB, hA, hB, hx]
    simp
    ring
  have cD : GaugeAnalysis.curvatureAt (form c) x A' D =
      2 * (a * κ * τ * C - a * σ * τ * S) / weight c x + 2 * (a * σ * κ * (c - 1)) / weight c x *
        ((σ * τ * C + κ * τ * S) / weight c x) := by
    refine (GaugeAnalysis.bilinear_apply _ _ _).trans ((extDeriv_form hc x A' D).trans ?_)
    rw [form_eq, form_eq, fA, fD, hA, hD, hx]
    simp
    ring
  have h2 : σ ^ 2 + κ ^ 2 = 1 := by
    rw [hx] at h1
    simpa using h1
  rw [volume_eq]
  simp only [fA, fB, fD, cB, cD, curvatureAt_swap x B A']
  field_simp
  linear_combination (-(4 * h * a * τ ^ 2 * S * weight c x)) * h2

/-! ### The crossing -/

/-- The height of the crossing, by half the angle of the motion. -/
def level (c b : ℝ) : ℝ := -(Real.log (Real.cos b) / c)

/-- The distance of the crossing from the centre. -/
def radius (c b : ℝ) : ℝ := Real.sin b * Real.exp (level c b)

/-- The height at the crossing. -/
theorem height_radius (hc : 1 < c) {b : ℝ} (hb : 0 < Real.cos b) {w : ℂ}
    (hw : normSq w = radius c b ^ 2) : height hc w = level c b := by
  have h0 : 0 < c := zero_lt_one.trans hc
  refine (growthHomeo hc).symm_apply_eq.2 (hw.trans (show _ = growth c (level c b) from ?_))
  have h1 : Real.exp (2 * (1 - c) * level c b) = Real.exp (level c b) ^ 2 * Real.cos b ^ 2 := by
    rw [← Real.exp_log hb, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    unfold level
    push_cast
    field_simp
    ring
  have h2 : Real.exp (2 * level c b) = Real.exp (level c b) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [growth, h1, h2, radius]
  linear_combination Real.exp (level c b) ^ 2 * Real.cos_sq_add_sin_sq b

/-- The coordinates at the crossing. -/
theorem second_radius (hc : 1 < c) {b : ℝ} (hb : 0 < Real.cos b) {w : ℂ}
    (hw : height hc w = level c b) : first hc w * Real.exp (level c b) = 1 ∧
      second hc w = Real.cos b := by
  have h0 : c ≠ 0 := (zero_lt_one.trans hc).ne'
  refine ⟨by rw [first, hw, ← Real.exp_add, neg_add_cancel, Real.exp_zero], ?_⟩
  rw [second, hw, level, mul_neg, neg_neg, mul_div_cancel₀ _ h0, Real.exp_log hb]

/-- **The plane meets its pushed copy once.** -/
theorem crossing_iff (hc : 1 < c) {b : ℝ} (h1 : 0 < Real.cos b) (h2 : 0 < Real.sin b) (w w' : ℂ) :
    height hc w = height hc w' ∧ point hc w = push (2 * b) (point hc w') ↔
      w = -(radius c b : ℂ) ∧ w' = radius c b := by
  have hs := Real.cos_sq_add_sin_sq b
  have hp (w' : ℂ) : pushCoords (2 * b) (coords hc w') =
      !₂[Real.cos (2 * b) * (first hc w' * w'.re) - Real.sin (2 * b) * second hc w',
        Real.cos (2 * b) * (first hc w' * w'.im),
        Real.cos (2 * b) * second hc w' + Real.sin (2 * b) * (first hc w' * w'.re),
        -(Real.sin (2 * b) * (first hc w' * w'.im))] := by
    rw [coords_eq]
    ext i
    fin_cases i <;> simp [pushCoords, turned]
    ring
  constructor
  · rintro ⟨h, h'⟩
    have e : coords hc w = pushCoords (2 * b) (coords hc w') := congrArg Subtype.val h'
    have hf : first hc w = first hc w' := by rw [first, first, h]
    have hk : second hc w = second hc w' := by rw [second, second, h]
    rw [hp, coords_eq, hf, hk, Real.cos_two_mul, Real.sin_two_mul] at e
    have e0 := congrArg (fun y : E4 => y 0) e
    have e1 := congrArg (fun y : E4 => y 1) e
    have e2 := congrArg (fun y : E4 => y 2) e
    have e3 := congrArg (fun y : E4 => y 3) e
    simp at e0 e1 e2 e3
    have hf0 : first hc w' ≠ 0 := (Real.exp_pos _).ne'
    have hk0 : 0 < second hc w' := Real.exp_pos _
    have i' : w'.im = 0 := by simpa [h1.ne', h2.ne', hf0] using e3
    have i0 : w.im = 0 := by simpa [i', hf0] using e1
    have h3 := sq_first_add hc w'
    rw [i'] at h3
    have h4 : Real.sin b * second hc w' = Real.cos b * (first hc w' * w'.re) := by
      refine mul_left_cancel₀ h2.ne' ?_
      linear_combination e2 / 2 + second hc w' * hs
    have h5 : second hc w' = Real.cos b := by
      refine (sq_eq_sq₀ hk0.le h1.le).1 ?_
      linear_combination Real.cos b ^ 2 * h3 - second hc w' ^ 2 * hs +
        (Real.sin b * second hc w' + Real.cos b * (first hc w' * w'.re)) * h4
    have h6 : first hc w' * w'.re = Real.sin b := by
      refine mul_left_cancel₀ h1.ne' ?_
      rw [← h4, h5, mul_comm]
    have h7 : height hc w' = level c b := by
      rw [level, ← h5, second, Real.log_exp]
      field_simp
    obtain ⟨h8, -⟩ := second_radius hc h1 h7
    rw [h5, h6] at e0
    refine ⟨Complex.ext ?_ (by simp [i0]), Complex.ext ?_ (by simp [i'])⟩
    · rw [neg_re, ofReal_re, radius]
      linear_combination Real.exp (level c b) * e0 - w.re * h8
    · rw [ofReal_re, radius]
      linear_combination Real.exp (level c b) * h6 - w'.re * h8
  · rintro ⟨rfl, rfl⟩
    have h3 : height hc (-(radius c b : ℂ)) = level c b := height_radius hc h1 (by simp [sq])
    have h4 : height hc (radius c b : ℂ) = level c b := height_radius hc h1 (by simp [sq])
    obtain ⟨h5, h6⟩ := second_radius hc h1 h3
    obtain ⟨h7, h8⟩ := second_radius hc h1 h4
    have hr : radius c b = Real.sin b * Real.exp (level c b) := rfl
    refine ⟨h3.trans h4.symm, Subtype.ext ?_⟩
    show coords hc _ = pushCoords (2 * b) (coords hc _)
    rw [hp, coords_eq, h6, h8, Real.cos_two_mul, Real.sin_two_mul]
    ext i
    fin_cases i
    · simp
      linear_combination -Real.sin b * h5 - (2 * Real.cos b ^ 2 - 1) * Real.sin b * h7 -
        (first hc (-radius c b : ℂ) + (2 * Real.cos b ^ 2 - 1) * first hc (radius c b)) * hr
    · simp
    · simp
      linear_combination -(2 * Real.cos b * Real.sin b ^ 2) * h7 - 2 * Real.cos b * hs -
        2 * Real.sin b * Real.cos b * first hc (radius c b) * hr
    · simp

/-- The derivative of the pushed plane. -/
theorem img_mfderiv_push (hc : 1 < c) (ε : ℝ) (w v : ℂ) :
    img (push ε (point hc w)) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w => push ε (point hc w)) w v) =
      pushCoords ε (coordsDeriv hc w v) := by
  let L : E4 →L[ℝ] E4 := LinearMap.toContinuousLinearMap
    { toFun := pushCoords ε
      map_add' := fun x y => by ext i; fin_cases i <;> simp [pushCoords, turned] <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [pushCoords, turned] <;> ring }
  exact EllipsoidPlane.img_mfderiv (f := fun w => push ε (point hc w))
    ((contMDiff_push.comp (contMDiff_const.prodMk (contMDiff_point hc))).mdifferentiable
      (by simp) w)
    (L.hasFDerivAt.comp w (hasFDerivAt_coords hc w)) v

section Sphere

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace

/-- The copy of the plane that is moved by the angle `ε`. -/
def pushedMap (hc : 1 < c) (ε : ℝ) (z : OnePoint ℂ) : ℝ × S3 :=
  (((plane hc).map z).1, push ε ((plane hc).map z).2)

/-- The tangent vectors of the plane. -/
theorem pairDeriv_plane (hc : 1 < c) (w v : ℂ) :
    pairDeriv (plane hc).map (w : OnePoint ℂ) v =
      (rise hc w v, (show E3 from mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (point hc) w v)) :=
  Prod.ext (heightDeriv_plane hc w v) ((projDeriv_plane hc w v).trans (mfderiv_point hc w v).symm)

/-- The tangent vectors of the pushed plane. -/
theorem pairDeriv_pushedMap (hc : 1 < c) (ε : ℝ) (w v : ℂ) :
    pairDeriv (pushedMap hc ε) (w : OnePoint ℂ) v = (rise hc w v,
      (show E3 from mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w => push ε (point hc w)) w v)) :=
  Prod.ext (heightDeriv_plane hc w v) (congrArg (fun L : ℂ →L[ℝ] E3 => L v)
    (StandardTube.hasMFDerivAt_of_coe (g := fun z => (pushedMap hc ε z).2)
      ((contMDiff_push.comp (contMDiff_const.prodMk (contMDiff_point hc))).mdifferentiable
        (by simp) w).hasMFDerivAt).mfderiv)

/-- **The crossing is negative.** -/
theorem intersectionSign_crossing (hc : 1 < c) {b : ℝ} (h1 : 0 < Real.cos b)
    (h2 : 0 < Real.sin b) : intersectionSign (form c) (plane hc).map (pushedMap hc (2 * b))
      ((-(radius c b : ℂ) : ℂ) : OnePoint ℂ) ((radius c b : ℂ) : OnePoint ℂ) = -1 := by
  have h0 : 0 < c := zero_lt_one.trans hc
  have hs := Real.cos_sq_add_sin_sq b
  obtain ⟨h3, h4⟩ := (crossing_iff hc h1 h2 _ _).2 ⟨rfl, rfl⟩
  have h5 : height hc (radius c b : ℂ) = level c b := height_radius hc h1 (by simp [sq])
  obtain ⟨h6, h7⟩ := second_radius hc h1 h5
  have hr : first hc (radius c b) * radius c b = Real.sin b :=
    (show _ = first hc (radius c b) * (Real.sin b * Real.exp (level c b)) from rfl).trans
      (by linear_combination Real.sin b * h6)
  have hf : first hc (-(radius c b : ℂ)) = first hc (radius c b) := by rw [first, first, h3]
  have hk : second hc (-(radius c b : ℂ)) = Real.cos b := by rw [← h7, second, second, h3]
  have hw : weight c (point hc (radius c b)) = weight c (point hc (-(radius c b : ℂ))) := by
    rw [weight_point, weight_point, hf, hk, h7]
    simp
  have hW := weight_pos h0 (point hc (-(radius c b : ℂ)))
  have hx : (point hc (-(radius c b : ℂ)) : E4) = !₂[-Real.sin b, 0, Real.cos b, 0] := by
    refine (coords_eq hc _).trans ?_
    rw [hf, hk, ← hr]
    simp
  set r := radius c b with hrdef
  set x := point hc (-(r : ℂ)) with hxdef
  set τ := first hc (r : ℂ) with hτ
  have hW' : weight c x = Real.sin b ^ 2 + c * Real.cos b ^ 2 := by
    rw [hx]
    simp [weight]
  set W := weight c x with hWdef
  have hA : img x (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (point hc) (-(r : ℂ)) (1 : ℂ)) =
      !₂[c * Real.cos b * τ / W * Real.cos b, 0, c * Real.cos b * τ / W * Real.sin b, 0] := by
    refine (img_mfderiv_point hc (-(r : ℂ)) 1).trans ?_
    rw [coordsDeriv_apply, hf, hk]
    ext i
    fin_cases i <;> simp [rise, hf, ← hxdef, ← hWdef]
    · field_simp
      linear_combination τ * hW' - τ * (τ * r + Real.sin b) * hr
    · field_simp
      linear_combination τ * hr
  have hB : img x (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (point hc) (-(r : ℂ)) I) = !₂[0, τ, 0, 0] := by
    refine (img_mfderiv_point hc (-(r : ℂ)) I).trans ?_
    rw [coordsDeriv_apply, hf, hk]
    ext i
    fin_cases i <;> simp [rise, hf]
  have hA' : img x (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w => push (2 * b) (point hc w)) r (1 : ℂ)) =
      !₂[c * Real.cos b * τ / W * Real.cos b, 0, c * Real.cos b * τ / W * Real.sin b, 0] := by
    have h := img_mfderiv_push hc (2 * b) r 1
    rw [← h4, coordsDeriv_apply, h7] at h
    refine h.trans ?_
    ext i
    fin_cases i <;> simp [rise, hw, pushCoords, turned, Real.cos_two_mul, Real.sin_two_mul, ← hτ]
    · field_simp
      linear_combination τ * (2 * Real.cos b ^ 2 - 1) * hW' + 2 * τ * c * Real.cos b ^ 2 * hs +
        (2 * Real.cos b ^ 2 * Real.sin b * c * τ -
          τ * (2 * Real.cos b ^ 2 - 1) * (τ * r + Real.sin b)) * hr
    · field_simp
      linear_combination 2 * Real.sin b * τ * hW' -
        (τ * (2 * Real.cos b ^ 2 - 1) * c + 2 * Real.sin b * τ * (τ * r + Real.sin b)) * hr
  have hD : img x (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w => push (2 * b) (point hc w)) r I) =
      !₂[0, τ * Real.cos (2 * b), 0, -(τ * Real.sin (2 * b))] := by
    have h := img_mfderiv_push hc (2 * b) r I
    rw [← h4, coordsDeriv_apply, h7] at h
    refine h.trans ?_
    ext i
    fin_cases i <;> simp [rise, pushCoords, turned, ← hτ]
    · ring
    · ring
  have e1 : rise hc (-(r : ℂ)) 1 = -(τ ^ 2 * r / W) := by
    simp [rise, hf, ← hxdef, ← hWdef]
    ring
  have e2 : rise hc (-(r : ℂ)) I = 0 := by simp [rise]
  have e3 : rise hc (r : ℂ) 1 = τ ^ 2 * r / W := by
    simp [rise, hw, ← hτ]
    ring
  have e4 : rise hc (r : ℂ) I = 0 := by simp [rise]
  have h := volume_crossing (h := τ ^ 2 * r / W) h0 hx hA hB hA' hD
  unfold EmbeddedContact.intersectionSign
  rw [pairDeriv_plane, pairDeriv_plane, pairDeriv_pushedMap, pairDeriv_pushedMap, e1, e2, e3, e4]
  refine (congrArg (fun a : ℝ => ((SignType.sign a : SignType) : ℤ)) h).trans ?_
  have hr0 : 0 < r := mul_pos h2 (Real.exp_pos _)
  have hτ0 : 0 < τ := Real.exp_pos _
  have h8 : 0 < Real.sin (2 * b) := by
    rw [Real.sin_two_mul]
    positivity
  rw [sign_neg (neg_neg_of_pos (by positivity))]
  rfl

/-- **The relative self-intersection number of the plane** in this frame is `-1`. -/
theorem hasRelativeIntersection_plane (hc : 1 < c) :
    HasRelativeIntersection (form c) field (plane hc) (plane hc) (-1) := by
  refine ⟨isFramedSurface_plane hc, isFramedSurface_plane hc, push, contMDiff_push, push_zero,
    hasMFDerivAt_push, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
  have h1 : 0 < Real.cos (ε / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hε.1, Real.pi_pos],
    by linarith [hε.2]⟩
  have h2 : 0 < Real.sin (ε / 2) := Real.sin_pos_of_pos_of_lt_pi (half_pos hε.1)
    (by linarith [hε.1, hε.2])
  have e : 2 * (ε / 2) = ε := by ring
  have hs := intersectionSign_crossing hc h1 h2
  rw [e] at hs
  have hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (pushedMap hc ε) (plane hc).interior :=
    (contMDiff_fst.comp_contMDiffOn (contMDiffOn_map hc)).prodMk
      ((contMDiff_push.comp (contMDiff_const.prodMk contMDiff_id)).comp_contMDiffOn
        (contMDiff_snd.comp_contMDiffOn (contMDiffOn_map hc)))
  refine ⟨pushedMap hc ε, {(((-(radius c (ε / 2) : ℂ) : ℂ) : OnePoint ℂ),
    ((radius c (ε / 2) : ℂ) : OnePoint ℂ))}, ⟨hg, ∅, fun _ => pushedMap hc ε, isCompact_empty,
      empty_subset _, hg.continuousOn.comp continuousOn_snd fun _ hq => hq.2,
      fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ => rfl⟩, ?_, fun r hr => ?_, ?_⟩
  · ext ⟨z, z'⟩
    rw [Finset.coe_singleton, mem_singleton_iff, Prod.mk_inj]
    constructor
    · rintro ⟨rfl, rfl⟩
      obtain ⟨h3, h4⟩ := (crossing_iff hc h1 h2 _ _).2 ⟨rfl, rfl⟩
      rw [e] at h4
      exact ⟨⟨(mem_interior_iff hc).2 ⟨_, rfl⟩, (mem_interior_iff hc).2 ⟨_, rfl⟩⟩, Prod.ext h3 h4⟩
    · rintro ⟨⟨hz, hz'⟩, h⟩
      obtain ⟨w, rfl⟩ := (mem_interior_iff hc).1 hz
      obtain ⟨w', rfl⟩ := (mem_interior_iff hc).1 hz'
      have h3 := (crossing_iff hc h1 h2 w w').1
        ⟨congrArg Prod.fst h, (congrArg Prod.snd h).trans (by rw [e]; rfl)⟩
      exact ⟨congrArg _ h3.1, congrArg _ h3.2⟩
  · obtain rfl := Finset.mem_singleton.1 hr
    exact hs.trans_ne (by decide)
  · rw [Finset.sum_singleton]
    exact hs

end Sphere

end ComplementaryLemmas.EllipsoidPlane

/-
Two small circles of the 3-sphere on the two sides of two great 2-spheres, and the four discs
that push them into the equatorial 2-sphere.
-/
import Canon.Lemmas.Manifold3.UnknotTwoBridge

/-!
# A trivial link of two components and its diagram of genus zero

The unit sphere of `ℝ⁴` is split into the hemispheres `0 ≤ x₃` and `x₃ ≤ 0`.  The two circles

`t ↦ (± 2/3, ± 2/3, cos t / 3, sin t / 3)`

lie on the two sides of the great 2-sphere `x₁ = 0`, and on the two sides of the great 2-sphere
`x₀ = 0`.  Each crosses the equatorial 2-sphere `x₃ = 0` twice, at the parameters `0` and `π`.
The half of each circle in the hemisphere `0 ≤ x₃` bounds a disc together with an arc of the
equatorial sphere, namely the part `0 ≤ x₃` of the spherical cap `x₀ = x₁`, `2/3 ≤ |x₀|` on the
side of the circle; the other half bounds the part `x₃ ≤ 0` of the same cap.  The caps miss both
great 2-spheres.

All four discs are parametrised by the unit disc of the complex plane, so that the lower half of
the unit circle goes to the arc of the link and the upper half to the arc of the equatorial
sphere.

## Main definitions

* `Manifold3.UnlinkDiagram.unlink`: the two circles, as a link of two components.
* `Manifold3.UnlinkDiagram.wPt`, `Manifold3.UnlinkDiagram.zPt`: the four crossing points.
* `Manifold3.UnlinkDiagram.disc`: the four discs.
-/

noncomputable section

namespace Manifold3

open Set Metric Topology

open scoped Manifold RealInnerProductSpace ContDiff

namespace UnlinkDiagram

open UnknotDiagram (rad rad_nonneg sq_rad abs_im_le_rad rad_eq_im_iff rad_eq_neg_im_iff
  continuous_rad re_sq_add_im_sq_le)

open UnknotTwoBridge (lower upper mem_lower_iff mem_upper_iff mem_lower_inter_upper_iff sign
  sign_zero sign_one sign_sq sign_eq_neg_of_ne ne_zero_of_sq_eq_one lowerCircle upperCircle
  exists_cos_eq_sin_eq fact_finrank)

attribute [local instance] fact_finrank

/-! ### The link -/

/-- The point of `ℝ⁴` at the parameter `t` of the circle on the side `σ`. -/
def circleVec (σ t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[σ * (2 / 3), σ * (2 / 3), Real.cos t / 3, Real.sin t / 3]

/-- The circles lie on the unit sphere. -/
theorem circleVec_mem {σ : ℝ} (hσ : σ ^ 2 = 1) (t : ℝ) :
    circleVec σ t ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  mem_sphere_fin_four (by nlinarith [Real.sin_sq_add_cos_sq t])

/-- The circles are smooth curves. -/
theorem contDiff_circleVec (σ : ℝ) : ContDiff ℝ ∞ (circleVec σ) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · change ContDiff ℝ ∞ fun _ : ℝ => σ * (2 / 3)
    fun_prop
  · change ContDiff ℝ ∞ fun _ : ℝ => σ * (2 / 3)
    fun_prop
  · change ContDiff ℝ ∞ fun t : ℝ => Real.cos t / 3
    fun_prop
  · change ContDiff ℝ ∞ fun t : ℝ => Real.sin t / 3
    fun_prop

/-- The circles have period `2 π`. -/
theorem circleVec_add_two_pi (σ t : ℝ) : circleVec σ (t + 2 * Real.pi) = circleVec σ t := by
  simp [circleVec]

/-- Two parameters with the same point on circles of the sides `σ` and `τ`: the sides agree and
the parameters differ by a multiple of `2 π`. -/
theorem eq_of_circleVec_eq {σ τ s t : ℝ} (h : circleVec σ s = circleVec τ t) :
    σ = τ ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : σ * (2 / 3) = τ * (2 / 3) := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 0) h
  have h2 : Real.cos s / 3 = Real.cos t / 3 :=
    congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 2) h
  have h3 : Real.sin s / 3 = Real.sin t / 3 :=
    congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 3) h
  have hcos : Real.cos s = Real.cos t := by linarith
  have hsin : Real.sin s = Real.sin t := by linarith
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcos hsin)
  exact ⟨by linarith, k, by rw [hk]; ring⟩

/-- The velocity of the circles vanishes nowhere. -/
theorem deriv_circleVec_ne_zero (σ t : ℝ) : deriv (circleVec σ) t ≠ 0 := by
  intro h0
  have hdiff : DifferentiableAt ℝ (circleVec σ) t :=
    ((contDiff_circleVec σ).differentiable (by simp)).differentiableAt
  have h1 : HasDerivAt (circleVec σ) 0 t := h0 ▸ hdiff.hasDerivAt
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    (-Real.sin t) • EuclideanSpace.proj 2 + Real.cos t • EuclideanSpace.proj 3
  have h2 : HasDerivAt (fun s => L (circleVec σ s)) (L 0) t :=
    L.hasFDerivAt.comp_hasDerivAt t h1
  have h3 : (fun s => L (circleVec σ s)) = fun s : ℝ => Real.sin (s - t) / 3 := by
    funext s
    change -Real.sin t * (Real.cos s / 3) + Real.cos t * (Real.sin s / 3) = _
    rw [Real.sin_sub]
    ring
  have h5 : HasDerivAt (fun s : ℝ => Real.sin (s - t) / 3) (1 / 3) t := by
    have := (((hasDerivAt_id t).sub_const t).sin).div_const 3
    simpa using this
  rw [h3] at h2
  have h7 := h2.unique h5
  simp only [map_zero] at h7
  norm_num at h7

/-- The two signs are different. -/
theorem sign_injective : Function.Injective sign := by
  intro i j h
  by_contra hij
  have h1 := sign_eq_neg_of_ne hij
  have h2 := ne_zero_of_sq_eq_one (sign_sq i)
  rw [← h] at h1
  exact h2 (by linarith)

/-- The circles `t ↦ (± 2/3, ± 2/3, cos t / 3, sin t / 3)`, as a link of two components in the
3-sphere: the component `0` has the sign `+` and the component `1` the sign `-`. -/
def unlink : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 where
  toFun i t := ⟨circleVec (sign i) t, circleVec_mem (sign_sq i) t⟩
  contMDiff' i := Manifold.contMDiff_sphere_of_contDiff (contDiff_circleVec (sign i)) _
  periodic' i t := Subtype.ext (circleVec_add_two_pi (sign i) t)
  mfderiv_ne_zero' i t :=
    Manifold.mfderiv_sphere_ne_zero_of_deriv_ne_zero
      ((Manifold.contMDiff_sphere_of_contDiff (contDiff_circleVec (sign i)) _).mdifferentiableAt
        (by simp))
      (deriv_circleVec_ne_zero (sign i) t)
  injective' i j s t h :=
    ⟨sign_injective (eq_of_circleVec_eq (congrArg Subtype.val h)).1,
      (eq_of_circleVec_eq (congrArg Subtype.val h)).2⟩

/-- The point of `ℝ⁴` at the parameter `t` of the component `i`. -/
theorem coe_unlink (i : Fin 2) (t : ℝ) :
    ((unlink i t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      circleVec (sign i) t := rfl

/-- The last coordinate of the link. -/
theorem unlink_three (i : Fin 2) (t : ℝ) : (unlink i t).1 3 = Real.sin t / 3 := rfl

/-- The link is in the lower hemisphere at the parameters with `0 ≤ sin t`. -/
theorem unlink_mem_lower_iff (i : Fin 2) (t : ℝ) : unlink i t ∈ lower ↔ 0 ≤ Real.sin t := by
  rw [mem_lower_iff, unlink_three]
  constructor <;> intro h <;> linarith

/-- The link is in the upper hemisphere at the parameters with `sin t ≤ 0`. -/
theorem unlink_mem_upper_iff (i : Fin 2) (t : ℝ) : unlink i t ∈ upper ↔ Real.sin t ≤ 0 := by
  rw [mem_upper_iff, unlink_three]
  constructor <;> intro h <;> linarith

/-- The points of the link are the points of the sphere whose first two coordinates are both
`2/3` or both `-2/3`. -/
theorem mem_carrier_unlink_iff (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ unlink.carrier ↔ ∃ i, x.1 0 = sign i * (2 / 3) ∧ x.1 1 = sign i * (2 / 3) := by
  constructor
  · intro hx
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact ⟨i, rfl, rfl⟩
  · rintro ⟨i, h0, h1⟩
    have hs := sphere_fin_four_sq x
    have hσ := sign_sq i
    obtain ⟨t, hc, hsn⟩ := exists_cos_eq_sin_eq (p := 3 * x.1 2) (q := 3 * x.1 3) (by
      rw [h0, h1] at hs
      nlinarith)
    refine mem_iUnion.2 ⟨i, t, Subtype.ext ?_⟩
    rw [coe_unlink]
    ext j
    fin_cases j
    · exact h0.symm
    · exact h1.symm
    · change Real.cos t / 3 = x.1 2
      rw [hc]
      ring
    · change Real.sin t / 3 = x.1 3
      rw [hsn]
      ring

/-! ### The crossing points -/

/-- The point at which the component `i` passes from the lower to the upper hemisphere: the
point `(± 2/3, ± 2/3, -1/3, 0)` of parameter `π`. -/
def wPt (i : Fin 2) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  unlink i Real.pi

/-- The point at which the component `i` passes from the upper to the lower hemisphere: the
point `(± 2/3, ± 2/3, 1/3, 0)` of parameter `0`. -/
def zPt (i : Fin 2) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  unlink i 0

/-- The coordinates of the points where the link passes from the lower to the upper
hemisphere. -/
theorem coe_wPt (i : Fin 2) :
    (wPt i).1 = !₂[sign i * (2 / 3), sign i * (2 / 3), -1 / 3, 0] := by
  change circleVec (sign i) Real.pi = _
  simp [circleVec]

/-- The coordinates of the points where the link passes from the upper to the lower
hemisphere. -/
theorem coe_zPt (i : Fin 2) :
    (zPt i).1 = !₂[sign i * (2 / 3), sign i * (2 / 3), 1 / 3, 0] := by
  change circleVec (sign i) 0 = _
  simp [circleVec]

/-- At the point `wPt i` the component `i` passes from the lower to the upper hemisphere, and at
the point `zPt i` from the upper to the lower hemisphere. -/
theorem crosses (i : Fin 2) : ∃ s t ε : ℝ, 0 < ε ∧ unlink i s = wPt i ∧ unlink i t = zPt i ∧
    ∀ u ∈ Ioo 0 ε, unlink i (s - u) ∉ upper ∧ unlink i (s + u) ∉ lower ∧
      unlink i (t - u) ∉ lower ∧ unlink i (t + u) ∉ upper := by
  refine ⟨Real.pi, 0, Real.pi, Real.pi_pos, rfl, rfl, fun u hu => ?_⟩
  have h : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [unlink_mem_upper_iff, Real.sin_pi_sub]
    linarith
  · rw [unlink_mem_lower_iff, add_comm, Real.sin_add_pi]
    linarith
  · rw [unlink_mem_lower_iff, zero_sub, Real.sin_neg]
    linarith
  · rw [unlink_mem_upper_iff, zero_add]
    linarith

/-- The four crossing points lie on the equatorial sphere. -/
theorem wPt_three (i : Fin 2) : (wPt i).1 3 = 0 := by
  rw [coe_wPt]
  rfl

/-- The four crossing points lie on the equatorial sphere. -/
theorem zPt_three (i : Fin 2) : (zPt i).1 3 = 0 := by
  rw [coe_zPt]
  rfl

/-- The link meets the equatorial sphere exactly in the four crossing points. -/
theorem carrier_inter : unlink.carrier ∩ (lower ∩ upper) = range wPt ∪ range zPt := by
  ext x
  constructor
  · rintro ⟨hx, hS⟩
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
    rw [mem_lower_inter_upper_iff, unlink_three] at hS
    have hsin : Real.sin t = 0 := by linarith
    have h1 := Real.sin_sq_add_cos_sq t
    rw [hsin] at h1
    have hc : Real.cos t ^ 2 = 1 ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hc with hc | hc
    · refine Or.inr ⟨j, Subtype.ext ?_⟩
      rw [coe_zPt, coe_unlink, circleVec, hc, hsin, zero_div]
    · refine Or.inl ⟨j, Subtype.ext ?_⟩
      rw [coe_wPt, coe_unlink, circleVec, hc, hsin, zero_div]
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨mem_iUnion.2 ⟨i, mem_range_self _⟩, (mem_lower_inter_upper_iff _).2 (wPt_three i)⟩
    · exact ⟨mem_iUnion.2 ⟨i, mem_range_self _⟩, (mem_lower_inter_upper_iff _).2 (zPt_three i)⟩

/-- No crossing point of the first kind is a crossing point of the second kind. -/
theorem disjoint_range_wPt_zPt : Disjoint (range wPt) (range zPt) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  have h := congrArg Subtype.val hj
  rw [coe_wPt, coe_zPt] at h
  have h2 : (1 / 3 : ℝ) = -1 / 3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
  norm_num at h2

/-- The two great circles and the two points where the link passes from the lower to the upper
hemisphere form a pointed Heegaard diagram of genus zero with two basepoints. -/
theorem isPointedHeegaardDiagram_wPt :
    IsPointedHeegaardDiagram 0 2 lower upper (fun _ => lowerCircle) (fun _ => upperCircle)
      wPt := by
  refine isPointedHeegaardDiagram_greatCircles_of_mul_neg (fun _ _ => rfl) (fun _ _ => rfl)
    wPt_three ?_ ?_
  · change sign 0 * (2 / 3) * (sign 1 * (2 / 3)) < 0
    rw [sign_zero, sign_one]
    norm_num
  · change sign 0 * (2 / 3) * (sign 1 * (2 / 3)) < 0
    rw [sign_zero, sign_one]
    norm_num

/-- The two great circles and the two points where the link passes from the upper to the lower
hemisphere form a pointed Heegaard diagram of genus zero with two basepoints. -/
theorem isPointedHeegaardDiagram_zPt :
    IsPointedHeegaardDiagram 0 2 lower upper (fun _ => lowerCircle) (fun _ => upperCircle)
      zPt := by
  refine isPointedHeegaardDiagram_greatCircles_of_mul_neg (fun _ _ => rfl) (fun _ _ => rfl)
    zPt_three ?_ ?_
  · change sign 0 * (2 / 3) * (sign 1 * (2 / 3)) < 0
    rw [sign_zero, sign_one]
    norm_num
  · change sign 0 * (2 / 3) * (sign 1 * (2 / 3)) < 0
    rw [sign_zero, sign_one]
    norm_num

/-! ### The four discs -/

/-- The height at the point `x` of the unit disc: zero on the upper half of the unit circle, and
a third of the half-width `√(1 - (re x)²)` on the lower half. -/
def lift (x : ℂ) : ℝ :=
  (rad x - x.im) / 6

/-- The common absolute value of the first two coordinates at the point `x` of the unit disc. -/
def side (x : ℂ) : ℝ :=
  √((1 - (x.re / 3) ^ 2 - lift x ^ 2) / 2)

/-- The height is not negative. -/
theorem lift_nonneg {x : ℂ} (hx : ‖x‖ ≤ 1) : 0 ≤ lift x := by
  have h := abs_le.1 (abs_im_le_rad hx)
  unfold lift
  linarith

/-- The height is at most a third of the half-width. -/
theorem lift_le {x : ℂ} (hx : ‖x‖ ≤ 1) : lift x ≤ rad x / 3 := by
  have h := abs_le.1 (abs_im_le_rad hx)
  unfold lift
  linarith

/-- The height vanishes exactly on the upper half of the unit circle. -/
theorem lift_eq_zero_iff {x : ℂ} (hx : ‖x‖ ≤ 1) : lift x = 0 ↔ ‖x‖ = 1 ∧ 0 ≤ x.im := by
  rw [← rad_eq_im_iff hx]
  unfold lift
  constructor <;> intro h <;> linarith

/-- The height is a third of the half-width exactly on the lower half of the unit circle. -/
theorem lift_eq_iff {x : ℂ} (hx : ‖x‖ ≤ 1) : lift x = rad x / 3 ↔ ‖x‖ = 1 ∧ x.im ≤ 0 := by
  rw [← rad_eq_neg_im_iff hx]
  unfold lift
  constructor <;> intro h <;> linarith

/-- The last two coordinates of a point of the discs lie in the disc of radius `1/3`. -/
theorem sq_add_sq_le {x : ℂ} (hx : ‖x‖ ≤ 1) : (x.re / 3) ^ 2 + lift x ^ 2 ≤ 1 / 9 := by
  have h1 := sq_rad hx
  have h2 := lift_nonneg hx
  have h3 := lift_le hx
  have h4 := rad_nonneg x
  nlinarith

/-- The square of the first two coordinates. -/
theorem sq_side {x : ℂ} (hx : ‖x‖ ≤ 1) :
    side x ^ 2 = (1 - (x.re / 3) ^ 2 - lift x ^ 2) / 2 :=
  Real.sq_sqrt (by linarith [sq_add_sq_le hx])

/-- The first two coordinates are at least `2/3` in absolute value. -/
theorem two_thirds_le_side {x : ℂ} (hx : ‖x‖ ≤ 1) : 2 / 3 ≤ side x := by
  have h := sq_add_sq_le hx
  have h1 := sq_side hx
  have h0 : 0 ≤ side x := Real.sqrt_nonneg _
  by_contra hlt
  rw [not_le] at hlt
  nlinarith

/-- The first two coordinates are `± 2/3` exactly on the lower half of the unit circle. -/
theorem side_eq_iff {x : ℂ} (hx : ‖x‖ ≤ 1) : side x = 2 / 3 ↔ ‖x‖ = 1 ∧ x.im ≤ 0 := by
  rw [← lift_eq_iff hx]
  have h1 := sq_side hx
  have h2 := sq_rad hx
  have h3 := lift_nonneg hx
  have h4 := lift_le hx
  have h5 := rad_nonneg x
  have h0 : 0 ≤ side x := Real.sqrt_nonneg _
  constructor
  · intro h
    rw [h] at h1
    nlinarith
  · intro h
    rw [h] at h1
    nlinarith

/-- The height is continuous. -/
theorem continuous_lift : Continuous lift := by
  have h := continuous_rad
  unfold lift
  fun_prop

/-- The first two coordinates are continuous. -/
theorem continuous_side : Continuous side := by
  have h := continuous_lift
  exact Real.continuous_sqrt.comp (by fun_prop)

/-- The point of `ℝ⁴` at the point `x` of the unit disc, for the disc on the side `σ`, in the
hemisphere `0 ≤ τ x₃`. -/
def discVec (σ τ : ℝ) (x : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[σ * side x, σ * side x, x.re / 3, τ * lift x]

/-- The discs lie on the unit sphere. -/
theorem discVec_mem {σ τ : ℝ} (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    discVec σ τ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  mem_sphere_fin_four (by
    have h := sq_side hx
    rw [mul_pow, mul_pow, hσ, hτ, one_mul, one_mul, h]
    ring)

/-- The parametrisation of the discs is continuous. -/
theorem continuous_discVec (σ τ : ℝ) : Continuous (discVec σ τ) := by
  have h1 := continuous_lift
  have h2 := continuous_side
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · change Continuous fun x : ℂ => σ * side x
    fun_prop
  · change Continuous fun x : ℂ => σ * side x
    fun_prop
  · change Continuous fun x : ℂ => x.re / 3
    fun_prop
  · change Continuous fun x : ℂ => τ * lift x
    fun_prop

/-- The disc on the side `σ` in the hemisphere `0 ≤ τ x₃`: it is bounded by the arc of the link
in that hemisphere and by an arc of the equatorial sphere. -/
def disc (σ τ : ℝ) (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1) (x : closedBall (0 : ℂ) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨discVec σ τ x, discVec_mem hσ hτ (mem_closedBall_zero_iff.1 x.2)⟩

/-- The discs are embedded. -/
theorem isEmbedding_disc (σ τ : ℝ) (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1) :
    IsEmbedding (disc σ τ hσ hτ) := by
  have hc : Continuous (disc σ τ hσ hτ) :=
    ((continuous_discVec σ τ).comp continuous_subtype_val).subtype_mk _
  refine (hc.isClosedEmbedding fun x y h => Subtype.ext ?_).isEmbedding
  have h' : discVec σ τ x = discVec σ τ y := congrArg Subtype.val h
  have h2 : (x : ℂ).re / 3 = (y : ℂ).re / 3 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h'
  have h3 : τ * lift x = τ * lift y := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h'
  have hre : (x : ℂ).re = (y : ℂ).re := by linarith
  have hl : lift x = lift y := mul_left_cancel₀ (ne_zero_of_sq_eq_one hτ) h3
  have hrad : rad x = rad y := by
    unfold rad
    rw [hre]
  refine Complex.ext hre ?_
  unfold lift at hl
  linarith

/-- The first two coordinates of a disc have the sign `σ`. -/
theorem disc_zero (σ τ : ℝ) (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1) (x : closedBall (0 : ℂ) 1) :
    (disc σ τ hσ hτ x).1 0 = σ * side x ∧ (disc σ τ hσ hτ x).1 1 = σ * side x :=
  ⟨rfl, rfl⟩

/-- The first two coordinates of a disc are positive on the side `σ`. -/
theorem disc_pos (σ τ : ℝ) (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1) (x : closedBall (0 : ℂ) 1) :
    0 < σ * (disc σ τ hσ hτ x).1 0 ∧ 0 < σ * (disc σ τ hσ hτ x).1 1 := by
  have hx := two_thirds_le_side (mem_closedBall_zero_iff.1 x.2)
  have h : σ * (σ * side x) = side x := by rw [← mul_assoc, ← sq, hσ, one_mul]
  rw [(disc_zero σ τ hσ hτ x).1, (disc_zero σ τ hσ hτ x).2, h]
  exact ⟨by linarith, by linarith⟩

/-- The last coordinate of a disc. -/
theorem disc_three (σ τ : ℝ) (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1) (x : closedBall (0 : ℂ) 1) :
    (disc σ τ hσ hτ x).1 3 = τ * lift x := rfl

/-- A disc meets the link along the image of the lower half of the unit circle. -/
theorem disc_mem_carrier_iff (i : Fin 2) (τ : ℝ) (hτ : τ ^ 2 = 1) (x : closedBall (0 : ℂ) 1) :
    disc (sign i) τ (sign_sq i) hτ x ∈ unlink.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0 := by
  have hx := mem_closedBall_zero_iff.1 x.2
  have hs := two_thirds_le_side hx
  rw [mem_carrier_unlink_iff, ← side_eq_iff hx]
  constructor
  · rintro ⟨j, h0, -⟩
    rw [(disc_zero _ _ _ _ x).1] at h0
    by_cases hij : j = i
    · rw [hij] at h0
      exact mul_left_cancel₀ (ne_zero_of_sq_eq_one (sign_sq i)) h0
    · rw [sign_eq_neg_of_ne (Ne.symm hij)] at h0
      have h1 : sign i * (side x + 2 / 3) = 0 := by linarith
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 (ne_zero_of_sq_eq_one (sign_sq i))
      · linarith
  · intro h
    exact ⟨i, by rw [(disc_zero _ _ _ _ x).1, h], by rw [(disc_zero _ _ _ _ x).2, h]⟩

/-- The point of the lower half of the unit circle over the parameter `t` of the link in the
hemisphere `0 ≤ τ x₃`. -/
theorem disc_eq_unlink (i : Fin 2) {τ : ℝ} (hτ : τ ^ 2 = 1) {t : ℝ}
    (ht : 0 ≤ τ * Real.sin t) :
    ∃ x : closedBall (0 : ℂ) 1, disc (sign i) τ (sign_sq i) hτ x = unlink i t := by
  have h1 := Real.sin_sq_add_cos_sq t
  have hn : ‖(⟨Real.cos t, -(τ * Real.sin t)⟩ : ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
    nlinarith
  have hrad : rad ⟨Real.cos t, -(τ * Real.sin t)⟩ = τ * Real.sin t := by
    rw [(rad_eq_neg_im_iff hn.le).2 ⟨hn, by simpa using ht⟩]
    simp
  have hlift : lift ⟨Real.cos t, -(τ * Real.sin t)⟩ = τ * Real.sin t / 3 := by
    unfold lift
    rw [hrad]
    simp only
    ring
  have hside : side ⟨Real.cos t, -(τ * Real.sin t)⟩ = 2 / 3 :=
    (side_eq_iff hn.le).2 ⟨hn, by simpa using ht⟩
  refine ⟨⟨⟨Real.cos t, -(τ * Real.sin t)⟩, mem_closedBall_zero_iff.2 hn.le⟩, Subtype.ext ?_⟩
  change discVec (sign i) τ ⟨Real.cos t, -(τ * Real.sin t)⟩ = circleVec (sign i) t
  have e : τ * (τ * Real.sin t / 3) = Real.sin t / 3 := by
    linear_combination (Real.sin t / 3) * hτ
  unfold discVec circleVec
  rw [hside, hlift, e]

/-! ### The arcs of the link in the two hemispheres -/

/-- In the hemisphere `0 ≤ τ x₃` the link consists of two arcs, each of which bounds a disc
together with an arc of the equatorial sphere; the discs miss every family of circles that lies
in the great 2-sphere `x₀ = 0` or in the great 2-sphere `x₁ = 0`. -/
theorem arcs {ι : Type*} (γ : ι → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hγ : ∀ i u, (γ i u).1 0 = 0 ∨ (γ i u).1 1 = 0) {τ : ℝ} (hτ : τ ^ 2 = 1)
    {A B : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hA : ∀ x, x ∈ A ↔ 0 ≤ τ * x.1 3) (hB : ∀ x, x ∈ B ↔ τ * x.1 3 ≤ 0) :
    ∃ D : Fin 2 → closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ i, IsEmbedding (D i) ∧ range (D i) ⊆ A \ circleSet γ) ∧
      (Pairwise fun i j => Disjoint (range (D i)) (range (D j))) ∧
      (∀ i (x : closedBall (0 : ℂ) 1), D i x ∈ B ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
      (∀ i (x : closedBall (0 : ℂ) 1),
        D i x ∈ unlink.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧
      unlink.carrier ∩ A ⊆ ⋃ i, range (D i) := by
  have hττ : ∀ r : ℝ, τ * (τ * r) = r := fun r => by rw [← mul_assoc, ← sq, hτ, one_mul]
  refine ⟨fun i => disc (sign i) τ (sign_sq i) hτ, fun i => ⟨isEmbedding_disc _ _ _ _, ?_⟩,
    fun i j hij => ?_, fun i x => ?_, fun i x => disc_mem_carrier_iff i τ hτ x, ?_⟩
  · rintro _ ⟨x, rfl⟩
    have hx := mem_closedBall_zero_iff.1 x.2
    refine ⟨?_, fun hc => ?_⟩
    · rw [hA, disc_three, hττ]
      exact lift_nonneg hx
    · obtain ⟨j, u, hu⟩ := mem_circleSet.1 hc
      have hu' : γ j u = disc (sign i) τ (sign_sq i) hτ x := hu
      have h := disc_pos (sign i) τ (sign_sq i) hτ x
      rw [← hu'] at h
      rcases hγ j u with h0 | h0
      · rw [h0, mul_zero] at h
        exact lt_irrefl _ h.1
      · rw [h0, mul_zero] at h
        exact lt_irrefl _ h.2
  · change Disjoint (range (disc (sign i) τ (sign_sq i) hτ))
      (range (disc (sign j) τ (sign_sq j) hτ))
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have h1 := (disc_pos (sign i) τ (sign_sq i) hτ x).1
    have h2 := (disc_pos (sign j) τ (sign_sq j) hτ y).1
    rw [hy, sign_eq_neg_of_ne hij] at h2
    linarith
  · have hx := mem_closedBall_zero_iff.1 x.2
    rw [hB, disc_three, hττ, ← lift_eq_zero_iff hx]
    exact ⟨fun h => le_antisymm h (lift_nonneg hx), fun h => h.le⟩
  · rintro y ⟨hy, hl⟩
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hy
    rw [hA, unlink_three] at hl
    obtain ⟨x, hx⟩ := disc_eq_unlink j hτ (t := t) (by
      have h3 : τ * (Real.sin t / 3) = τ * Real.sin t / 3 := by ring
      linarith)
    exact mem_iUnion.2 ⟨j, x, hx⟩

/-- In the lower hemisphere the link consists of two arcs, each of which bounds a disc together
with an arc of the equatorial sphere; the discs miss every family of circles in the great
2-sphere `x₁ = 0`. -/
theorem lower_arcs {ι : Type*} (α : ι → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hα : ∀ i u, (α i u).1 1 = 0) :
    ∃ D : Fin 2 → closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ i, IsEmbedding (D i) ∧ range (D i) ⊆ lower \ circleSet α) ∧
      (Pairwise fun i j => Disjoint (range (D i)) (range (D j))) ∧
      (∀ i (x : closedBall (0 : ℂ) 1), D i x ∈ upper ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
      (∀ i (x : closedBall (0 : ℂ) 1),
        D i x ∈ unlink.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧
      unlink.carrier ∩ lower ⊆ ⋃ i, range (D i) :=
  arcs α (fun i u => Or.inr (hα i u)) (τ := 1) (by norm_num)
    (fun x => by rw [mem_lower_iff, one_mul]) (fun x => by rw [mem_upper_iff, one_mul])

/-- In the upper hemisphere the link consists of two arcs, each of which bounds a disc together
with an arc of the equatorial sphere; the discs miss every family of circles in the great
2-sphere `x₀ = 0`. -/
theorem upper_arcs {ι : Type*} (β : ι → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hβ : ∀ i u, (β i u).1 0 = 0) :
    ∃ D : Fin 2 → closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ i, IsEmbedding (D i) ∧ range (D i) ⊆ upper \ circleSet β) ∧
      (Pairwise fun i j => Disjoint (range (D i)) (range (D j))) ∧
      (∀ i (x : closedBall (0 : ℂ) 1), D i x ∈ lower ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
      (∀ i (x : closedBall (0 : ℂ) 1),
        D i x ∈ unlink.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧
      unlink.carrier ∩ upper ⊆ ⋃ i, range (D i) :=
  arcs β (fun i u => Or.inl (hβ i u)) (τ := -1) (by norm_num)
    (fun x => by rw [mem_upper_iff, neg_one_mul, neg_nonneg])
    (fun x => by rw [mem_lower_iff, neg_one_mul, neg_nonpos])

end UnlinkDiagram

end Manifold3

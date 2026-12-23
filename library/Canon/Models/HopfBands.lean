import Canon.Models.FramedUnlinkSigned
import Canon.Models.LinkingNumber.MeridianCurves

/-!
# A framed Hopf link made of two flat bands

Two annuli, one around the unit circle of the plane `z = 0` and one around a meridian curve in the
plane `y = 0`, thickened slightly across their planes, form a framed link with linking matrix
`!![0, 1; 1, 0]`.

## Main results

* `HopfBands.isSelfLinkingNumber_scaledBand`: a band of parallel curves in an embedded plane has
  self-linking number `0`.
* `HopfBands.isLinkingMatrix_hopfPair`: the linking matrix of the two bands.
-/

open Set Function Real
open scoped unitInterval ContDiff

noncomputable section

namespace HopfBands

/-- The radius at the level `v` of a band: `1` at the core. -/
def radius (v : ℝ) : ℝ := 1 + (2 * v - 1) / 40

/-- The radius is positive on the band. -/
theorem radius_pos {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : 0 < radius v := by
  unfold radius; linarith [hv.1]

/-- An immersed and embedded plane in space. -/
structure Plane where
  /-- The map of the plane. -/
  toFun : ℂ → EuclideanSpace ℝ (Fin 3)
  /-- The map is smooth. -/
  contDiff : ContDiff ℝ ∞ toFun
  /-- The map is injective. -/
  injective : Injective toFun
  /-- The map is an immersion. -/
  immersive : ∀ w, Injective (fderiv ℝ toFun w)

/-- The band of the images of the circles of radius `radius v` in an embedded plane. -/
def scaledBand (P : Plane) : KnottedBand where
  toFun p := P.toFun ((radius p.2 : ℂ) * (p.1 : ℂ))
  contDiff' := P.contDiff.comp <| by
    simp only [radius, Circle.coe_exp]
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => 1 + (2 * p.2 - 1) / 40 := by fun_prop
    exact (Complex.ofRealCLM.contDiff.comp h).mul
      (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const))
  injOn' := by
    rintro ⟨z, u⟩ ⟨-, hu⟩ ⟨z', u'⟩ ⟨-, hu'⟩ h
    have h' := P.injective h
    have hr := congrArg (fun x : ℂ => ‖x‖) h'
    simp only [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs,
      abs_of_pos (radius_pos hu), abs_of_pos (radius_pos hu')] at hr
    have : u = u' := by unfold radius at hr; linarith
    subst this
    exact Prod.ext (Circle.ext (mul_left_cancel₀ (by exact_mod_cast (radius_pos hu).ne') h')) rfl
  linearIndependent' t u hu := by
    have hP := fun w => (P.contDiff.differentiable (by simp) w).hasFDerivAt
    have ht : HasDerivAt (fun t : ℝ => (radius u : ℂ) * (Circle.exp t : ℂ))
        ((radius u : ℂ) * (Circle.exp t * Complex.I)) t := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp.const_mul
        (radius u : ℂ)
      simpa [Circle.coe_exp] using this
    have hu' : HasDerivAt (fun u : ℝ => (radius u : ℂ) * (Circle.exp t : ℂ))
        (((1 / 20 : ℝ) : ℂ) * Circle.exp t) u := by
      have h1 : HasDerivAt radius (1 / 20) u :=
        (((((hasDerivAt_id' u).const_mul 2).sub_const 1).div_const 40).const_add 1).congr_deriv
          (by norm_num)
      exact h1.ofReal_comp.mul_const _
    have e1 : deriv (fun t => P.toFun ((radius u : ℂ) * (Circle.exp t : ℂ))) t =
        fderiv ℝ P.toFun ((radius u : ℂ) * Circle.exp t)
          ((radius u : ℂ) * (Circle.exp t * Complex.I)) :=
      ((hP _).comp_hasDerivAt t ht).deriv
    have e2 : deriv (fun u => P.toFun ((radius u : ℂ) * (Circle.exp t : ℂ))) u =
        fderiv ℝ P.toFun ((radius u : ℂ) * Circle.exp t) (((1 / 20 : ℝ) : ℂ) * Circle.exp t) :=
      ((hP _).comp_hasDerivAt u hu').deriv
    rw [e1, e2]
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    rw [← map_smul, ← map_smul, ← map_add, ← map_zero (fderiv ℝ P.toFun
      ((radius u : ℂ) * Circle.exp t))] at hxy
    have h0 := P.immersive _ hxy
    simp only [Complex.real_smul] at h0
    have h1 : ((x : ℂ) * radius u * Complex.I + y * ((1 / 20 : ℝ) : ℂ)) * Circle.exp t = 0 := by
      rw [← h0]; ring
    have h2 := (mul_eq_zero.1 h1).resolve_right (Circle.exp t).coe_ne_zero
    have hre := congrArg Complex.re h2
    have him := congrArg Complex.im h2
    simp at hre him
    exact ⟨him.resolve_right (radius_pos hu).ne', hre⟩

/-- The plane spans the core of its band. -/
def scaledDisk (P : Plane) : (scaledBand P).core.SpanningDisk where
  toFun := P.toFun
  contDiff' := P.contDiff
  injective_fderiv' w _ := P.immersive w
  boundary' z := by
    change P.toFun z = P.toFun ((radius (1 / 2) : ℂ) * z)
    norm_num [radius]

/-- A band in an embedded plane has self-linking number `0`: the disk of its core misses the
parallel curve outside it. -/
theorem isSelfLinkingNumber_scaledBand (P : Plane) : (scaledBand P).IsSelfLinkingNumber 0 := by
  have hint : (scaledDisk P).intersections (scaledBand P).pushoff = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun w ⟨hw, z, hz⟩ => ?_
    have h := P.injective hz
    rw [Metric.mem_closedBall, dist_zero_right, ← h, norm_mul, Circle.norm_coe,
      Complex.norm_real, Real.norm_eq_abs] at hw
    norm_num [radius] at hw
  refine ⟨Set.disjoint_left.2 ?_, scaledDisk P,
    ⟨by rw [hint]; exact finite_empty, by rw [hint]; simp⟩, ?_⟩
  · rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
    have := (scaledBand P).injOn' ⟨mem_univ z', ⟨zero_le_one, le_rfl⟩⟩
      ⟨mem_univ z, ⟨by norm_num, by norm_num⟩⟩ hz'
    simp only [Prod.mk.injEq] at this
    norm_num at this
  · rw [ParametrizedKnot.SpanningDisk.intersectionNumber, hint, finsum_mem_empty]

/-- The plane `z = 0`. -/
def horizontal : Plane where
  toFun := ⇑MeridianCurves.planeMap
  contDiff := MeridianCurves.planeMap.contDiff
  injective a b h := by
    have h0 := congrArg (· 0) h; have h1 := congrArg (· 1) h
    simp [MeridianCurves.planeMap_apply] at h0 h1
    exact Complex.ext h0 h1
  immersive w a b h := by
    rw [ContinuousLinearMap.fderiv] at h
    have h0 := congrArg (· 0) h; have h1 := congrArg (· 1) h
    simp [MeridianCurves.planeMap_apply] at h0 h1
    exact Complex.ext h0 h1

/-- The chart `w ↦ (exp (2 re w), 0, -2 im w)` of the half-plane `y = 0`, `x > 0`. -/
def verticalMap (w : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  exp (2 * w.re) • !₂[1, 0, 0] + (-2 * w.im) • !₂[0, 0, 1]

/-- The chart is smooth. -/
theorem contDiff_verticalMap : ContDiff ℝ ∞ verticalMap := by
  have h1 : ContDiff ℝ ∞ fun w : ℂ => w.re := Complex.reCLM.contDiff
  have h2 : ContDiff ℝ ∞ fun w : ℂ => w.im := Complex.imCLM.contDiff
  exact ((contDiff_const.mul h1).exp.smul contDiff_const).add
    ((contDiff_const.mul h2).smul contDiff_const)

/-- The derivative of the chart. -/
theorem hasFDerivAt_verticalMap (w : ℂ) :
    HasFDerivAt verticalMap
      ((exp (2 * w.re) • (2 : ℝ) • Complex.reCLM).smulRight
          (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
        ((-2 : ℝ) • Complex.imCLM).smulRight (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) w :=
  (((Complex.reCLM.hasFDerivAt.const_mul (2 : ℝ)).exp).smul_const _).add
    ((Complex.imCLM.hasFDerivAt.const_mul (-2 : ℝ)).smul_const _)

/-- The half-plane `y = 0`, `x > 0`. -/
def vertical : Plane where
  toFun := verticalMap
  contDiff := contDiff_verticalMap
  injective a b h := by
    have h0 := congrArg (· 0) h; have h2 := congrArg (· 2) h
    simp [verticalMap] at h0 h2
    exact Complex.ext h0 h2
  immersive w a b h := by
    rw [(hasFDerivAt_verticalMap w).fderiv] at h
    have h0 := congrArg (· 0) h; have h2 := congrArg (· 2) h
    simp [(Real.exp_pos _).ne'] at h0 h2
    exact Complex.ext h0 h2

/-- The coordinate `r θ` of the point `(θ, s)` of a thickened band, `r ∈ [19/20, 21/20]`. -/
def thicken (θ : Circle) (s : I) : ℂ := ((1 + ((s : ℝ) - 1 / 2) / 10 : ℝ) : ℂ) * θ

/-- The square of the modulus of `thicken θ s`. -/
theorem thicken_sq (θ : Circle) (s : I) :
    (thicken θ s).re ^ 2 + (thicken θ s).im ^ 2 = (1 + ((s : ℝ) - 1 / 2) / 10) ^ 2 := by
  simp only [thicken, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  linear_combination (1 + ((s : ℝ) - 1 / 2) / 10) ^ 2 * MeridianCurves.circle_sq θ

/-- A point of a thickened band determines the angle and the radial coordinate. -/
theorem thicken_injective {θ θ' : Circle} {s s' : I} (h : thicken θ s = thicken θ' s') :
    θ = θ' ∧ s = s' := by
  have hs := s.2.1; have hs' := s'.2.1
  have hr := congrArg (fun x : ℂ => ‖x‖) h
  simp only [thicken, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs,
    abs_of_pos (show (0 : ℝ) < 1 + ((s : ℝ) - 1 / 2) / 10 by linarith),
    abs_of_pos (show (0 : ℝ) < 1 + ((s' : ℝ) - 1 / 2) / 10 by linarith)] at hr
  obtain rfl : s = s' := Subtype.ext (by linarith)
  refine ⟨Circle.ext (mul_left_cancel₀ ?_ h), rfl⟩
  exact_mod_cast (show (0 : ℝ) < 1 + ((s : ℝ) - 1 / 2) / 10 by linarith).ne'

/-- A thickened flat band around the unit circle of the plane. -/
def flatTube (x : Circle × I × I) : ℝ × ℝ × ℝ :=
  ((thicken x.1 x.2.1).re, (thicken x.1 x.2.1).im, ((x.2.2 : ℝ) - 1 / 2) / 100)

/-- A thickened flat band around the meridian curve. -/
def upTube (x : Circle × I × I) : ℝ × ℝ × ℝ :=
  (exp (2 * (thicken x.1 x.2.1).re), ((x.2.2 : ℝ) - 1 / 2) / 100, -2 * (thicken x.1 x.2.1).im)

/-- The two thickened bands are disjoint. -/
theorem flatTube_ne_upTube (x y : Circle × I × I) : flatTube x ≠ upTube y := by
  intro h
  simp only [flatTube, upTube, Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2⟩ := h
  set a := (thicken x.1 x.2.1).re
  set b := (thicken y.1 y.2.1).re
  have ha := thicken_sq x.1 x.2.1
  have hb := thicken_sq y.1 y.2.1
  have := x.2.1.2.1; have := x.2.1.2.2; have := y.2.1.2.1; have := y.2.1.2.2
  have := x.2.2.2.1; have := x.2.2.2.2; have := y.2.2.2.1; have := y.2.2.2.2
  have hy : (thicken x.1 x.2.1).im ^ 2 ≤ 1 / 100 := by rw [h1]; nlinarith
  have hz : (thicken y.1 y.2.1).im ^ 2 ≤ 1 / 100 := by nlinarith
  have hb2 : 1 / 2 ≤ b ^ 2 := by nlinarith
  have hpos : 0 < a := h0 ▸ Real.exp_pos _
  have ha1 : 3 / 5 < a := by nlinarith
  have ha2 : a < 11 / 10 := by nlinarith
  rcases le_or_gt 0 b with hb0 | hb0
  · have := Real.add_one_le_exp (2 * b)
    have : 1 / 2 ≤ b := by nlinarith
    linarith
  · have := Real.add_one_le_exp (-(2 * b))
    have hb3 : b ≤ -(1 / 2) := by nlinarith
    have hm : exp (2 * b) * exp (-(2 * b)) = 1 := by rw [← Real.exp_add, add_neg_cancel, exp_zero]
    nlinarith [Real.exp_pos (2 * b)]

/-- The framed Hopf link: `false` is the band around the unit circle, `true` the band around the
meridian curve. -/
def hopfPair : FramedLink (ℝ × ℝ × ℝ) where
  ι := Bool
  toFun k := ⟨fun x => cond k (upTube x) (flatTube x), by
    cases k <;> simp only [cond_false, cond_true, upTube, flatTube, thicken] <;> fun_prop⟩
  injective := by
    rintro ⟨k, θ, s, u⟩ ⟨k', θ', s', u'⟩ h
    cases k <;> cases k'
    · simp only [ContinuousMap.coe_mk, cond_false, flatTube, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := thicken_injective (Complex.ext h.1 h.2.1)
      obtain rfl : u = u' := Subtype.ext (by linarith [h.2.2])
      rfl
    · exact (flatTube_ne_upTube _ _ h).elim
    · exact (flatTube_ne_upTube _ _ h.symm).elim
    · simp only [ContinuousMap.coe_mk, cond_true, upTube, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := thicken_injective (θ := θ) (θ' := θ') (s := s) (s' := s')
        (Complex.ext (by linarith [Real.exp_injective h.1]) (by linarith [h.2.2]))
      obtain rfl : u = u' := Subtype.ext (by linarith [h.2.1])
      rfl

/-- The ribbon of a component of `hopfPair` is the band of its plane. -/
theorem ribbonMap_hopfPair (k : Bool) (z : Circle) (v : I) :
    ((scaledBand (cond k vertical horizontal)).toFun (z, v) 0,
      (scaledBand (cond k vertical horizontal)).toFun (z, v) 1,
      (scaledBand (cond k vertical horizontal)).toFun (z, v) 2) =
      hopfPair.ribbonMap (k, z, v) := by
  cases k <;> simp [scaledBand, horizontal, vertical, verticalMap, MeridianCurves.planeMap_apply,
    FramedLink.ribbonMap, FramedLink.band, hopfPair, flatTube, upTube, thicken, radius,
    Prod.ext_iff]
  all_goals exact ⟨Or.inl (by ring), Or.inl (by ring)⟩

/-- Both components of `hopfPair` have framing `0`. -/
theorem isFramingNumber_hopfPair (k : hopfPair.ι) : hopfPair.IsFramingNumber k 0 :=
  FramedUnlink.isFramingNumber_of_band _ (isSelfLinkingNumber_scaledBand _) (ribbonMap_hopfPair k)

/-- The core knot of a component. -/
def hopfCore (k : Bool) : ParametrizedKnot :=
  cond k (MeridianCurves.meridianKnot (-2) (by norm_num)) MeridianCurves.unitCircle

/-- The core knot lies on the core of the ribbon, parametrised alike. -/
theorem hopfCore_coords (k : Bool) (z : Circle) :
    (hopfCore k z 0, hopfCore k z 1, hopfCore k z 2) =
      hopfPair.toFun k (z, ⟨1 / 2, by norm_num, by norm_num⟩,
        ⟨1 / 2, by norm_num, by norm_num⟩) := by
  cases k <;> simp [hopfCore, MeridianCurves.meridianKnot_apply, MeridianCurves.unitCircle_apply,
    hopfPair, flatTube, upTube, thicken]

/-- The core lies in the ribbon, with a constant homotopy there to the middle of the band. -/
theorem hopfCore_homotopy (k : Bool) :
    range (fun θ : Circle => (hopfCore k θ 0, hopfCore k θ 1, hopfCore k θ 2)) ⊆
      range (fun p : Circle × I => hopfPair.ribbonMap (k, p)) ∧
    ∃ H : C(I × Circle, ℝ × ℝ × ℝ),
      (∀ θ : Circle, H (0, θ) = (hopfCore k θ 0, hopfCore k θ 1, hopfCore k θ 2)) ∧
      (∀ θ : Circle, H (1, θ) = hopfPair.toFun k (θ, ⟨1 / 2, by norm_num, by norm_num⟩,
        ⟨1 / 2, by norm_num, by norm_num⟩)) ∧
      range H ⊆ range fun p : Circle × I => hopfPair.ribbonMap (k, p) := by
  have hb : FramedLink.band ⟨1 / 2, by norm_num, by norm_num⟩ =
      ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext (by norm_num [FramedLink.band])
  refine ⟨?_, ⟨fun p => hopfPair.toFun k (p.2, ⟨1 / 2, by norm_num, by norm_num⟩,
    ⟨1 / 2, by norm_num, by norm_num⟩), by fun_prop⟩, fun θ => (hopfCore_coords k θ).symm,
    fun _ => rfl, ?_⟩
  · rintro _ ⟨θ, rfl⟩
    exact ⟨(θ, ⟨1 / 2, by norm_num, by norm_num⟩),
      by simp only [FramedLink.ribbonMap, hb]; exact (hopfCore_coords k θ).symm⟩
  · rintro _ ⟨⟨t, θ⟩, rfl⟩
    exact ⟨(θ, ⟨1 / 2, by norm_num, by norm_num⟩), by simp only [FramedLink.ribbonMap, hb]; rfl⟩

/-- The linking matrix of the framed Hopf link has `0` on the diagonal and `1` off it. -/
theorem isLinkingMatrix_hopfPair :
    hopfPair.IsLinkingMatrix fun j k : Bool => cond (Bool.xor j k) 1 0 := by
  refine ⟨fun k => ?_, fun j k hjk => ?_⟩
  · have hk : Bool.xor k k = false := Bool.xor_self k
    simp only [hk, cond_false]
    exact isFramingNumber_hopfPair k
  · obtain ⟨hj, hj'⟩ := hopfCore_homotopy j
    obtain ⟨hk, hk'⟩ := hopfCore_homotopy k
    refine ⟨hopfCore j, hopfCore k, ?_, hj, hj', hk, hk'⟩
    cases j <;> cases k <;> first
      | exact absurd rfl hjk
      | exact MeridianCurves.isLinkingNumber_merid_of_neg (-2) (by norm_num) (by norm_num)
      | exact MeridianCurves.isLinkingNumber_merid_circle_of_neg (-2) (by norm_num) (by norm_num)

end HopfBands

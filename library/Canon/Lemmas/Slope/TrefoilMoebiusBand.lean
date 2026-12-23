/-
The Möbius band of the trefoil is a one-sided essential surface of boundary slope 6.
-/
import Canon.Lemmas.Knot.TrefoilBandSegments
import Canon.Lemmas.Manifold3.TubularBoundaryOneSided
import Canon.Lemmas.Slope.TrefoilAnnulus

/-!
# The Möbius band of the trefoil

The trefoil `T(2, 3)` bounds the band `Knot.torusLinkBand 3` with three half twists.  Its part in
the exterior of the trefoil is a Möbius band, properly embedded and one-sided.  The boundary of a
tubular neighbourhood of it is the cabling annulus, which is incompressible and
boundary-incompressible (`Knot.TorusKnotTube.isEssentialSurface_cliffordAnnulus_two_three`).  So the
Möbius band is an essential surface.  It meets the boundary torus of the zero-framed tube in one
circle, which goes once along the knot and six times around it: the boundary slope is `6`.

## Main results

* `Knot.TrefoilBand.not_isTwoSided_torusLinkBand`: the band is one-sided.
* `Knot.TrefoilBand.isSlopeSurface_torusLinkBand`: it is an essential surface of boundary slope
  `6/1`.
* `Knot.TrefoilBand.nonempty_homeomorph_moebiusBandIn`: it is a Möbius band.
-/

open Set Metric Real Topology unitInterval

namespace Knot.TrefoilBand

open TorusKnotTube

/-- The band of the trefoil is a properly embedded surface of the exterior. -/
theorem isProperSubmanifold_torusLinkBand :
    TopManifold.IsProperSubmanifold 3 2 (Subtype.val ⁻¹' torusLinkBand 3 : Set Exterior) := by
  have hπ := pi_pos
  have h0 : TopManifold.IsProperSubmanifold 3 2 (univ ×ˢ {(0 : ℝ)} : Set ((Circle × I) × ℝ)) :=
    TopManifold.isProperSubmanifold_prod_singleton_of_halfSpace (k := 2) (m := 1)
      Manifold3.CompressibleAnnulus.exists_chart_circle_prod_unitInterval
      ⟨TopManifold.realEuclidean.toOpenPartialHomeomorph, mem_univ _⟩
  have hcl : IsClosed (Subtype.val ⁻¹' torusLinkBand 3 : Set Exterior) := by
    have h1 : (Subtype.val ⁻¹' torusLinkBand 3 : Set Exterior) =
        range fun y : Circle × I => sweep (y, 0) := by
      ext x
      constructor
      · exact fun hx => exists_eq_of_mem_torusLinkBand hx
      · rintro ⟨y, rfl⟩
        exact (sweep_mem_torusLinkBand_iff y 0).2 Real.sin_zero
    rw [h1]
    exact (isCompact_range (continuous_sweep.comp (by fun_prop))).isClosed
  refine h0.of_forall_openPartialHomeomorph hcl fun x hx => ?_
  obtain ⟨⟨u₀, a₀⟩, rfl⟩ := exists_eq_of_mem_torusLinkBand hx
  -- on the segments over the half circle around `u₀` the two ends are not exchanged
  let W : Set ((Circle × I) × ℝ) :=
    {p | 0 < ((p.1.1 : ℂ) * (u₀⁻¹ : Circle)).re ∧ p.2 ∈ Ioo (-(π / 2)) (π / 2)}
  have hW : IsOpen W := by
    refine (isOpen_lt continuous_const (Complex.continuous_re.comp ?_)).inter
      (isOpen_Ioo.preimage continuous_snd)
    fun_prop
  have hinj : InjOn sweep W := by
    rintro ⟨⟨u, a⟩, θ⟩ ⟨h1, h2⟩ ⟨⟨u', a'⟩, θ'⟩ ⟨h1', h2'⟩ h3
    rcases (sweep_eq_iff (Ioo_subset_Icc_self h2) (Ioo_subset_Icc_self h2')).1 h3 with
      ⟨h4, h5⟩ | ⟨h4, -⟩
    · exact Prod.ext h4.symm h5.symm
    · exfalso
      have h5 : (u' : ℂ) = -u := congrArg (fun y : Circle × I => (y.1 : ℂ)) h4
      simp only at h1 h1'
      rw [h5, neg_mul, Complex.neg_re] at h1'
      linarith
  have : Nonempty ((Circle × I) × ℝ) := ⟨((u₀, a₀), 0)⟩
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv sweep W)
    continuous_sweep.continuousOn (fun V hV => by
      obtain ⟨V', hV', rfl⟩ := hV
      have h1 : W.domRestrict sweep '' (Subtype.val ⁻¹' V') = sweep '' (W ∩ V') := by
        rw [domRestrict_eq, image_comp, Subtype.image_preimage_coe]
      exact h1 ▸ isOpen_image_sweep (hW.inter hV') fun p hp => hp.1.2) hW
  have hmem : ((u₀, a₀), (0 : ℝ)) ∈ e.source := by
    refine ⟨?_, by constructor <;> linarith⟩
    show 0 < ((u₀ : ℂ) * (u₀⁻¹ : Circle)).re
    rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, Complex.one_re]
    exact one_pos
  refine ⟨e.symm, e.map_source hmem, fun y hy => ?_⟩
  have h1 : e.symm y ∈ W := e.map_target hy
  have h2 : sweep (e.symm y) = y := e.right_inv hy
  generalize e.symm y = p at h1 h2 ⊢
  subst h2
  obtain ⟨y, θ⟩ := p
  refine (sweep_mem_torusLinkBand_iff y θ).trans ⟨fun h3 => ⟨mem_univ _, ?_⟩, fun h3 => ?_⟩
  · exact Real.injOn_sin (Ioo_subset_Icc_self h1.2) ⟨by linarith, by linarith⟩
      (h3.trans Real.sin_zero.symm)
  · rw [show θ = 0 from h3.2, Real.sin_zero]

/-- The band of the trefoil in polar coordinates near the trefoil: it meets the surroundings of the
trefoil in the points straight below the trefoil. -/
theorem polar_mem_torusLinkBand_iff {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {t : ℝ} {z : ℂ}
    (hx : (x : EuclideanSpace ℝ (Fin 4)) = polar 2 3 (t, z)) (hz : ‖z‖ < π / 13) :
    x ∈ torusLinkBand 3 ↔ z.re = 0 ∧ z.im ≤ 0 := by
  have hπ := pi_pos
  have hre := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz)
  have him := abs_lt.1 ((Complex.abs_im_le_norm z).trans_lt hz)
  have hz₁ : (⟨x.1 0, x.1 1⟩ : ℂ) = (cos (π / 4 - z.im) : ℝ) *
      Complex.exp ((3 * t - 2 * z.re : ℝ) * Complex.I) := by
    rw [hx]
    refine Complex.ext ?_ ?_
    · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      simp [polar]
    · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      simp [polar]
  have hz₂ : (⟨x.1 2, x.1 3⟩ : ℂ) = (sin (π / 4 - z.im) : ℝ) *
      Complex.exp ((2 * t + 3 * z.re : ℝ) * Complex.I) := by
    rw [hx]
    refine Complex.ext ?_ ?_
    · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      simp [polar]
    · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      simp [polar]
  rw [mem_torusLinkBand_iff (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) hz₁ hz₂, and_comm]
  refine and_congr ?_ ?_
  · have h1 : 2 * (3 * t - 2 * z.re) - (3 : ℕ) * (2 * t + 3 * z.re) = -(13 * z.re) := by
      push_cast
      ring
    rw [h1, Real.cos_neg, Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)]
    simp
  · rw [← Real.cos_pi_div_two_sub, Real.strictAntiOn_cos.le_iff_ge
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩]
    constructor <;> intro <;> linarith

/-- The points of the boundary torus that lie on the band. -/
theorem torus_apply_mem_torusLinkBand_iff (t θ : ℝ) :
    tube 2 3 gcd_two_three (-(2 * 3)) 0 (t, Complex.exp (θ * Complex.I)) ∈ torusLinkBand 3 ↔
      ∃ m : ℤ, -(π / 2) + m * (2 * π) = θ - 6 * t := by
  have hn : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hρ : SphereTube.rho (t, Complex.exp (θ * Complex.I)) = √2 := by
    unfold SphereTube.rho
    rw [hn]
    norm_num
  have hb : bend 2 3 (-(2 * 3)) (t, Complex.exp (θ * Complex.I)) =
      (tubeRadius : ℝ) * Complex.exp (((θ - 6 * t : ℝ) : ℂ) * Complex.I) := by
    unfold bend SphereTube.twist
    rw [hρ, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hr := tubeRadius_pos
  have hz : ‖bend 2 3 (-(2 * 3)) (t, Complex.exp (θ * Complex.I))‖ < π / 13 := by
    rw [hb, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    exact tubeRadius_lt
  rw [polar_mem_torusLinkBand_iff (z := bend 2 3 (-(2 * 3)) (t, Complex.exp (θ * Complex.I)))
    (coe_tube 2 3 gcd_two_three _ 0 _) hz, hb, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
    ← Real.sin_eq_neg_one_iff]
  have h1 := Real.sin_sq_add_cos_sq (θ - 6 * t)
  constructor
  · rintro ⟨h2, h3⟩
    have h4 := (mul_eq_zero.1 h2).resolve_left hr.ne'
    rw [h4] at h1
    have h5 : sin (θ - 6 * t) ≤ 0 := by
      by_contra h6
      exact absurd h3 (not_le.2 (mul_pos hr (not_le.1 h6)))
    nlinarith
  · intro h2
    rw [h2] at h1 ⊢
    refine ⟨?_, by linarith⟩
    have h3 : cos (θ - 6 * t) = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    rw [h3, mul_zero]

/-- The band meets the boundary torus in one circle, which goes once along the knot and six times
around it. -/
theorem torusLinkBand_inter_boundaryTorus :
    torusLinkBand 3 ∩ (tube 2 3 gcd_two_three (-(2 * 3))).boundaryTorus 0 =
      range fun t : ℝ => tube 2 3 gcd_two_three (-(2 * 3)) 0 (((1 : ℤ) : ℝ) * t + 0,
        Complex.exp ((((6 : ℤ) : ℝ) * t + -(π / 2) : ℝ) * Complex.I)) := by
  ext x
  constructor
  · rintro ⟨hx, hb⟩
    obtain ⟨t, θ, rfl⟩ := (tube 2 3 gcd_two_three (-(2 * 3))).exists_torus_apply_eq 0 hb
    obtain ⟨m, hm⟩ := (torus_apply_mem_torusLinkBand_iff t θ).1 hx
    refine ⟨t, ?_⟩
    show tube 2 3 gcd_two_three (-(2 * 3)) 0 (_, _) = _
    rw [(tube 2 3 gcd_two_three (-(2 * 3))).torus_apply_eq_iff 0]
    refine ⟨⟨0, by push_cast; ring⟩, ⟨-m, ?_⟩⟩
    push_cast
    linarith
  · rintro ⟨t, rfl⟩
    refine ⟨(torus_apply_mem_torusLinkBand_iff _ _).2 ⟨0, by push_cast; ring⟩,
      (tube 2 3 gcd_two_three (-(2 * 3))).torus_apply_mem_boundaryTorus 0 _ _⟩

/-- **The band of the trefoil is one-sided**: its double, the cabling annulus, is connected. -/
theorem not_isTwoSided_torusLinkBand :
    ¬ Manifold3.IsTwoSided (Subtype.val ⁻¹' torusLinkBand 3 : Set Exterior) := by
  obtain ⟨δ, -⟩ := exists_annulusHomeomorph
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have h1 : annulus = range fun y : Circle × I => (δ y : Exterior) := by
    rw [show (fun y : Circle × I => (δ y : Exterior)) = Subtype.val ∘ δ from rfl,
      δ.surjective.range_comp, Subtype.range_coe]
  have h2 : IsCompact annulus := h1 ▸ isCompact_range (by fun_prop)
  have h3 : IsConnected annulus := h1 ▸ isConnected_range (by fun_prop)
  exact isTubularBoundary_torusLinkBand.not_isTwoSided h2 h3

/-- **The band of the trefoil is an essential surface**: its double, the cabling annulus, is
incompressible and boundary-incompressible. -/
theorem isEssentialSurface_torusLinkBand :
    Manifold3.IsEssentialSurface (Subtype.val ⁻¹' torusLinkBand 3 : Set Exterior) := by
  have h1 := isEssentialSurface_cliffordAnnulus_two_three gcd_two_three
  obtain ⟨c, hc, -, hrange⟩ := exists_cliffordCollar gcd_two_three
  have h2 := h1.2.2.1 (hrange ▸ Manifold3.isTwoSided_range_of_isOpenEmbedding_real hc)
  exact ⟨isProperSubmanifold_torusLinkBand,
    ⟨sweep ((1, 0), 0), (sweep_mem_torusLinkBand_iff _ _).2 Real.sin_zero⟩,
    fun h => absurd h not_isTwoSided_torusLinkBand,
    fun _ => ⟨annulus, isTubularBoundary_torusLinkBand, h1.1, h2⟩, h1.2.2.2.2⟩

/-- **The band of the trefoil has the boundary slope `6/1`.** -/
theorem isSlopeSurface_torusLinkBand :
    (tube 2 3 gcd_two_three (-(2 * 3))).IsSlopeSurface (Manifold.sphereOrientation 3)
      (Subtype.val ⁻¹' torusLinkBand 3) 6 1 := by
  refine Tube.isSlopeSurface_iff.2 ⟨isZeroFramed_tube 2 3 gcd_two_three,
    preservesOrientation_tube 2 3 gcd_two_three _, isEssentialSurface_torusLinkBand, ?_⟩
  rw [← Tube.hasSlopeCurves_inter_iff, Subtype.image_preimage_coe, inter_comm _ (torusLinkBand 3),
    inter_assoc,
    inter_eq_right.2 ((tube 2 3 gcd_two_three (-(2 * 3))).boundaryTorus_subset_exterior 0),
    Tube.hasSlopeCurves_inter_iff]
  exact Tube.hasSlopeCurves_of_inter_eq torusLinkBand_inter_boundaryTorus
    (Tube.isSlopeCurve_line _ 0 isCoprime_one_right 0 (-(π / 2)))

/-- **The band of the trefoil is a Möbius band.** -/
theorem nonempty_homeomorph_moebiusBandIn :
    Nonempty (↥(Subtype.val ⁻¹' torusLinkBand 3 : Set Exterior) ≃ₜ
      ↥(Manifold3.moebiusBandIn (closedBall (0 : ℂ) 1))) := by
  have hπ := pi_pos
  have hmem : (0 : ℝ) ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
  -- the two bands are quotients of `S¹ × [0, 1]`
  let f : C(Circle × I, ↥(Subtype.val ⁻¹' torusLinkBand 3 : Set Exterior)) :=
    ⟨fun y => ⟨sweep (y, 0), (sweep_mem_torusLinkBand_iff y 0).2 Real.sin_zero⟩,
      (continuous_sweep.comp (by fun_prop)).subtype_mk _⟩
  have hf : IsQuotientMap f := f.continuous.isClosedMap.isQuotientMap f.continuous fun x => by
    obtain ⟨y, hy⟩ := exists_eq_of_mem_torusLinkBand x.2
    exact ⟨y, Subtype.ext hy⟩
  have hball : ∀ y : Circle × I, ((2 * (y.2 : ℝ) - 1 : ℝ) : ℂ) * y.1 ∈ closedBall (0 : ℂ) 1 := by
    intro y
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_le]
    constructor <;> linarith [y.2.2.1, y.2.2.2]
  let g : C(Circle × I, ↥(Manifold3.moebiusBandIn (closedBall (0 : ℂ) 1))) :=
    ⟨fun y => ⟨(⟨_, hball y⟩, y.1 ^ 2), ⟨(2 * (y.2 : ℝ) - 1, y.1), rfl⟩⟩, by fun_prop⟩
  have hfg : ∀ y y', f y = f y' ↔ g y = g y' := by
    intro y y'
    rw [Subtype.ext_iff]
    refine (sweep_eq_iff hmem hmem).trans ?_
    constructor
    · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
      · rfl
      · refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Circle.ext ?_))
        · show ((2 * (y.2 : ℝ) - 1 : ℝ) : ℂ) * y.1 = ((2 * (σ y.2 : ℝ) - 1 : ℝ) : ℂ) * -(y.1 : ℂ)
          rw [unitInterval.coe_symm_eq]
          push_cast
          ring
        · show (y.1 : ℂ) ^ 2 = (-(y.1 : ℂ)) ^ 2
          ring
    · intro h1
      have h2 : ((2 * (y.2 : ℝ) - 1 : ℝ) : ℂ) * y.1 = ((2 * (y'.2 : ℝ) - 1 : ℝ) : ℂ) * y'.1 :=
        congrArg (fun p : ↥(Manifold3.moebiusBandIn (closedBall (0 : ℂ) 1)) => (p.1.1 : ℂ)) h1
      have h3 : y.1 ^ 2 = y'.1 ^ 2 :=
        congrArg (fun p : ↥(Manifold3.moebiusBandIn (closedBall (0 : ℂ) 1)) => p.1.2) h1
      have h4 : (y'.1 : ℂ) ≠ 0 := Circle.coe_ne_zero _
      rcases sq_eq_sq_circle h3 with h5 | h5
      · rw [h5] at h2
        have h6 : 2 * (y.2 : ℝ) - 1 = 2 * (y'.2 : ℝ) - 1 := by
          exact_mod_cast mul_right_cancel₀ h4 h2
        exact Or.inl ⟨Prod.ext h5.symm (Subtype.ext (by linarith)), rfl⟩
      · refine Or.inr ⟨Prod.ext ?_ (Subtype.ext ?_), neg_zero.symm⟩
        · rw [flip, h5, neg_neg]
        · have h6 : -(2 * (y.2 : ℝ) - 1) = 2 * (y'.2 : ℝ) - 1 := by
            have h7 : ((-(2 * (y.2 : ℝ) - 1) : ℝ) : ℂ) * y'.1 =
                ((2 * (y'.2 : ℝ) - 1 : ℝ) : ℂ) * y'.1 := by
              rw [← h2, h5]
              push_cast
              ring
            exact_mod_cast mul_right_cancel₀ h4 h7
          show (y'.2 : ℝ) = (σ y.2 : ℝ)
          rw [unitInterval.coe_symm_eq]
          linarith
  have hg : IsQuotientMap g := g.continuous.isClosedMap.isQuotientMap g.continuous fun p => by
    obtain ⟨r, u, h1, h2⟩ := (Manifold3.moebiusBandIn_eq _).le p.2
    have h3 : |r| ≤ 1 := by
      have h4 := mem_closedBall_zero_iff.1 p.1.1.2
      rwa [h1, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real] at h4
    have h4 := abs_le.1 h3
    refine ⟨(u, ⟨(r + 1) / 2, by linarith, by linarith⟩), Subtype.ext (Prod.ext (Subtype.ext ?_)
      h2.symm)⟩
    show ((2 * ((r + 1) / 2) - 1 : ℝ) : ℂ) * u = p.1.1
    rw [h1]
    congr 2
    ring
  have hker : Setoid.ker f = Setoid.ker g := Setoid.ext hfg
  exact ⟨hf.homeomorph.symm.trans (hker ▸ hg.homeomorph)⟩

end Knot.TrefoilBand

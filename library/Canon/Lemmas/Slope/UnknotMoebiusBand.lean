/-
The Möbius band of the unknot: one-sided and incompressible, of boundary slope 2, not essential.
-/
import Canon.Lemmas.Knot.TorusLinkBand
import Canon.Lemmas.Manifold3.MoebiusCompact
import Canon.Lemmas.Manifold3.MoebiusRetract
import Canon.Lemmas.Slope.UnknotSlope

/-!
# The Möbius band of the unknot

The great circle of the 3-sphere is the torus knot `T(2, 1)` up to isotopy, so it bounds a Möbius
band.  In the exterior of the zero-framed tube of the great circle this is the band
`Knot.torusLinkBand 1`.  The exterior is a solid torus `D² × S¹`, and the band is the standard
Möbius band of the solid torus: it is one-sided, its fundamental group embeds in that of the
exterior, and it meets the boundary torus in one circle of slope `2`.  It is nevertheless not
essential, since the unknot has no other boundary slope than `0`.

## Main results

* `Knot.SphereTube.image_torusLinkBand`: the band in the coordinates of the solid torus.
* `Knot.SphereTube.hasBoundarySlope_torusLinkBand`: its boundary slope is `2/1`.
* `Knot.SphereTube.not_isTwoSided_torusLinkBand`,
  `Knot.SphereTube.isPi1Injective_torusLinkBand`: it is one-sided and injective on fundamental
  groups.
-/

open Set Metric
open scoped Manifold

namespace Knot.SphereTube

/-- In the coordinates `D² × S¹` of the exterior of the great circle, the band is the standard
Möbius band of the solid torus. -/
theorem image_torusLinkBand :
    exteriorSolidTorus '' (Subtype.val ⁻¹' torusLinkBand 1) =
      Manifold3.moebiusBandIn (closedBall (0 : ℂ) 1) := by
  refine Manifold3.UnknotExterior.image_eq_of_forall_mem_iff _ fun y => ?_
  have hr : 0 < Surgery.Unknot.rad y.1.1 :=
    Manifold3.UnknotExterior.rad_pos' (exteriorHomeomorph y)
  set z₁ : ℂ := ⟨y.1.1 0, y.1.1 1⟩ with hz₁
  set z₂ : ℂ := ⟨y.1.1 2, y.1.1 3⟩ with hz₂
  have h1 : ((exteriorSolidTorus y).1 : ℂ) = (√2 : ℝ) * z₁ := by
    refine Complex.ext ?_ ?_
    · rw [Complex.re_ofReal_mul]; rfl
    · rw [Complex.im_ofReal_mul]; rfl
  have h2 : z₂ = (Surgery.Unknot.rad y.1.1 : ℝ) * ((exteriorSolidTorus y).2 : ℂ) := by
    refine Complex.ext ?_ ?_
    · rw [Complex.re_ofReal_mul]
      exact (mul_div_cancel₀ _ hr.ne').symm
    · rw [Complex.im_ofReal_mul]
      exact (mul_div_cancel₀ _ hr.ne').symm
  have hn : y.1.1 0 ^ 2 + y.1.1 1 ^ 2 ≤ y.1.1 2 ^ 2 + y.1.1 3 ^ 2 := by
    have h3 : 1 / 2 ≤ y.1.1 2 ^ 2 + y.1.1 3 ^ 2 := (exteriorHomeomorph y).2
    linarith [Surgery.Unknot.sphere4_sq y.1]
  show (((exteriorSolidTorus y).1 : ℂ), (exteriorSolidTorus y).2) ∈ Manifold3.moebiusBand ↔
    _ ∧ ∃ r : ℝ, 0 ≤ r ∧ z₁ ^ 2 = r * z₂ ^ 1
  rw [and_iff_right hn, Manifold3.mem_moebiusBand_iff, h1, h2, pow_one]
  have hr' : ((Surgery.Unknot.rad y.1.1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hs : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
  constructor
  · rintro ⟨ρ, u, h3, h4⟩
    refine ⟨ρ ^ 2 / (2 * Surgery.Unknot.rad y.1.1), by positivity, ?_⟩
    have h5 := congrArg (· ^ 2) h3
    simp only [mul_pow, hs] at h5
    rw [h4]
    push_cast
    field_simp
    linear_combination h5
  · rintro ⟨r, hr0, h3⟩
    obtain ⟨u, hu⟩ := Manifold3.exists_circle_sq_eq (exteriorSolidTorus y).2
    have h4 : ((√2 : ℝ) * z₁) ^ 2 =
        ((√(2 * (r * Surgery.Unknot.rad y.1.1)) : ℝ) * (u : ℂ)) ^ 2 := by
      rw [mul_pow, mul_pow, hs, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), h3, ← hu]
      push_cast
      ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4 with h5 | h5
    · exact ⟨_, u, h5, hu.symm⟩
    · exact ⟨-√(2 * (r * Surgery.Unknot.rad y.1.1)), u, by rw [h5]; push_cast; ring, hu.symm⟩

/-- The points of the boundary torus that lie on the band. -/
theorem torus_apply_mem_torusLinkBand_iff (s θ : ℝ) :
    tube 0 0 (s, Complex.exp (θ * Complex.I)) ∈ torusLinkBand 1 ↔ Real.cos (2 * s - θ) = 1 := by
  have hc : 0 < (rho (s, Complex.exp (θ * Complex.I)))⁻¹ := inv_pos.2 (rho_pos _)
  have ht : twist 0 (s, Complex.exp ((θ : ℂ) * Complex.I)) = Complex.exp ((θ : ℂ) * Complex.I) := by
    simp [twist]
  rw [mem_torusLinkBand_iff (α := s) (β := θ) hc hc, and_iff_right le_rfl, Nat.cast_one, one_mul]
  · refine Complex.ext ?_ ?_
    · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      exact tubeFun_apply_zero _ _
    · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      exact tubeFun_apply_one _ _
  · refine Complex.ext ?_ ?_
    · rw [Complex.re_ofReal_mul]
      exact (tubeFun_apply_two _ _).trans (by rw [ht])
    · rw [Complex.im_ofReal_mul]
      exact (tubeFun_apply_three _ _).trans (by rw [ht])

/-- The band meets the boundary torus in one circle, which goes once along the great circle and
twice around it. -/
theorem torusLinkBand_inter_boundaryTorus :
    torusLinkBand 1 ∩ (tube 0).boundaryTorus 0 =
      range fun t : ℝ => tube 0 0 (((1 : ℤ) : ℝ) * t + 0,
        Complex.exp ((((2 : ℤ) : ℝ) * t + 0 : ℝ) * Complex.I)) := by
  ext y
  constructor
  · rintro ⟨hy, hb⟩
    obtain ⟨s, θ, rfl⟩ := (tube 0).exists_torus_apply_eq 0 hb
    rw [torus_apply_mem_torusLinkBand_iff, Real.cos_eq_one_iff] at hy
    obtain ⟨m, hm⟩ := hy
    refine ⟨s, ?_⟩
    show tube 0 0 (_, _) = tube 0 0 (_, _)
    rw [(tube 0).torus_apply_eq_iff 0]
    refine ⟨⟨0, by push_cast; ring⟩, ⟨m, ?_⟩⟩
    push_cast
    linarith
  · rintro ⟨t, rfl⟩
    refine ⟨(torus_apply_mem_torusLinkBand_iff _ _).2 ?_,
      (tube 0).torus_apply_mem_boundaryTorus 0 _ _⟩
    simp

/-- **The Möbius band of the unknot has the boundary slope `2/1`.** -/
theorem hasBoundarySlope_torusLinkBand :
    (tube 0).HasBoundarySlope (Manifold.sphereOrientation 3) (Subtype.val ⁻¹' torusLinkBand 1)
      2 1 := by
  refine ⟨(tube_isZeroFramed_iff 0).2 rfl, preservesOrientation_tube 0, ?_,
    Tube.hasSlopeCurves_of_inter_eq (C := range _) ?_
      ((tube 0).isSlopeCurve_line 0 isCoprime_one_right 0 0)⟩
  · rw [← TopManifold.isProperSubmanifold_image_homeomorph exteriorSolidTorus, image_torusLinkBand]
    exact Manifold3.isProperSubmanifold_moebiusBandIn_closedBall
  · rw [(tube 0).image_preimage_inter_boundaryTorus 0]
    exact torusLinkBand_inter_boundaryTorus

/-- The Möbius band of the unknot is one-sided. -/
theorem not_isTwoSided_torusLinkBand :
    ¬ Manifold3.IsTwoSided (Subtype.val ⁻¹' torusLinkBand 1 : Set ↥(tube 0).exterior) := fun h =>
  Manifold3.not_isTwoSided_moebiusBandIn_closedBall
    (image_torusLinkBand ▸ h.image_homeomorph exteriorSolidTorus)

/-- The fundamental group of the Möbius band of the unknot embeds in that of the exterior. -/
theorem isPi1Injective_torusLinkBand :
    Manifold3.IsPi1Injective (Subtype.val ⁻¹' torusLinkBand 1 : Set ↥(tube 0).exterior) := by
  rw [← Manifold3.isPi1Injective_image_iff exteriorSolidTorus, image_torusLinkBand]
  exact Manifold3.isPi1Injective_moebiusBandIn_closedBall

end Knot.SphereTube

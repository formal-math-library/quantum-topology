/-
An annulus of finite slope in the exterior of the unknot that is not an essential surface.
-/
import Canon.Lemmas.Slope.UnknotSlope
import Canon.Lemmas.Manifold3.EssentialSurfaceImage

/-!
# The twisted annulus in the exterior of the unknot

The torus `Re (z₁ z₂) = 0` of the 3-sphere contains the great circle `z₂ = 0`.  Its part in the
exterior of the standard tube of the circle is an annulus whose boundary circles have slope `-1`.
A Dehn twist of the solid torus carries it onto the annulus `re z = 0`, so it is properly embedded
and satisfies the loop condition, but it is not an essential surface.

## Main results

* `Knot.SphereTube.hasBoundarySlope_twistedAnnulus`: the annulus has boundary slope `-1/1`.
* `Knot.SphereTube.isLoopIncompressible_twistedAnnulus`: it satisfies the loop condition.
* `Knot.SphereTube.not_isEssentialSurface_twistedAnnulus`: it is not an essential surface.
-/

open scoped Manifold
open Set Metric

namespace Manifold3

/-- The Dehn twist `(z, v) ↦ (z v, v)` of the solid torus `D² × S¹` along a meridian disc. -/
noncomputable def solidTorusMeridianTwist :
    closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle where
  toFun p := (⟨(p.1 : ℂ) * p.2, by
    have h := mem_closedBall_zero_iff.1 p.1.2
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one]
    exact h⟩, p.2)
  invFun p := (⟨(p.1 : ℂ) * (p.2⁻¹ : Circle), by
    have h := mem_closedBall_zero_iff.1 p.1.2
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one]
    exact h⟩, p.2)
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) rfl
    show (p.1 : ℂ) * p.2 * ((p.2⁻¹ : Circle) : ℂ) = p.1
    rw [mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, mul_one]
  right_inv p := by
    refine Prod.ext (Subtype.ext ?_) rfl
    show (p.1 : ℂ) * ((p.2⁻¹ : Circle) : ℂ) * p.2 = p.1
    rw [mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, mul_one]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end Manifold3

namespace Knot.SphereTube

/-- The torus `Re (z₁ z₂) = 0` of the 3-sphere, which contains the great circle `z₂ = 0`. -/
def twistedTorus : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | x.1 0 * x.1 2 - x.1 1 * x.1 3 = 0}

/-- The part of the torus `Re (z₁ z₂) = 0` in the exterior of the standard tube of the great
circle. -/
def twistedAnnulus : Set ↥(tube 0).exterior := Subtype.val ⁻¹' twistedTorus

/-- The solid torus coordinates of the exterior, followed by the twist, carry the twisted annulus
onto the annulus `re z = 0`. -/
theorem image_twistedAnnulus :
    exteriorSolidTorus.trans Manifold3.solidTorusMeridianTwist '' twistedAnnulus =
      Manifold3.BoundaryArcs.diameterAnnulus := by
  refine Manifold3.UnknotExterior.image_eq_of_forall_mem_iff _ fun y => ?_
  have hr : 0 < Surgery.Unknot.rad y.1.1 :=
    Manifold3.UnknotExterior.rad_pos' (exteriorHomeomorph y)
  show Real.sqrt 2 * y.1.1 0 * (y.1.1 2 / Surgery.Unknot.rad y.1.1) -
      Real.sqrt 2 * y.1.1 1 * (y.1.1 3 / Surgery.Unknot.rad y.1.1) = 0 ↔
    y.1.1 0 * y.1.1 2 - y.1.1 1 * y.1.1 3 = 0
  have hc : Real.sqrt 2 / Surgery.Unknot.rad y.1.1 ≠ 0 :=
    (div_pos (Real.sqrt_pos.2 (by norm_num)) hr).ne'
  rw [show Real.sqrt 2 * y.1.1 0 * (y.1.1 2 / Surgery.Unknot.rad y.1.1) -
      Real.sqrt 2 * y.1.1 1 * (y.1.1 3 / Surgery.Unknot.rad y.1.1) =
    Real.sqrt 2 / Surgery.Unknot.rad y.1.1 * (y.1.1 0 * y.1.1 2 - y.1.1 1 * y.1.1 3) by ring]
  exact mul_eq_zero.trans (or_iff_right hc)

/-- The twisted annulus is a proper `2`-dimensional submanifold of the exterior. -/
theorem isProperSubmanifold_twistedAnnulus :
    TopManifold.IsProperSubmanifold 3 2 twistedAnnulus := by
  rw [← TopManifold.isProperSubmanifold_image_homeomorph
    (exteriorSolidTorus.trans Manifold3.solidTorusMeridianTwist), image_twistedAnnulus]
  exact Manifold3.BoundaryArcs.isProperSubmanifold_diameterAnnulus

/-- The twisted annulus satisfies the loop condition of incompressibility. -/
theorem isLoopIncompressible_twistedAnnulus :
    Manifold3.IsLoopIncompressible twistedAnnulus := by
  rw [← Manifold3.Transport.isLoopIncompressible_image_iff
    (exteriorSolidTorus.trans Manifold3.solidTorusMeridianTwist), image_twistedAnnulus]
  exact Manifold3.BoundaryArcs.isLoopIncompressible_diameterAnnulus

/-- The twisted annulus is not an essential surface: an arc across it can be pushed into the
boundary torus. -/
theorem not_isEssentialSurface_twistedAnnulus :
    ¬ Manifold3.IsEssentialSurface twistedAnnulus := fun h => by
  have h' := h.image (exteriorSolidTorus.trans Manifold3.solidTorusMeridianTwist)
  rw [image_twistedAnnulus] at h'
  exact Manifold3.BoundaryArcs.not_isBoundaryIncompressible_diameterAnnulus
    (h'.2.2.1 Manifold3.BoundaryArcs.isTwoSided_diameterAnnulus).2

/-- A point `tube 0 0 (s, e^{iθ})` of the boundary torus lies on the torus `Re (z₁ z₂) = 0`
exactly when `cos (s + θ) = 0`. -/
theorem torus_apply_mem_twistedTorus_iff (s θ : ℝ) :
    tube 0 0 (s, Complex.exp (θ * Complex.I)) ∈ twistedTorus ↔ Real.cos (s + θ) = 0 := by
  show tubeFun 0 (s, _) 0 * tubeFun 0 (s, _) 2 - tubeFun 0 (s, _) 1 * tubeFun 0 (s, _) 3 = 0 ↔ _
  rw [tubeFun_apply_zero, tubeFun_apply_one, tubeFun_apply_two, tubeFun_apply_three]
  have hρ : (rho (s, Complex.exp ((θ : ℂ) * Complex.I)))⁻¹ ≠ 0 := (inv_pos.2 (rho_pos _)).ne'
  have ht : twist 0 (s, Complex.exp ((θ : ℂ) * Complex.I)) = Complex.exp ((θ : ℂ) * Complex.I) := by
    simp [twist]
  rw [ht, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_add]
  generalize (rho (s, Complex.exp ((θ : ℂ) * Complex.I)))⁻¹ = c at hρ ⊢
  rw [show c * Real.cos s * (c * Real.cos θ) - c * Real.sin s * (c * Real.sin θ) =
    c * c * (Real.cos s * Real.cos θ - Real.sin s * Real.sin θ) by ring]
  exact mul_eq_zero.trans (or_iff_right (mul_ne_zero hρ hρ))

/-- The torus `Re (z₁ z₂) = 0` meets the boundary torus of the standard tube in the two lines
`t ↦ tube 0 0 (t, e^{i(-t ± π/2)})`. -/
theorem twistedTorus_inter_boundaryTorus :
    twistedTorus ∩ (tube 0).boundaryTorus 0 =
      (range fun t : ℝ => tube 0 0 (((1 : ℤ) : ℝ) * t + 0,
        Complex.exp ((((-1 : ℤ) : ℝ) * t + Real.pi / 2 : ℝ) * Complex.I))) ∪
      range fun t : ℝ => tube 0 0 (((1 : ℤ) : ℝ) * t + 0,
        Complex.exp ((((-1 : ℤ) : ℝ) * t + -(Real.pi / 2) : ℝ) * Complex.I)) := by
  ext y
  constructor
  · rintro ⟨hy, hb⟩
    obtain ⟨s, θ, rfl⟩ := (tube 0).exists_torus_apply_eq 0 hb
    rw [torus_apply_mem_twistedTorus_iff, Real.cos_eq_zero_iff] at hy
    obtain ⟨k, hk⟩ := hy
    rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
    · left
      refine ⟨s, ?_⟩
      show tube 0 0 (_, _) = tube 0 0 (_, _)
      rw [(tube 0).torus_apply_eq_iff 0]
      refine ⟨⟨0, ?_⟩, ⟨-j, ?_⟩⟩
      · push_cast; ring
      · push_cast at hk ⊢; linarith
    · right
      refine ⟨s, ?_⟩
      show tube 0 0 (_, _) = tube 0 0 (_, _)
      rw [(tube 0).torus_apply_eq_iff 0]
      refine ⟨⟨0, ?_⟩, ⟨-(j + 1), ?_⟩⟩
      · push_cast; ring
      · push_cast at hk ⊢; linarith
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · refine ⟨?_, (tube 0).torus_apply_mem_boundaryTorus 0 _ _⟩
      rw [torus_apply_mem_twistedTorus_iff]
      simp
    · refine ⟨?_, (tube 0).torus_apply_mem_boundaryTorus 0 _ _⟩
      rw [torus_apply_mem_twistedTorus_iff]
      simp

/-- The two lines in which the torus `Re (z₁ z₂) = 0` meets the boundary torus are disjoint. -/
theorem disjoint_twistedLines :
    Disjoint (range fun t : ℝ => tube 0 0 (((1 : ℤ) : ℝ) * t + 0,
        Complex.exp ((((-1 : ℤ) : ℝ) * t + Real.pi / 2 : ℝ) * Complex.I)))
      (range fun t : ℝ => tube 0 0 (((1 : ℤ) : ℝ) * t + 0,
        Complex.exp ((((-1 : ℤ) : ℝ) * t + -(Real.pi / 2) : ℝ) * Complex.I))) := by
  rw [Set.disjoint_left]
  rintro y ⟨s, rfl⟩ ⟨t, ht⟩
  have ht' : tube 0 0 (((1 : ℤ) : ℝ) * t + 0,
      Complex.exp ((((-1 : ℤ) : ℝ) * t + -(Real.pi / 2) : ℝ) * Complex.I)) =
      tube 0 0 (((1 : ℤ) : ℝ) * s + 0,
        Complex.exp ((((-1 : ℤ) : ℝ) * s + Real.pi / 2 : ℝ) * Complex.I)) := ht
  rw [(tube 0).torus_apply_eq_iff 0] at ht'
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ht'
  push_cast at ha hb
  have h2 : Real.pi * (-1) = Real.pi * (2 * (a + b : ℝ)) := by linarith
  have h3 : (-1 : ℤ) = 2 * (a + b) := by exact_mod_cast mul_left_cancel₀ Real.pi_pos.ne' h2
  omega

/-- The twisted annulus has boundary slope `-1/1` in the exterior of the standard tube. -/
theorem hasBoundarySlope_twistedAnnulus :
    (tube 0).HasBoundarySlope (Manifold.sphereOrientation 3) twistedAnnulus (-1) 1 := by
  refine ⟨(tube_isZeroFramed_iff 0).2 rfl, preservesOrientation_tube 0,
    isProperSubmanifold_twistedAnnulus, ?_⟩
  have h1 := (tube 0).isSlopeCurve_line 0 (p := -1) (q := 1) isCoprime_one_right 0 (Real.pi / 2)
  have h2 := (tube 0).isSlopeCurve_line 0 (p := -1) (q := 1) isCoprime_one_right 0
    (-(Real.pi / 2))
  refine Tube.hasSlopeCurves_of_inter_eq_union ?_ h1 h2 h1.isClosed h2.isClosed
    disjoint_twistedLines
  rw [show twistedAnnulus = Subtype.val ⁻¹' twistedTorus from rfl,
    (tube 0).image_preimage_inter_boundaryTorus 0 twistedTorus]
  exact twistedTorus_inter_boundaryTorus

end Knot.SphereTube

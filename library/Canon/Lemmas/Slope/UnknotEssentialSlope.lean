/-
The boundary slope of the spanning disc of the unknot as an essential surface, and a meridional
annulus of the exterior of the unknot that is parallel to the boundary.
-/
import Canon.Lemmas.Manifold3.DiameterParallel
import Canon.Lemmas.Slope.EssentialBoundarySlope
import Canon.Lemmas.Slope.UnknotAnnulus

/-!
# Essential surfaces of the exterior of the unknot and their boundary slopes

The exterior of the standard tube of the great circle of the 3-sphere is a solid torus
`D² × S¹`.

* The spanning disc `D² × {1}` cannot be moved into the boundary torus with its boundary circle
  fixed: the last stage of such an isotopy would contract the boundary circle, the meridian
  of the solid torus, inside the boundary torus.  So the spanning disc of the unknot is an
  essential surface with boundary, and its boundary slope is `0`
  (`Knot.SphereTube.isBoundarySlopeOf_spanningDisc_iff`).
* The annulus `{re z = 0}`, which the great 2-sphere `x₀ = 0` cuts out of the exterior, is
  connected, two-sided and injective on fundamental groups, and its boundary circles are
  meridians of the unknot, of slope `∞`.  But the isotopy
  `((i y, w), t) ↦ (t √(1 - y²) + i y, w)` moves it into the boundary torus with its boundary
  circles fixed, so it has no boundary slope as an essential surface
  (`Knot.SphereTube.not_isBoundarySlopeOf_crossSphere`).
-/

open scoped Manifold ContDiff
open Set Metric Topology

namespace Manifold3

namespace SolidTorus

/-- The spanning disc `D² × {1}` of the solid torus is not isotopic into the boundary torus with
its boundary circle fixed: the last stage of the isotopy would contract the meridian inside the
boundary torus. -/
theorem not_isIsotopicIntoBoundaryRelBoundary_spanningDisc :
    ¬ IsIsotopicIntoBoundaryRelBoundary spanningDisc := by
  intro h
  have := contractibleSpace_spanningDisc
  refine not_nullhomotopic_meridian (h.nullhomotopic TopManifold.boundary_solidTorus
    meridianInDisc (fun u => ?_) (Circle.nullhomotopic_of_contractibleSpace _) meridian
    fun u => rfl)
  rw [← TopManifold.preimage_boundary spanningDiscHomeomorph,
    TopManifold.boundary_complexClosedBall]
  exact Circle.norm_coe u

end SolidTorus

namespace BoundaryArcs

/-- The isotopy `((i y, w), t) ↦ (t √(1 - y²) + i y, w)` that moves the annulus `{re z = 0}` of
the solid torus `D² × S¹` onto the half `re z ≥ 0` of the boundary torus. -/
noncomputable def diameterPush (q : diameterAnnulus × unitInterval) :
    closedBall (0 : ℂ) 1 × Circle :=
  (discProj ((((q.2 : ℝ) *
      Real.sqrt (1 - ((q.1 : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).im ^ 2) : ℝ) : ℂ) +
      ((((q.1 : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).im : ℝ) : ℂ) * Complex.I),
    (q.1 : closedBall (0 : ℂ) 1 × Circle).2)

/-- The isotopy `diameterPush` is continuous. -/
theorem continuous_diameterPush : Continuous diameterPush := by
  unfold diameterPush
  exact (continuous_discProj.comp (by fun_prop)).prodMk (by fun_prop)

/-- The first coordinate of the isotopy, as a complex number. -/
theorem diameterPush_fst (x : diameterAnnulus) (t : unitInterval) :
    ((diameterPush (x, t)).1 : ℂ) =
      (((t : ℝ) * Real.sqrt (1 - ((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).im ^ 2) : ℝ) : ℂ) +
        ((((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).im : ℝ) : ℂ) * Complex.I := by
  refine discProj_of_norm_le (norm_le_one_of_sq_add_sq_le ?_)
  have h1 := re_sq_add_im_sq_le_one (x : closedBall (0 : ℂ) 1 × Circle).1
  have h2 : (0 : ℝ) ≤ 1 - ((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).im ^ 2 := by
    nlinarith [sq_nonneg ((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).re]
  have h3 := unitInterval_sq_le_one t
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  rw [mul_pow, Real.sq_sqrt h2]
  nlinarith

/-- The isotopy `diameterPush` does not change the coordinate in the circle factor. -/
theorem diameterPush_snd (x : diameterAnnulus) (t : unitInterval) :
    (diameterPush (x, t)).2 = (x : closedBall (0 : ℂ) 1 × Circle).2 := rfl

/-- The isotopy starts at the inclusion of the annulus. -/
theorem diameterPush_zero (x : diameterAnnulus) : diameterPush (x, 0) = x := by
  refine Prod.ext (Subtype.ext ?_) rfl
  rw [diameterPush_fst]
  have hre : ((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).re = 0 := x.2
  apply Complex.ext
  · simp [hre]
  · simp

/-- The isotopy does not move the two boundary circles of the annulus. -/
theorem diameterPush_of_norm_eq_one (x : diameterAnnulus)
    (hx : ‖((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ)‖ = 1) (t : unitInterval) :
    diameterPush (x, t) = x := by
  refine Prod.ext (Subtype.ext ?_) rfl
  rw [diameterPush_fst]
  have hre : ((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).re = 0 := x.2
  have him : ((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).im ^ 2 = 1 := by
    have h2 : ‖((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ)‖ ^ 2 = 1 := by rw [hx]; norm_num
    rw [Complex.sq_norm, Complex.normSq_apply, hre] at h2
    nlinarith
  apply Complex.ext
  · simp [hre, him]
  · simp

/-- The isotopy ends in the boundary torus. -/
theorem norm_diameterPush_one (x : diameterAnnulus) : ‖((diameterPush (x, 1)).1 : ℂ)‖ = 1 := by
  refine norm_eq_one_of_sq_add_sq_eq ?_
  have h1 := re_sq_add_im_sq_le_one (x : closedBall (0 : ℂ) 1 × Circle).1
  have h2 : (0 : ℝ) ≤ 1 - ((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).im ^ 2 := by
    nlinarith [sq_nonneg ((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).re]
  rw [diameterPush_fst]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  rw [Set.Icc.coe_one, one_mul, Real.sq_sqrt h2]
  ring

/-- Every stage of the isotopy is injective: it keeps the imaginary part of the first coordinate
and the second coordinate. -/
theorem injective_diameterPush (t : unitInterval) :
    Function.Injective fun x : diameterAnnulus => diameterPush (x, t) := by
  intro x y h
  have h1 : ((diameterPush (x, t)).1 : ℂ).im = ((diameterPush (y, t)).1 : ℂ).im := by
    show ((fun x : diameterAnnulus => diameterPush (x, t)) x).1.1.im = _
    rw [h]
  rw [diameterPush_fst, diameterPush_fst] at h1
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at h1
  have h2 : (diameterPush (x, t)).2 = (diameterPush (y, t)).2 := congrArg Prod.snd h
  rw [diameterPush_snd, diameterPush_snd] at h2
  have hx : ((x : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).re = 0 := x.2
  have hy : ((y : closedBall (0 : ℂ) 1 × Circle).1 : ℂ).re = 0 := y.2
  exact Subtype.ext (Prod.ext (Subtype.ext (Complex.ext (hx.trans hy.symm) h1)) h2)

/-- **The annulus `{re z = 0}` of the solid torus is isotopic into the boundary torus with its
boundary circles fixed.** -/
theorem isIsotopicIntoBoundaryRelBoundary_diameterAnnulus :
    IsIsotopicIntoBoundaryRelBoundary diameterAnnulus := by
  have : CompactSpace diameterAnnulus :=
    isCompact_iff_compactSpace.1 isClosed_diameterAnnulus.isCompact
  refine ⟨diameterPush, continuous_diameterPush, fun t => ?_, diameterPush_zero,
    fun x hx t => ?_, fun x => ?_⟩
  · exact ((continuous_diameterPush.comp (by fun_prop)).isClosedEmbedding
      (injective_diameterPush t)).isEmbedding
  · rw [boundary_diameterAnnulus] at hx
    exact diameterPush_of_norm_eq_one x hx t
  · rw [TopManifold.boundary_solidTorus]
    exact norm_diameterPush_one x

end BoundaryArcs

end Manifold3

namespace Knot.SphereTube

/-- The spanning disc of the unknot is not isotopic into the boundary torus of the exterior with
its boundary circle fixed. -/
theorem not_isIsotopicIntoBoundaryRelBoundary_spanningDisc :
    ¬ Manifold3.IsIsotopicIntoBoundaryRelBoundary spanningDisc := by
  rw [← Manifold3.isIsotopicIntoBoundaryRelBoundary_image_iff exteriorHomeomorph,
    exteriorHomeomorph_image_spanningDisc,
    ← Manifold3.isIsotopicIntoBoundaryRelBoundary_image_iff Manifold3.UnknotExterior.homeomorph,
    Manifold3.UnknotExterior.homeomorph_image_spanningDisc]
  exact Manifold3.SolidTorus.not_isIsotopicIntoBoundaryRelBoundary_spanningDisc

/-- **The boundary slope of the spanning disc of the unknot is `0`.**  The spanning disc of the
great circle is an essential surface with boundary of the exterior of the standard tube:
connected, two-sided, injective on fundamental groups and not parallel to the boundary.  Its
boundary circle is the longitude, so its boundary slope is `0`, and no other point of
`ℚ ∪ {∞}`. -/
theorem isBoundarySlopeOf_spanningDisc_iff (s : OnePoint ℚ) :
    (tube 0).IsBoundarySlopeOf (Manifold.sphereOrientation 3) spanningDisc s ↔
      s = ((0 : ℚ) : OnePoint ℚ) := by
  rw [Tube.isBoundarySlopeOf_iff_of_hasBoundarySlope hasBoundarySlope_spanningDisc]
  have h0 : Slope.ofPair 0 1 = ((0 : ℚ) : OnePoint ℚ) := by simp [Slope.ofPair]
  rw [h0]
  exact ⟨fun h => h.2.2.2.2, fun h => ⟨isConnected_spanningDisc, isTwoSided_spanningDisc,
    isPi1Injective_spanningDisc, not_isIsotopicIntoBoundaryRelBoundary_spanningDisc, h⟩⟩

/-- The boundary slope of the spanning disc of the unknot is `0`. -/
theorem isBoundarySlopeOf_spanningDisc :
    (tube 0).IsBoundarySlopeOf (Manifold.sphereOrientation 3) spanningDisc
      ((0 : ℚ) : OnePoint ℚ) :=
  (isBoundarySlopeOf_spanningDisc_iff _).2 rfl

/-- The annulus cut out of the exterior of the unknot by the great 2-sphere `x₀ = 0` is isotopic
into the boundary torus with its two boundary circles fixed. -/
theorem isIsotopicIntoBoundaryRelBoundary_preimage_crossSphere :
    Manifold3.IsIsotopicIntoBoundaryRelBoundary
      (Subtype.val ⁻¹' crossSphere : Set ↥(tube 0).exterior) := by
  rw [← Manifold3.isIsotopicIntoBoundaryRelBoundary_image_iff exteriorSolidTorus,
    exteriorSolidTorus_image_crossSphere]
  exact Manifold3.BoundaryArcs.isIsotopicIntoBoundaryRelBoundary_diameterAnnulus

/-- **A meridional annulus of the exterior of the unknot has no boundary slope as an essential
surface.**  The annulus cut out by the great 2-sphere `x₀ = 0` is connected, two-sided and
injective on fundamental groups, and its boundary circles are meridians; but it is parallel to
the boundary, so no point of `ℚ ∪ {∞}`, not even `∞`, is its boundary slope. -/
theorem not_isBoundarySlopeOf_crossSphere (s : OnePoint ℚ) :
    ¬ (tube 0).IsBoundarySlopeOf (Manifold.sphereOrientation 3)
      (Subtype.val ⁻¹' crossSphere) s := fun h =>
  h.not_isIsotopicIntoBoundaryRelBoundary isIsotopicIntoBoundaryRelBoundary_preimage_crossSphere

end Knot.SphereTube

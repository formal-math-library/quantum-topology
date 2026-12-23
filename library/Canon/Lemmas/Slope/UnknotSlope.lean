/-
The spanning disc of the unknot: zero is a boundary slope of the unknot.
-/
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Knot.UnknotSpanningDisc
import Canon.Lemmas.Manifold3.OrientedSurgery
import Canon.Lemmas.Slope.BoundarySlope
import Canon.Lemmas.Slope.SpanningDiscBoundary

/-!
# The boundary slope of the spanning disc of the unknot

The great circle `Knot.SphereTube.greatCircle` of the 3-sphere is an unknot, and its standard
tube `Knot.SphereTube.tube 0` is zero-framed and preserves orientation.  The exterior of this tube
is a solid torus, and the spanning disc `Knot.SphereTube.spanningDisc` of the great circle is an
essential surface in it whose boundary is the parallel of the tube.  So the disc is an essential
surface of boundary slope `0/1`, and `0` is a boundary slope of the unknot.

The slope of the boundary of the disc depends on the tube in which it is measured: in the
coordinates of the `k` times twisted tube `Knot.SphereTube.tube k` it is a curve of slope `-k`.
In the exterior of a twisted tube, which is not zero-framed, or of the conjugate of the standard
tube, which reverses orientation, no surface has a boundary slope; and the disc with a point
removed, which is not closed, has none.

The annulus cut out of the exterior by the great 2-sphere `x₀ = 0`, which crosses the great
circle, has boundary slope `1/0`: its boundary consists of two meridians.  It is properly
embedded, two-sided and satisfies the loop condition of incompressibility, but it is not
boundary-incompressible, so it is not an essential surface of any boundary slope.
-/

open scoped Manifold ContDiff
open Set

namespace Knot.SphereTube

/-- The boundary of the spanning disc of the great circle is the parallel of the standard
tube. -/
theorem image_spanningDisc_inter_boundaryTorus_eq_parallel :
    Subtype.val '' spanningDisc ∩ (tube 0).boundaryTorus 0 = range ((tube 0).parallel 0 0) := by
  rw [image_spanningDisc_inter_boundaryTorus]
  rfl

/-- The spanning disc of the great circle meets the boundary torus of the standard tube in a
curve of slope `0/1`. -/
theorem hasSlopeCurves_spanningDisc :
    (tube 0).HasSlopeCurves (Subtype.val '' spanningDisc) 0 1 :=
  Tube.hasSlopeCurves_of_inter_eq image_spanningDisc_inter_boundaryTorus_eq_parallel
    ((tube 0).isSlopeCurve_parallel 0)

/-- The spanning disc of the great circle has boundary slope `0/1` in the exterior of the
standard tube. -/
theorem hasBoundarySlope_spanningDisc :
    (tube 0).HasBoundarySlope (Manifold.sphereOrientation 3) spanningDisc 0 1 :=
  ⟨(tube_isZeroFramed_iff 0).2 rfl, preservesOrientation_tube 0,
    isProperSubmanifold_spanningDisc, hasSlopeCurves_spanningDisc⟩

/-- The spanning disc of the great circle has no boundary slope other than `0/1`. -/
theorem hasBoundarySlope_spanningDisc_iff (p q : ℤ) :
    (tube 0).HasBoundarySlope (Manifold.sphereOrientation 3) spanningDisc p q ↔
      p = 0 ∧ (q = 1 ∨ q = -1) := by
  constructor
  · intro h
    rcases hasBoundarySlope_spanningDisc.eq_or_eq_neg h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rintro ⟨rfl, rfl | rfl⟩
    · exact hasBoundarySlope_spanningDisc
    · simpa using hasBoundarySlope_spanningDisc.neg

/-- The spanning disc of the great circle is an essential surface of boundary slope `0/1` in the
exterior of the standard tube. -/
theorem isSlopeSurface_spanningDisc :
    (tube 0).IsSlopeSurface (Manifold.sphereOrientation 3) spanningDisc 0 1 :=
  ⟨isEssentialSurface_spanningDisc, hasBoundarySlope_spanningDisc⟩

/-- The spanning disc of the great circle has no boundary slope other than `0/1`. -/
theorem isSlopeSurface_spanningDisc_iff (p q : ℤ) :
    (tube 0).IsSlopeSurface (Manifold.sphereOrientation 3) spanningDisc p q ↔
      p = 0 ∧ (q = 1 ∨ q = -1) := by
  constructor
  · intro h
    rcases isSlopeSurface_spanningDisc.eq_or_eq_neg h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rintro ⟨rfl, rfl | rfl⟩
    · exact isSlopeSurface_spanningDisc
    · simpa using isSlopeSurface_spanningDisc.neg

/-- Zero is a boundary slope of the unknot. -/
theorem isBoundarySlope_greatCircle_zero_one :
    IsBoundarySlope (Manifold.sphereOrientation 3) greatCircle 0 1 :=
  isSlopeSurface_spanningDisc.isBoundarySlope

/-- Zero is a boundary slope of the unknot, with whatever non-zero denominator it is written. -/
theorem isBoundarySlope_greatCircle_zero {b : ℤ} (hb : b ≠ 0) :
    IsBoundarySlope (Manifold.sphereOrientation 3) greatCircle 0 b :=
  isBoundarySlope_greatCircle_zero_one.of_mul_eq (by ring) (Or.inr hb)

/-- In the exterior of a tube of the great circle with a non-zero number of twists no surface
has a boundary slope: the tube is not zero-framed. -/
theorem not_hasBoundarySlope_tube {k : ℤ} (hk : k ≠ 0) (S : Set ↥(tube k).exterior) (p q : ℤ) :
    ¬ (tube k).HasBoundarySlope (Manifold.sphereOrientation 3) S p q := fun h =>
  hk ((tube_isZeroFramed_iff k).1 h.isZeroFramed)

/-- A tube of the great circle with a non-zero number of twists is not the tube of an essential
surface of a given boundary slope: it is not zero-framed. -/
theorem not_isSlopeSurface_tube {k : ℤ} (hk : k ≠ 0) (S : Set ↥(tube k).exterior) (p q : ℤ) :
    ¬ (tube k).IsSlopeSurface (Manifold.sphereOrientation 3) S p q := fun h =>
  not_hasBoundarySlope_tube hk S p q h.hasBoundarySlope

/-- The half-sphere spanned by the great circle meets the boundary torus of the `k` times
twisted tube in the line `t ↦ tube k 0 (t, e^{-ikt})`. -/
theorem halfSphere_inter_boundaryTorus_tube (k : ℤ) :
    halfSphere ∩ (tube k).boundaryTorus 0 = range fun t : ℝ =>
      tube k 0 (((1 : ℤ) : ℝ) * t + 0,
        Complex.exp ((((-k : ℤ) : ℝ) * t + 0 : ℝ) * Complex.I)) := by
  rw [Surgery.Unknot.boundaryTorus_tube k 0, halfSphere_inter_boundaryTorus,
    range_parallel_eq_twisted_line k]

/-- The slope of a curve depends on the framing of the tube: the half-sphere spanned by the
great circle meets the boundary torus of the `k` times twisted tube in a curve of slope `-k` in
the coordinates of that tube. -/
theorem hasSlopeCurves_halfSphere_tube (k : ℤ) :
    (tube k).HasSlopeCurves halfSphere (-k) 1 :=
  Tube.hasSlopeCurves_of_inter_eq (halfSphere_inter_boundaryTorus_tube k)
    ((tube k).isSlopeCurve_line 0 isCoprime_one_right 0 0)

/-- The curve in which the half-sphere spanned by the great circle meets the boundary torus of
the `k` times twisted tube has no slope other than `-k` in the coordinates of that tube. -/
theorem hasSlopeCurves_halfSphere_tube_iff (k p q : ℤ) :
    (tube k).HasSlopeCurves halfSphere p q ↔ (p = -k ∧ q = 1) ∨ (p = k ∧ q = -1) := by
  constructor
  · intro h
    rcases (hasSlopeCurves_halfSphere_tube k).eq_or_eq_neg h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨neg_neg k, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hasSlopeCurves_halfSphere_tube k
    · simpa using (hasSlopeCurves_halfSphere_tube p).neg

/-- The conjugates of the standard tubes of the great circle do not preserve the orientation of
the 3-sphere. -/
theorem not_preservesOrientation_conj_tube (k : ℤ) :
    ¬ (tube k).conj.PreservesOrientation (Manifold.sphereOrientation 3) := fun h =>
  (tube k).conj.not_preserves_neg 0 (h 0)
    (Tube.conj_preserves_neg (preserves_sphereOrientation k 0))

/-- In the exterior of the conjugate of a standard tube of the great circle no surface has a
boundary slope: the tube reverses orientation. -/
theorem not_hasBoundarySlope_conj_tube (k : ℤ) (S : Set ↥(tube k).conj.exterior) (p q : ℤ) :
    ¬ (tube k).conj.HasBoundarySlope (Manifold.sphereOrientation 3) S p q := fun h =>
  not_preservesOrientation_conj_tube k h.preservesOrientation

/-- The conjugate of a standard tube of the great circle is not the tube of an essential surface
of a given boundary slope: it reverses orientation. -/
theorem not_isSlopeSurface_conj_tube (k : ℤ) (S : Set ↥(tube k).conj.exterior) (p q : ℤ) :
    ¬ (tube k).conj.IsSlopeSurface (Manifold.sphereOrientation 3) S p q := fun h =>
  not_hasBoundarySlope_conj_tube k S p q h.hasBoundarySlope

/-- The spanning disc of the great circle with the point `tube 0 0 (0, 2)` removed has no
boundary slope: it is not closed in the exterior, so it is not a properly embedded surface. -/
theorem not_hasBoundarySlope_punctured (p q : ℤ) :
    ¬ (tube 0).HasBoundarySlope (Manifold.sphereOrientation 3)
      (Subtype.val ⁻¹' (halfSphere \ {tube 0 0 (0, 2)})) p q := fun h =>
  not_isClosed_preimage_punctured h.isClosed

/-- The spanning disc of the great circle with the point `tube 0 0 (0, 2)` removed is not an
essential surface of a given boundary slope: it is not closed in the exterior. -/
theorem not_isSlopeSurface_punctured (p q : ℤ) :
    ¬ (tube 0).IsSlopeSurface (Manifold.sphereOrientation 3)
      (Subtype.val ⁻¹' (halfSphere \ {tube 0 0 (0, 2)})) p q := fun h =>
  not_hasBoundarySlope_punctured p q h.hasBoundarySlope

/-- The annulus cut out by the great 2-sphere `x₀ = 0`, which crosses the great circle, meets
the boundary torus of the standard tube in two meridians, curves of slope `1/0`. -/
theorem hasSlopeCurves_crossSphere :
    (tube 0).HasSlopeCurves
      (Subtype.val '' (Subtype.val ⁻¹' crossSphere : Set ↥(tube 0).exterior)) 1 0 := by
  have h1 := (tube 0).isSlopeCurve_line 0 (p := 1) (q := 0) isCoprime_one_left (Real.pi / 2) 0
  have h2 := (tube 0).isSlopeCurve_line 0 (p := 1) (q := 0) isCoprime_one_left
    (-(Real.pi / 2)) 0
  refine Tube.hasSlopeCurves_of_inter_eq_union ?_ h1 h2 h1.isClosed h2.isClosed
    disjoint_meridians
  rw [(tube 0).image_preimage_inter_boundaryTorus 0 crossSphere]
  exact crossSphere_inter_boundaryTorus

/-- The annulus cut out by the great 2-sphere `x₀ = 0`, which crosses the great circle, has
boundary slope `1/0` in the exterior of the standard tube: its boundary consists of two
meridians. -/
theorem hasBoundarySlope_crossSphere :
    (tube 0).HasBoundarySlope (Manifold.sphereOrientation 3)
      (Subtype.val ⁻¹' crossSphere) 1 0 :=
  ⟨(tube_isZeroFramed_iff 0).2 rfl, preservesOrientation_tube 0,
    isProperSubmanifold_preimage_crossSphere, hasSlopeCurves_crossSphere⟩

/-- The annulus cut out by the great 2-sphere `x₀ = 0` has no boundary slope other than `1/0`
in the exterior of the standard tube. -/
theorem hasBoundarySlope_crossSphere_iff (p q : ℤ) :
    (tube 0).HasBoundarySlope (Manifold.sphereOrientation 3)
        (Subtype.val ⁻¹' crossSphere) p q ↔
      (p = 1 ∨ p = -1) ∧ q = 0 := by
  constructor
  · intro h
    rcases hasBoundarySlope_crossSphere.eq_or_eq_neg h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rintro ⟨rfl | rfl, rfl⟩
    · exact hasBoundarySlope_crossSphere
    · simpa using hasBoundarySlope_crossSphere.neg

/-- The annulus cut out by the great 2-sphere `x₀ = 0` is not an essential surface of a given
boundary slope in the exterior of the standard tube: it is not boundary-incompressible. -/
theorem not_isSlopeSurface_crossSphere (p q : ℤ) :
    ¬ (tube 0).IsSlopeSurface (Manifold.sphereOrientation 3)
      (Subtype.val ⁻¹' crossSphere) p q := fun h =>
  not_isEssentialSurface_preimage_crossSphere h.isEssentialSurface

end Knot.SphereTube

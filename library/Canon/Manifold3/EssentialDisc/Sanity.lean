/-
Tests for properly embedded discs and essential discs.
-/
import Canon.Manifold3.EssentialDisc
import Canon.Manifold3.ProperSurface
import Canon.Lemmas.Manifold3.Compressible
import Canon.Lemmas.Manifold3.EssentialDiscTorus
import Canon.Lemmas.Manifold3.ProperSurface
import Canon.Lemmas.Manifold3.SpanningDisc
import Canon.Lemmas.Knot.UnknotSpanningDisc
import Canon.Lemmas.Knot.UnknotEssentialDisc
import Canon.Lemmas.Knot.EssentialDiscLongitude
import Canon.Lemmas.Knot.TubeExteriorBoundary
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.SphereSchoenflies
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Algebra.Order.Star.Real

/-!
# Tests for `Manifold3.IsProperDisc` and `Manifold3.IsEssentialDisc`

Examples: the meridian disc of the solid torus, properly embedded and essential; the spanning
disc of the unknot in the exterior of its standard tube in the 3-sphere, whose boundary is a
longitude on the boundary torus; an essential disc in the exterior of every tube around every
knot of the 3-sphere that is isotopic to the unknot; the equatorial disc of the closed 3-ball,
properly embedded and not essential, its boundary bounding a hemisphere of the boundary sphere.
Non-examples: a disc inside the boundary, such as a hemisphere of the boundary sphere of the
ball, a disc that misses the boundary, any disc in a space without boundary such as `ℝ³`, a
point; a space whose boundary is a plane or a 2-sphere, such as the closed 3-ball, has no
essential disc at all, by the Schoenflies theorem.
Properties: a properly embedded disc is a closed disc whose part on the boundary is a simple
closed curve, the image of the unit circle, which bounds a disc in the ambient space; both
notions are carried along homeomorphisms; a properly embedded disc whose boundary is not
null-homotopic in the boundary of the space is essential; if there is no essential disc, the
boundary satisfies the loop condition of incompressible surfaces; when the boundary of the space
is known, as for the exterior of a knot, whose boundary is the boundary torus of the tube, the
notions are the relative ones; the properly embedded discs are the properly embedded surfaces
homeomorphic to the closed disc.
When the boundary is a torus, as for the exterior of a knot, a properly embedded disc is
essential exactly when its boundary is not null-homotopic in the boundary, when the class of its
boundary in `ℤ²` is not zero, and when removing its boundary leaves the boundary connected; and
the boundary satisfies the loop condition exactly when there is no essential disc.
In the exterior of a zero-framed tube around any knot of the 3-sphere, the boundary of every
essential disc is a longitude: it runs once along the knot and has degree `0` around it.
-/

namespace Manifold3.EssentialDiscSanity

open Topology Set Metric
open scoped Manifold

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The meridian disc `D² × {1}` of the solid torus `D² × S¹`. -/
def meridianDisc : Set (closedBall (0 : ℂ) 1 × Circle) := {p | p.2 = 1}

/-- The equatorial disc `x₂ = 0` of the closed unit ball of `ℝ³`. -/
def equatorialDisc : Set (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {x | (x : EuclideanSpace ℝ (Fin 3)) 2 = 0}

/-- The closed upper hemisphere `‖x‖ = 1`, `x₂ ≥ 0` of the boundary sphere of the closed unit
ball of `ℝ³`. -/
def upperHemisphere : Set (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 ∧ 0 ≤ (x : EuclideanSpace ℝ (Fin 3)) 2}

/-! ### Properly embedded discs -/

/-- Property. A properly embedded disc is homeomorphic to the closed unit disc. -/
theorem nonempty_homeomorph_of_isProperDisc {D : Set X} (h : IsProperDisc D) :
    Nonempty (D ≃ₜ closedBall (0 : ℂ) 1) :=
  IsProperDiscRel.nonempty_homeomorph h

/-- Property. A properly embedded disc is compact. -/
theorem isCompact_of_isProperDisc {D : Set X} (h : IsProperDisc D) : IsCompact D :=
  IsProperDiscRel.isCompact h

/-- Property. The part of a properly embedded disc on the boundary of the space is exactly the
image of the unit circle of the disc: the disc meets the boundary in its boundary circle. -/
theorem isProperDisc_iff_inter_eq (D : Set X) :
    IsProperDisc D ↔ ∃ f : closedBall (0 : ℂ) 1 → X, IsEmbedding f ∧ range f = D ∧
      D ∩ TopManifold.boundary 3 X = f '' {z | ‖(z : ℂ)‖ = 1} := by
  constructor
  · rintro ⟨f, hf, rfl, hB⟩
    exact ⟨f, hf, rfl, by rw [← hB, image_preimage_eq_range_inter]⟩
  · rintro ⟨f, hf, rfl, hB⟩
    refine ⟨f, hf, rfl, ?_⟩
    rw [← hf.injective.preimage_image {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}, ← hB,
      preimage_inter, preimage_range, univ_inter]

/-- Property. The part of a properly embedded disc on the boundary is a simple closed curve of
the ambient space that bounds a disc there. -/
theorem boundsDisk_inter_of_isProperDisc {D : Set X} (h : IsProperDisc D) :
    Surface.BoundsDisk (D ∩ TopManifold.boundary 3 X) :=
  IsProperDiscRel.boundsDisk_inter h

/-- Property. The part of a properly embedded disc on the boundary is a simple closed curve. -/
theorem isSimpleClosedCurve_inter_of_isProperDisc {D : Set X} (h : IsProperDisc D) :
    Surface.IsSimpleClosedCurve (D ∩ TopManifold.boundary 3 X) :=
  IsProperDiscRel.isSimpleClosedCurve_inter h

/-- Property. Seen inside the boundary of the space, the boundary of a properly embedded disc is
a simple closed curve. -/
theorem isSimpleClosedCurve_preimage_of_isProperDisc {D : Set X} (h : IsProperDisc D) :
    Surface.IsSimpleClosedCurve (X := TopManifold.boundary 3 X) (Subtype.val ⁻¹' D) :=
  IsProperDiscRel.isSimpleClosedCurve_preimage h

/-- Property. A homeomorphism preserves and reflects properly embedded discs. -/
theorem isProperDisc_image_homeomorph (e : X ≃ₜ Y) (D : Set X) :
    IsProperDisc (e '' D) ↔ IsProperDisc D :=
  isProperDisc_image_iff e

/-- Property. When the boundary of the space is the set `B`, a properly embedded disc is an
embedded disc whose points sent into `B` are exactly the points of the unit circle. -/
theorem isProperDisc_iff_of_boundary_eq {B : Set X} (hB : TopManifold.boundary 3 X = B)
    (D : Set X) :
    IsProperDisc D ↔ ∃ f : closedBall (0 : ℂ) 1 → X, IsEmbedding f ∧ range f = D ∧
      f ⁻¹' B = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} :=
  Manifold3.isProperDisc_iff_of_boundary_eq hB

/-- Example. The meridian disc `D² × {1}` of the solid torus `D² × S¹` is properly embedded. -/
theorem isProperDisc_meridianDisc : IsProperDisc meridianDisc :=
  SolidTorus.isProperDisc_spanningDisc

/-- Example. The equatorial disc `x₂ = 0` of the closed unit ball of `ℝ³` is properly
embedded. -/
theorem isProperDisc_equatorialDisc : IsProperDisc equatorialDisc := by
  refine (Manifold3.isProperDisc_iff_of_boundary_eq TopManifold.boundary_closedBall).2
    ⟨UnitBall.equatorMap, UnitBall.isEmbedding_equatorMap, UnitBall.range_equatorMap, ?_⟩
  ext z
  exact Eq.congr_left (UnitBall.norm_equatorMap z)

/-- Non-example. A disc that lies inside the boundary is not properly embedded: its interior
points are on the boundary too. -/
theorem not_isProperDisc_of_subset_boundary {D : Set X} (h : D ⊆ TopManifold.boundary 3 X) :
    ¬ IsProperDisc D :=
  fun hD => IsProperDiscRel.not_subset hD h

/-- Non-example. The closed upper hemisphere of the boundary sphere of the closed unit ball of
`ℝ³` is a disc, but not a properly embedded one. -/
theorem not_isProperDisc_upperHemisphere : ¬ IsProperDisc upperHemisphere := by
  refine not_isProperDisc_of_subset_boundary fun x hx => ?_
  rw [TopManifold.boundary_closedBall]
  exact hx.1

/-- Non-example. A disc that misses the boundary is not properly embedded. -/
theorem not_isProperDisc_of_disjoint {D : Set X} (h : Disjoint D (TopManifold.boundary 3 X)) :
    ¬ IsProperDisc D :=
  fun hD => not_nonempty_iff_eq_empty.2 h.inter_eq (IsProperDiscRel.inter_nonempty hD)

/-- Non-example. A space without boundary has no properly embedded disc. -/
theorem not_isProperDisc_of_boundary_eq_empty (h : TopManifold.boundary 3 X = ∅) (D : Set X) :
    ¬ IsProperDisc D :=
  not_isProperDisc_of_disjoint (by rw [h]; exact disjoint_empty D)

/-- Non-example. No disc of `ℝ³` is properly embedded. -/
theorem not_isProperDisc_euclideanSpace (D : Set (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsProperDisc D :=
  not_isProperDisc_of_boundary_eq_empty TopManifold.boundary_euclideanSpace D

/-- Non-example. A point is not a properly embedded disc. -/
theorem not_isProperDisc_singleton (x : X) : ¬ IsProperDisc {x} := by
  rintro ⟨f, hf, hr, -⟩
  have h0 : f ⟨0, by simp⟩ = x := by
    have : f ⟨0, by simp⟩ ∈ ({x} : Set X) := hr ▸ mem_range_self _
    exact this
  have h1 : f ⟨1, by simp⟩ = x := by
    have : f ⟨1, by simp⟩ ∈ ({x} : Set X) := hr ▸ mem_range_self _
    exact this
  have := hf.injective (h0.trans h1.symm)
  simp at this

/-! ### Essential discs -/

/-- Property. An essential disc is properly embedded. -/
theorem isProperDisc_of_isEssentialDisc {D : Set X} (h : IsEssentialDisc D) : IsProperDisc D :=
  h.1

/-- Property. A homeomorphism preserves and reflects essential discs. -/
theorem isEssentialDisc_image_homeomorph (e : X ≃ₜ Y) (D : Set X) :
    IsEssentialDisc (e '' D) ↔ IsEssentialDisc D :=
  isEssentialDisc_image_iff e

/-- Property. A properly embedded disc whose boundary circle, parametrised by some embedding of
the circle into the boundary of the space, is not null-homotopic there is essential: the boundary
circle of a disc embedded in the boundary of the space is null-homotopic in it. -/
theorem isEssentialDisc_of_not_nullhomotopic {D : Set X} (hD : IsProperDisc D)
    (γ : C(Circle, TopManifold.boundary 3 X)) (hγ : IsEmbedding γ)
    (hr : range γ = Subtype.val ⁻¹' D) (hn : ¬ γ.Nullhomotopic) : IsEssentialDisc D := by
  refine ⟨hD, fun hb => hn ?_⟩
  obtain ⟨γ', hγ', hr', hn'⟩ := hb.isContractibleCurve
  exact Circle.nullhomotopic_of_range_eq hγ' hγ (hr'.trans hr.symm) hn'

/-- Non-example, the Schoenflies theorem. A space whose boundary is a plane, such as the closed
half-space, has no essential disc: every simple closed curve of the plane bounds a disc. -/
theorem not_isEssentialDisc_of_boundary_plane (e : TopManifold.boundary 3 X ≃ₜ ℂ) {D : Set X} :
    ¬ IsEssentialDisc D := fun h =>
  h.2 ((Surface.boundsDisk_image_homeomorph e _).1
    ((Surface.isSimpleClosedCurve_image_homeomorph e _).2
      (isSimpleClosedCurve_preimage_of_isProperDisc h.1)).boundsDisk_complex)

/-- Non-example, the Schoenflies theorem on the sphere. A space whose boundary is a 2-sphere has
no essential disc: every simple closed curve of the sphere bounds a disc. -/
theorem not_isEssentialDisc_of_boundary_sphere
    (e : TopManifold.boundary 3 X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {D : Set X} :
    ¬ IsEssentialDisc D := fun h =>
  h.2 ((Surface.boundsDisk_image_homeomorph e _).1
    ((Surface.isSimpleClosedCurve_image_homeomorph e _).2
      (isSimpleClosedCurve_preimage_of_isProperDisc h.1)).boundsDisk_sphere)

/-- Link with incompressibility. If the space has no essential disc, its boundary satisfies the
loop condition of incompressible surfaces (the boundary circle of every embedded disc that meets
it exactly in that circle bounds a disc in it): a compressing disc for the boundary is an
essential disc. -/
theorem isLoopIncompressible_boundary_of_forall_not_isEssentialDisc
    (h : ∀ D : Set X, ¬ IsEssentialDisc D) : IsLoopIncompressible (TopManifold.boundary 3 X) :=
  isLoopIncompressible_boundary_of_not_exists_isEssentialDisc (not_exists.2 h)

/-- Property. When the boundary of the space is the set `B`, an essential disc is a disc properly
embedded relative to `B` whose boundary circle bounds no disc in `B`. -/
theorem isEssentialDisc_iff_of_boundary_eq {B : Set X} (hB : TopManifold.boundary 3 X = B)
    (D : Set X) :
    IsEssentialDisc D ↔
      (∃ f : closedBall (0 : ℂ) 1 → X, IsEmbedding f ∧ range f = D ∧
        f ⁻¹' B = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}) ∧
      ¬ Surface.BoundsDisk (X := B) (Subtype.val ⁻¹' D) :=
  Manifold3.isEssentialDisc_iff_of_boundary_eq hB

/-- Property. In the exterior of a tube around a knot in a Hausdorff 3-manifold, an essential
disc is a disc that meets the boundary torus of the tube exactly in its boundary circle, which
bounds no disc in the torus: the boundary of the exterior is the boundary torus. -/
theorem isEssentialDisc_exterior_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] {K : Knot.Link (𝓡 3) M 1}
    (N : Knot.Tube K) (D : Set N.exterior) :
    IsEssentialDisc D ↔
      (∃ f : closedBall (0 : ℂ) 1 → N.exterior, IsEmbedding f ∧ range f = D ∧
        f ⁻¹' (Subtype.val ⁻¹' N.boundaryTorus 0) =
          {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}) ∧
      ¬ Surface.BoundsDisk (X := (Subtype.val ⁻¹' N.boundaryTorus 0 : Set N.exterior))
        (Subtype.val ⁻¹' D) :=
  Manifold3.isEssentialDisc_iff_of_boundary_eq N.boundary_exterior_knot

/-! ### Torus boundary: the criteria of the source for the exterior of a knot -/

/-- Property, the homotopy criterion. When the boundary of the space is a torus, a disc is
essential exactly when it is properly embedded and its boundary circle is not null-homotopic in
the boundary of the space, for every embedding of the circle onto it, and exactly when this holds
for one such embedding: on a torus, bounding a disc and being null-homotopic are the same, and
the parametrisation does not matter. -/
theorem isEssentialDisc_iff_not_nullhomotopic_of_torus
    (e : TopManifold.boundary 3 X ≃ₜ Circle × Circle) (D : Set X) :
    (IsEssentialDisc D ↔ IsProperDisc D ∧
      ∀ γ : C(Circle, TopManifold.boundary 3 X), IsEmbedding γ →
        range γ = Subtype.val ⁻¹' D → ¬ γ.Nullhomotopic) ∧
    (IsEssentialDisc D ↔ IsProperDisc D ∧
      ∃ γ : C(Circle, TopManifold.boundary 3 X), IsEmbedding γ ∧
        range γ = Subtype.val ⁻¹' D ∧ ¬ γ.Nullhomotopic) := by
  have hall : IsEssentialDisc D ↔ IsProperDisc D ∧
      ∀ γ : C(Circle, TopManifold.boundary 3 X), IsEmbedding γ →
        range γ = Subtype.val ⁻¹' D → ¬ γ.Nullhomotopic := by
    rw [isEssentialDisc_iff_not_isContractibleCurve_of_homeomorph_torus e]
    constructor
    · rintro ⟨hD, hC⟩
      exact ⟨hD, fun γ hγ hr hn => hC ⟨γ, hγ, hr, hn⟩⟩
    · rintro ⟨hD, h⟩
      exact ⟨hD, fun ⟨γ, hγ, hr, hn⟩ => h γ hγ hr hn⟩
  refine ⟨hall, hall.trans ⟨?_, ?_⟩⟩
  · rintro ⟨hD, h⟩
    obtain ⟨γ, hγ, hr⟩ := isSimpleClosedCurve_preimage_of_isProperDisc hD
    exact ⟨hD, ⟨γ, hγ.continuous⟩, hγ, hr, h ⟨γ, hγ.continuous⟩ hγ hr⟩
  · rintro ⟨hD, γ, hγ, hr, hn⟩
    exact ⟨hD, fun γ' hγ' hr' hn' =>
      hn (Circle.nullhomotopic_of_range_eq hγ' hγ (hr'.trans hr.symm) hn')⟩

/-- Property, the homological criterion of the source. When the boundary of the space is a torus,
a properly embedded disc is essential exactly when the class of its boundary in `ℤ²`, the pair of
the degrees of the two coordinates of any parametrisation of the boundary curve read on the
torus, is not `(0, 0)`. -/
theorem isEssentialDisc_iff_degree_ne_zero_of_torus
    (e : TopManifold.boundary 3 X ≃ₜ Circle × Circle) (D : Set X) :
    IsEssentialDisc D ↔ IsProperDisc D ∧
      ∀ γ : C(Circle, Circle × Circle), IsEmbedding γ → range γ = e '' (Subtype.val ⁻¹' D) →
        (Circle.degree (ContinuousMap.fst.comp γ), Circle.degree (ContinuousMap.snd.comp γ)) ≠
          (0, 0) := by
  rw [isEssentialDisc_iff_loopClass_ne_zero_of_homeomorph_torus e]
  have key : ∀ γ : C(Circle, Circle × Circle), Torus.loopClass γ = 0 ↔
      (Circle.degree (ContinuousMap.fst.comp γ), Circle.degree (ContinuousMap.snd.comp γ)) =
        (0, 0) := fun γ => by
    rw [Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨h0, h1⟩
      funext i
      fin_cases i
      · exact h0
      · exact h1
  simp only [ne_eq, key]

/-- Property, the separation criterion of the source. When the boundary of the space is a torus, a
disc is essential exactly when it is properly embedded and removing its boundary from the
boundary of the space leaves a connected set. -/
theorem isEssentialDisc_iff_isConnected_diff_of_torus
    (e : TopManifold.boundary 3 X ≃ₜ Circle × Circle) (D : Set X) :
    IsEssentialDisc D ↔ IsProperDisc D ∧ IsConnected (TopManifold.boundary 3 X \ D) :=
  isEssentialDisc_iff_isConnected_diff_of_homeomorph_torus e

/-- Link with incompressibility. The boundary of the space satisfies the loop condition of
incompressible surfaces exactly when the space has no essential disc: an essential disc is a
compressing disc for the boundary. -/
theorem isLoopIncompressible_boundary_iff_forall_not_isEssentialDisc :
    IsLoopIncompressible (TopManifold.boundary 3 X) ↔ ∀ D : Set X, ¬ IsEssentialDisc D := by
  rw [isLoopIncompressible_boundary_iff_not_exists_isEssentialDisc, not_exists]

/-- Example of the source. The boundary of the exterior of a tube around a knot in a Hausdorff
3-manifold is a torus, so the criteria above hold in it: a properly embedded disc of the exterior
is essential exactly when its boundary circle is not a null-homotopic simple closed curve of the
boundary of the exterior, and exactly when removing its boundary does not disconnect the boundary
of the exterior. -/
theorem isEssentialDisc_exterior_iff_isConnected_diff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] {K : Knot.Link (𝓡 3) M 1}
    (N : Knot.Tube K) (D : Set N.exterior) :
    Nonempty (TopManifold.boundary 3 N.exterior ≃ₜ Circle × Circle) ∧
      (IsEssentialDisc D ↔ IsProperDisc D ∧
        ¬ ∃ γ : C(Circle, TopManifold.boundary 3 N.exterior), IsEmbedding γ ∧
          range γ = Subtype.val ⁻¹' D ∧ γ.Nullhomotopic) ∧
      (IsEssentialDisc D ↔
        IsProperDisc D ∧ IsConnected (TopManifold.boundary 3 N.exterior \ D)) := by
  obtain ⟨e⟩ := N.nonempty_homeomorph_boundary_exterior_knot
  exact ⟨⟨e⟩, isEssentialDisc_iff_not_isContractibleCurve_of_homeomorph_torus e,
    isEssentialDisc_iff_isConnected_diff_of_homeomorph_torus e⟩

/-- Example. The meridian disc `D² × {1}` of the solid torus `D² × S¹` is an essential disc. -/
theorem isEssentialDisc_meridianDisc : IsEssentialDisc meridianDisc :=
  SolidTorus.isEssentialDisc_spanningDisc

/-- Example. The exterior of some tube around the unknot of the 3-sphere has an essential disc:
the spanning disc of the unknot in the exterior of the standard tube of the great circle.  Its
boundary, the part of the disc on the boundary torus of the tube, is a longitude: the parallel
`t ↦ N 0 (t, 1)` of the knot on the torus. -/
theorem exists_isEssentialDisc_unknot :
    ∃ (N : Knot.Tube Knot.unknot.toSphere) (D : Set N.exterior), IsEssentialDisc D ∧
      Subtype.val '' D ∩ N.boundaryTorus 0 = Set.range fun t : ℝ => N 0 (t, 1) := by
  rw [← Surgery.Unknot.greatCircle_eq_unknot_toSphere]
  exact ⟨Knot.SphereTube.tube 0, _, Knot.SphereTube.isEssentialDisc_spanningDisc,
    Knot.SphereTube.image_spanningDisc_inter_boundaryTorus⟩

/-- Example of the source (Hass, Lagarias and Pippenger, Lemma 4.1 (2), existence). If a knot of
the 3-sphere is isotopic to the unknot, the exterior of every tube around it has an essential
disc: an isotopy to the unknot extends to a diffeomorphism of the sphere, which carries the
exterior onto the exterior of a tube around the unknot, and two tubes around one knot have
homeomorphic exteriors. -/
theorem exists_isEssentialDisc_of_isotopic_unknot
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (N : Knot.Tube K)
    (h : K.IsotopicB Knot.unknot.toSphere) : ∃ D : Set N.exterior, IsEssentialDisc D :=
  N.exists_isEssentialDisc_exterior_of_isotopic_unknot h

/-- Property of the source (Hass, Lagarias and Pippenger, Lemma 4.1 (2), the boundary). Let `N`
be a zero-framed tube around a knot of the 3-sphere and `D` an essential disc of the exterior of
`N`.  The boundary of `D` is a longitude: it has an injective parametrisation in the angular
coordinates `(u, w) ↦ N 0 (arg u, w)` of the boundary torus, `u` along the knot and `w` around
it, and every such parametrisation has degree `1` or `-1` along the knot and degree `0` around
it.  In the basis of the source, meridian first and longitude second, this is the class
`(0, ±1)`. -/
theorem degree_boundary_of_isEssentialDisc_of_isZeroFramed
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (N : Knot.Tube K)
    (hN : N.IsZeroFramed) {D : Set N.exterior} (hD : IsEssentialDisc D) :
    (∃ γ : C(Circle, Circle × Circle), Function.Injective γ ∧
      range (fun u : Circle => N 0 (Complex.arg ((γ u).1 : ℂ), ((γ u).2 : ℂ))) =
        Subtype.val '' D ∩ N.boundaryTorus 0) ∧
      ∀ γ : C(Circle, Circle × Circle), Function.Injective γ →
        range (fun u : Circle => N 0 (Complex.arg ((γ u).1 : ℂ), ((γ u).2 : ℂ))) =
          Subtype.val '' D ∩ N.boundaryTorus 0 →
        (Circle.degree (ContinuousMap.fst.comp γ) = 1 ∨
          Circle.degree (ContinuousMap.fst.comp γ) = -1) ∧
        Circle.degree (ContinuousMap.snd.comp γ) = 0 :=
  ⟨N.exists_injective_range_eq_of_isProperDisc hD.1,
    fun γ hγ hr => N.degree_of_isEssentialDisc_of_isZeroFramed hN hD γ hγ hr⟩

/-- Non-example. The closed unit ball of `ℝ³` has no essential disc: its boundary is the unit
sphere, on which every simple closed curve bounds a disc. -/
theorem not_isEssentialDisc_ball (c : EuclideanSpace ℝ (Fin 3)) (hc : c = 0)
    (D : Set (closedBall c 1)) : ¬ IsEssentialDisc D := by
  subst hc
  let φ : TopManifold.boundary 3 (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    { toFun := fun x => ⟨x.1.1, by
        have hx : x.1 ∈ {y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
            ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1} := by
          rw [← TopManifold.boundary_closedBall]
          exact x.2
        exact mem_sphere_zero_iff_norm.2 hx⟩
      invFun := fun y => ⟨⟨y.1, sphere_subset_closedBall y.2⟩, by
        rw [TopManifold.boundary_closedBall]
        exact mem_sphere_zero_iff_norm.1 y.2⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact not_isEssentialDisc_of_boundary_sphere φ

/-- Non-example, in the words of the source. The boundary of the equatorial disc, the equator,
bounds a disc in the boundary sphere of the ball, namely the upper hemisphere; so the equatorial
disc, which is properly embedded, is not essential. -/
theorem boundsDisk_boundary_equatorialDisc :
    Surface.BoundsDisk
        (X := TopManifold.boundary 3 (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1))
        (Subtype.val ⁻¹' equatorialDisc) ∧
      ¬ IsEssentialDisc equatorialDisc := by
  have hmem : ∀ w : closedBall (0 : ℂ) 1, UnitBall.hemisphereMap w ∈
      TopManifold.boundary 3 (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun w => by
    rw [TopManifold.boundary_closedBall]
    exact UnitBall.norm_hemisphereMap w
  have hb : Surface.BoundsDisk
      (X := TopManifold.boundary 3 (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (Subtype.val ⁻¹' equatorialDisc) := by
    refine ⟨Set.codRestrict UnitBall.hemisphereMap _ hmem,
      UnitBall.isEmbedding_hemisphereMap.codRestrict _ hmem, ?_⟩
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      change (UnitBall.hemisphereMap w : EuclideanSpace ℝ (Fin 3)) 2 = 0
      rw [UnitBall.hemisphereMap_eq_equatorMap hw]
      rfl
    · intro hy
      have hy1 : ‖((y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3))‖ = 1 :=
        (Set.ext_iff.1 TopManifold.boundary_closedBall _).1 y.2
      have hy2 : (y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∈
          Set.range UnitBall.equatorMap := by
        rw [UnitBall.range_equatorMap]
        exact hy
      obtain ⟨z, hz⟩ := hy2
      have hz1 : ‖(z : ℂ)‖ = 1 := by
        rw [← UnitBall.norm_equatorMap, hz, hy1]
      refine ⟨z, hz1, Subtype.ext ?_⟩
      change UnitBall.hemisphereMap z = _
      rw [UnitBall.hemisphereMap_eq_equatorMap hz1, hz]
  exact ⟨hb, fun h => h.2 hb⟩

/-- Non-example. The equatorial disc of the closed unit ball of `ℝ³` is properly embedded but not
essential. -/
theorem not_isEssentialDisc_equatorialDisc : ¬ IsEssentialDisc equatorialDisc :=
  boundsDisk_boundary_equatorialDisc.2

/-- Value, in the words of the source for the exterior of a knot. Removing the boundary of the
meridian disc, an essential disc, from the boundary torus of the solid torus leaves a connected
set. -/
theorem isConnected_boundary_diff_meridianDisc :
    IsEssentialDisc meridianDisc ∧
      IsConnected (TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × Circle) \ meridianDisc) := by
  refine ⟨isEssentialDisc_meridianDisc, ?_⟩
  have hA : IsConnected {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
    have hr : {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} =
        Set.range fun t : ℝ => Circle.toClosedBall (Circle.exp t) := by
      ext z
      constructor
      · intro hz
        obtain ⟨t, ht⟩ := Circle.exp_surjective (Circle.ofNormOne z hz)
        exact ⟨t, by change Circle.toClosedBall (Circle.exp t) = z; rw [ht]; rfl⟩
      · rintro ⟨t, rfl⟩
        exact Circle.norm_coe _
    rw [hr]
    exact isConnected_range (by fun_prop)
  have hB : IsConnected {u : Circle | u ≠ 1} := by
    have hr : {u : Circle | u ≠ 1} = Circle.exp '' Ioo 0 (2 * Real.pi) := by
      ext u
      constructor
      · intro hu
        have h1 := Complex.neg_pi_lt_arg (u : ℂ)
        have h2 := Complex.arg_le_pi (u : ℂ)
        have h3 : Complex.arg (u : ℂ) ≠ 0 := by
          intro h0
          apply hu
          rw [← Circle.exp_arg u, h0, Circle.exp_zero]
        rcases lt_or_gt_of_ne h3 with h | h
        · refine ⟨Complex.arg (u : ℂ) + 2 * Real.pi, ⟨by linarith, by linarith⟩, ?_⟩
          rw [Circle.periodic_exp, Circle.exp_arg]
        · exact ⟨Complex.arg (u : ℂ), ⟨h, by linarith [Real.pi_pos]⟩, Circle.exp_arg u⟩
      · rintro ⟨t, ⟨h0, h1⟩, rfl⟩ h
        obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h
        have hpi := Real.pi_pos
        have hn0 : (0 : ℝ) < n := by nlinarith
        have hn1 : (n : ℝ) < 1 := by nlinarith
        have hn0' : (0 : ℤ) < n := by exact_mod_cast hn0
        have hn1' : n < 1 := by exact_mod_cast hn1
        omega
    rw [hr]
    exact (isConnected_Ioo (by positivity)).image _ Circle.exp.continuous.continuousOn
  have hset : TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × Circle) \ meridianDisc =
      {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} ×ˢ {u : Circle | u ≠ 1} := by
    rw [TopManifold.boundary_solidTorus]
    ext ⟨z, u⟩
    rfl
  rw [hset]
  exact hA.prod hB

/-- Value, in the words of the source. Removing the boundary of the equatorial disc, which is not
essential, from the boundary sphere of the ball disconnects it. -/
theorem not_isPreconnected_boundary_diff_equatorialDisc :
    ¬ IsEssentialDisc equatorialDisc ∧
      ¬ IsPreconnected
        (TopManifold.boundary 3 (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) \ equatorialDisc) := by
  refine ⟨not_isEssentialDisc_equatorialDisc, fun hc => ?_⟩
  have hcont : Continuous fun x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (x : EuclideanSpace ℝ (Fin 3)) 2 := by fun_prop
  have himg := hc.image _ hcont.continuousOn
  have hnorm : ∀ c : ℝ, c ^ 2 = 1 →
      ‖(!₂[0, 0, c] : EuclideanSpace ℝ (Fin 3))‖ = 1 := fun c hc1 => by
    have h := UnitBall.norm_sq_vec 0 0 c
    rw [hc1] at h
    have h' : ‖(!₂[0, 0, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 ^ 2 := by rw [h]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h'
  have hpole : ∀ c : ℝ, c ^ 2 = 1 → c ∈ (fun x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (x : EuclideanSpace ℝ (Fin 3)) 2) ''
      (TopManifold.boundary 3 (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) \ equatorialDisc) :=
    fun c hc1 => by
      have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc1
      refine ⟨⟨!₂[0, 0, c], mem_closedBall_zero_iff.2 (hnorm c hc1).le⟩, ⟨?_, ?_⟩, rfl⟩
      · rw [TopManifold.boundary_closedBall]
        exact hnorm c hc1
      · exact hc0
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨x, ⟨-, hx⟩, hx0⟩ := himg.Icc_subset (hpole (-1) (by norm_num)) (hpole 1 (by norm_num)) h0
  exact hx hx0

/-! ### Properly embedded surfaces -/

/-- Link with properly embedded surfaces. The properly embedded discs are the properly embedded
compact surfaces that are homeomorphic to the closed unit disc. -/
theorem isProperDisc_iff_isProperSurface {D : Set X} :
    IsProperDisc D ↔ IsProperSurface D ∧ Nonempty (closedBall (0 : ℂ) 1 ≃ₜ ↥D) :=
  Manifold3.isProperDisc_iff_isProperSurface

end Manifold3.EssentialDiscSanity

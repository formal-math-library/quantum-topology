/-
Surfaces of a given slope and orientation-reversing diffeomorphisms of the 3-sphere.
-/
import Canon.Slope.BoundarySlope
import Canon.Manifold.Orientation.Sphere
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Knot.TubeFlip
import Canon.Lemmas.Manifold3.EssentialSurfaceImage
import Canon.Lemmas.Manifold3.OrientedSurgery

/-!
# Mirror images of slope surfaces

A diffeomorphism `Φ` of the 3-sphere that reverses orientation carries the exterior of a
preferred tube of a knot `K` to the exterior of a preferred tube of `Φ(K)`: the image tube, with
the disc coordinate conjugated.  Meridians change their direction and longitudes keep it, so an
essential surface of slope `p/q` goes to one of slope `-p/q`.

## Main results

* `Knot.Tube.exterior_conj_mapDiffeo`: the exterior of the conjugated image tube.
* `Knot.Tube.IsSlopeSurface.exists_mapDiffeo_of_reverses`: the image of an essential surface of
  slope `p/q` is an essential surface of slope `-p/q`.
-/

open scoped Manifold ContDiff
open Set Metric

namespace Knot.Tube

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- The conjugated image of a tube under a diffeomorphism sends a point with conjugate disc
coordinate to the image of the point. -/
theorem conj_mapDiffeo_apply_conj (T : Tube K) (i : Fin 1) (t : ℝ) (w : ℂ) :
    (T.mapDiffeo Φ).conj i (t, (starRingEnd ℂ) w) = Φ (T i (t, w)) := by
  simp

/-- The conjugated image tube carries a round set of discs to the image of that set. -/
theorem conj_mapDiffeo_image (T : Tube K) (i : Fin 1) {A : Set ℂ}
    (hA : ∀ w, (starRingEnd ℂ) w ∈ A ↔ w ∈ A) :
    (T.mapDiffeo Φ).conj i '' (univ ×ˢ A) = Φ '' (T i '' (univ ×ˢ A)) := by
  ext y
  constructor
  · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    refine ⟨T i (t, (starRingEnd ℂ) w), ⟨_, ⟨mem_univ _, (hA w).2 hw⟩, rfl⟩, ?_⟩
    simp
  · rintro ⟨-, ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩, rfl⟩
    exact ⟨(t, (starRingEnd ℂ) w), ⟨mem_univ _, (hA w).2 hw⟩,
      conj_mapDiffeo_apply_conj Φ T i t w⟩

/-- The exterior of the conjugated image tube is the image of the exterior. -/
theorem exterior_conj_mapDiffeo (T : Tube K) :
    (T.mapDiffeo Φ).conj.exterior = Φ '' T.exterior := by
  have hbij : Function.Bijective Φ := Φ.bijective
  rw [exterior, exterior, image_compl_eq hbij, openTube, openTube, image_iUnion]
  refine congrArg compl (iUnion_congr fun i => conj_mapDiffeo_image Φ T i fun w => ?_)
  simp

/-- The boundary torus of the conjugated image tube is the image of the boundary torus. -/
theorem boundaryTorus_conj_mapDiffeo (T : Tube K) (i : Fin 1) :
    (T.mapDiffeo Φ).conj.boundaryTorus i = Φ '' T.boundaryTorus i :=
  conj_mapDiffeo_image Φ T i fun w => by simp

/-- A curve of slope `p/q` goes to a curve of slope `-p/q` of the conjugated image tube. -/
theorem IsSlopeCurve.conj_mapDiffeo {T : Tube K} {i : Fin 1}
    {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {p q : ℤ}
    (h : T.IsSlopeCurve i C p q) :
    (T.mapDiffeo Φ).conj.IsSlopeCurve i (Φ '' C) (-p) q := by
  obtain ⟨hpq, a, b, ha, hb, ha', hb', hinj, rfl⟩ := h
  have key : ∀ t, (T.mapDiffeo Φ).conj i (a t, Complex.exp (((-b t : ℝ) : ℂ) * Complex.I)) =
      Φ (T i (a t, Complex.exp (b t * Complex.I))) := by
    intro t
    rw [← conj_mapDiffeo_apply_conj Φ T i, ← Complex.exp_conj]
    simp
  refine ⟨hpq.neg_left, a, fun t => -b t, ha, hb.neg, ha', fun t => ?_, fun s t hst => ?_, ?_⟩
  · simp only [hb']
    push_cast
    ring
  · rw [key, key] at hst
    exact hinj s t (Φ.injective hst)
  · rw [← range_comp]
    exact congrArg range (funext fun t => (key t).symm)

/-- **The mirror image of a slope surface.**  A diffeomorphism of the 3-sphere that reverses
orientation carries the exterior of a knot to an exterior of the image knot, and an essential
surface of boundary slope `p/q` to one of boundary slope `-p/q`. -/
theorem IsSlopeSurface.exists_mapDiffeo_of_reverses
    (hΦ : (Manifold.sphereOrientation 3).Preserves (-Manifold.sphereOrientation 3) Φ)
    {T : Tube K} {S : Set ↥T.exterior} {p q : ℤ}
    (h : T.IsSlopeSurface (Manifold.sphereOrientation 3) S p q) :
    ∃ (T' : Tube (K.mapDiffeo Φ)) (e : ↥T.exterior ≃ₜ ↥T'.exterior),
      T'.IsSlopeSurface (Manifold.sphereOrientation 3) (e '' S) (-p) q := by
  obtain ⟨hess, hz, ho, hprop, hne, hcurve⟩ := h
  let e : ↥T.exterior ≃ₜ ↥(T.mapDiffeo Φ).conj.exterior :=
    (Φ.toHomeomorph.image T.exterior).trans
      (Homeomorph.setCongr (exterior_conj_mapDiffeo Φ T).symm)
  have himage : Subtype.val '' (e '' S) = Φ.toHomeomorph '' (Subtype.val '' S) := by
    rw [image_image, image_image]
    rfl
  have hinter : Subtype.val '' (e '' S) ∩ (T.mapDiffeo Φ).conj.boundaryTorus 0 =
      Φ.toHomeomorph '' (Subtype.val '' S ∩ T.boundaryTorus 0) := by
    rw [himage, boundaryTorus_conj_mapDiffeo, image_inter Φ.toHomeomorph.injective]
    rfl
  refine ⟨_, e, hess.image e,
    (isZeroFramed_conj_iff _).2 ((T.isZeroFramed_mapDiffeo_iff Φ).2 hz), fun i => ?_,
    (TopManifold.isProperSubmanifold_image_homeomorph e).2 hprop, ?_, ?_⟩
  · have h4 := conj_preserves_neg ((ho.mapDiffeo hΦ) i)
    rwa [Manifold.Orientation.neg_neg] at h4
  · rw [hinter]
    exact hne.image _
  · intro x hx
    rw [hinter] at hx ⊢
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    rw [← Φ.toHomeomorph.image_connectedComponentIn hx₀]
    exact (hcurve x₀ hx₀).conj_mapDiffeo Φ

end Knot.Tube

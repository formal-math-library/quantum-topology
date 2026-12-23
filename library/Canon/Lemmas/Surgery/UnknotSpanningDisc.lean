/-
The part of the spanning disc of the unknot outside the standard tube is a closed disc.
-/
import Canon.Lemmas.Knot.SeifertDiscParam
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surgery.UnknotFilling
import Canon.Lemmas.Topology.SphereDouble

/-!
# The spanning disc of the unknot outside the standard tube

The hemisphere disc `x₃ = 0`, `x₂ ≥ 0` spanned by the great circle `x₂ = x₃ = 0` of `S³` meets
the exterior `x₂² + x₃² ≥ 1/2` of the standard tube of the great circle in the cap `x₃ = 0`,
`x₂ ≥ 1/√2`.  The chart of the exterior carries this cap onto the lower hemisphere of the sphere
`{1} × S²`, which the vertical projection identifies with the closed unit disc; the unit circle
corresponds to the points of the cap on the boundary torus of the tube.

## Main results

* `Surgery.Unknot.exists_homeomorph_hemisphereDisc_exterior`: a homeomorphism of the part of the
  hemisphere disc in the exterior with the closed unit disc, under which the points on the
  boundary torus are those of the unit circle.
* `Surgery.Unknot.isOfType_hemisphereDisc_exterior`: this part is a surface of genus zero with
  one boundary circle.
* `Surgery.Unknot.mem_boundaryTorus_iff_not_isPlanarAt`: its points on the boundary torus are
  its boundary points, the points without a neighbourhood homeomorphic to an open subset of the
  plane.
-/

open Metric Set

namespace Surgery.Unknot

/-- Every point of the closed lower hemisphere of the unit sphere of three-space lies under a
point of the closed unit disc. -/
lemma exists_hemisphere_neg_one_eq (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hv : v.1 2 ≤ 0) : ∃ z : closedBall (0 : ℂ) 1, Complex.hemisphere (-1) z = v := by
  obtain ⟨ε, z, rfl⟩ := Complex.exists_hemisphere_eq v
  rcases Int.units_eq_one_or ε with rfl | rfl
  · refine ⟨z, Complex.hemisphere_eq_iff.2 ⟨rfl, Or.inr ?_⟩⟩
    rw [Complex.hemisphere_apply_two] at hv
    simp only [Units.val_one, Int.cast_one, one_mul] at hv
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
    have h0 : √(1 - ‖(z : ℂ)‖ ^ 2) = 0 := le_antisymm hv (Real.sqrt_nonneg _)
    rw [Real.sqrt_eq_zero (by nlinarith [norm_nonneg (z : ℂ)])] at h0
    nlinarith [norm_nonneg (z : ℂ)]
  · exact ⟨z, rfl⟩

/-- The gluing map of the exterior of the standard tube of the great circle is a closed
embedding into `S¹ × S²`. -/
lemma isClosedEmbedding_extGlue : Topology.IsClosedEmbedding extGlue :=
  isClosedEmbedding_extEmb.comp
    (Homeomorph.setCongr exterior_tube_zero.symm).symm.isClosedEmbedding

/-- The part of the hemisphere disc in the exterior of the standard tube of the great circle is
homeomorphic to the closed unit disc, and the points of the unit circle correspond to the points
on the boundary torus of the tube. -/
theorem exists_homeomorph_hemisphereDisc_exterior :
    ∃ h : ↥(Subtype.val ⁻¹' hemisphereDisc : Set (Knot.SphereTube.tube 0).exterior) ≃ₜ
        closedBall (0 : ℂ) 1,
      ∀ x, ‖(h x : ℂ)‖ = 1 ↔
        ((x : (Knot.SphereTube.tube 0).exterior) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
          (Knot.SphereTube.tube 0).boundaryTorus 0 := by
  set Fe : Set (Knot.SphereTube.tube 0).exterior := Subtype.val ⁻¹' hemisphereDisc with hFe
  let Ψ : closedBall (0 : ℂ) 1 → Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun z => (1, Complex.hemisphere (-1) z)
  have hΨ : Topology.IsEmbedding Ψ :=
    (isEmbedding_prodMkRight (1 : Circle)).comp
      (Complex.isClosedEmbedding_hemisphere (-1)).isEmbedding
  have hheight : ∀ z : closedBall (0 : ℂ) 1, (Ψ z).2.1 2 = -√(1 - ‖(z : ℂ)‖ ^ 2) := by
    intro z
    show (Complex.hemisphere (-1) z).1 2 = _
    rw [Complex.hemisphere_apply_two]
    simp
  have hrange : range Ψ = {q | q.1 = 1 ∧ q.2.1 2 ≤ 0} := by
    ext q
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨rfl, ?_⟩
      show (Ψ z).2.1 2 ≤ 0
      rw [hheight z]
      exact neg_nonpos.2 (Real.sqrt_nonneg _)
    · rintro ⟨h1, h2⟩
      obtain ⟨z, hz⟩ := exists_hemisphere_neg_one_eq q.2 h2
      exact ⟨z, Prod.ext h1.symm hz⟩
  have himg : extGlue '' Fe = range Ψ := by
    rw [hFe, extGlue_image_preimage, extEmb_image_hemisphereDisc, hrange]
  let h : Fe ≃ₜ closedBall (0 : ℂ) 1 :=
    (isClosedEmbedding_extGlue.isEmbedding.homeomorphImage Fe).trans
      ((Homeomorph.setCongr himg).trans hΨ.toHomeomorph.symm)
  have hh : ∀ x : Fe, Ψ (h x) = extGlue x := by
    intro x
    have := hΨ.toHomeomorph.apply_symm_apply
      ((Homeomorph.setCongr himg) (isClosedEmbedding_extGlue.isEmbedding.homeomorphImage Fe x))
    exact congrArg Subtype.val this
  refine ⟨h, fun x => ?_⟩
  have h1 : (extGlue (x : (Knot.SphereTube.tube 0).exterior)).2.1 2 =
      1 - 2 * (((x : (Knot.SphereTube.tube 0).exterior) :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1 2 ^ 2 +
        ((x : (Knot.SphereTube.tube 0).exterior) :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1 3 ^ 2) :=
    complEmb_height _
  have h2 := hheight (h x)
  rw [hh x, h1] at h2
  have hz : ‖(h x : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp (h x).2
  have hnn : 0 ≤ 1 - ‖(h x : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (h x : ℂ)]
  rw [boundaryTorus_tube_zero]
  constructor
  · intro h3
    rw [h3] at h2
    simp only [one_pow, sub_self, Real.sqrt_zero, neg_zero] at h2
    show _ = _
    linarith
  · intro h3
    have h4 : ((x : (Knot.SphereTube.tube 0).exterior) :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1 2 ^ 2 +
        ((x : (Knot.SphereTube.tube 0).exterior) :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1 3 ^ 2 = 1 / 2 := h3
    have h5 : √(1 - ‖(h x : ℂ)‖ ^ 2) = 0 := by linarith
    rw [Real.sqrt_eq_zero hnn] at h5
    nlinarith [norm_nonneg (h x : ℂ)]

/-- The part of the hemisphere disc in the exterior of the standard tube of the great circle is a
surface of genus zero with one boundary circle and no punctures: a closed disc. -/
theorem isOfType_hemisphereDisc_exterior :
    Surface.IsOfType
      ↥(Subtype.val ⁻¹' hemisphereDisc : Set (Knot.SphereTube.tube 0).exterior) 0 1 0 := by
  obtain ⟨h, -⟩ := exists_homeomorph_hemisphereDisc_exterior
  exact Surface.isOfType_closedBall_complex.of_homeomorph h.symm

/-- The points on the boundary torus of the part of the hemisphere disc in the exterior of the
standard tube of the great circle are its boundary points: the points without a neighbourhood
homeomorphic to an open subset of the plane. -/
theorem mem_boundaryTorus_iff_not_isPlanarAt
    (x : ↥(Subtype.val ⁻¹' hemisphereDisc : Set (Knot.SphereTube.tube 0).exterior)) :
    ((x : (Knot.SphereTube.tube 0).exterior) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
        (Knot.SphereTube.tube 0).boundaryTorus 0 ↔ ¬ Surface.IsPlanarAt x := by
  obtain ⟨h, hh⟩ := exists_homeomorph_hemisphereDisc_exterior
  rw [← hh x, ← Surface.isPlanarAt_homeomorph_iff h, Knot.isPlanarAt_complex_closedBall_iff]
  have hz : ‖(h x : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp (h x).2
  constructor
  · intro h1
    rw [h1]
    exact lt_irrefl 1
  · intro h1
    exact le_antisymm hz (not_lt.1 h1)

end Surgery.Unknot

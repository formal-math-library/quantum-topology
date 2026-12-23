/-
The zero surgery on the unknot of the 3-sphere is `S¹ × S²`: the Dehn filling form.
-/
import Canon.Lemmas.Surgery.UnknotExterior
import Canon.Lemmas.Manifold3.DehnFillingBoundary
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Knot.TubeExteriorManifold
import Canon.Manifold3.DehnFilling

/-!
# Filling the exterior of the unknot along its longitude

The exterior of the radial tube of the great circle `x₂ = x₃ = 0` of `S³` is the solid torus
`x₂² + x₃² ≥ 1/2`, and the longitude of the tube is the curve `u ↦ (u, 1)/√2`.

* `Surgery.Unknot.isDehnFillingGluing_extEmb_torusEmb`: the charts `extEmb` and `torusEmb` are
  gluing maps for the Dehn filling of this exterior along the longitude.
* `Surgery.Unknot.isTopologicalManifold_exterior`, `Surgery.Unknot.boundaryTorus_subset_boundary`:
  this exterior is a 3-manifold with boundary, and the torus `x₂² + x₃² = 1/2` lies in its
  boundary.
* `Surgery.Unknot.isDehnFilling_exterior_longitude`: the Dehn filling of this exterior along the
  longitude is `S¹ × S²`, the exterior going onto the lower hemisphere times the circle and the
  new solid torus onto the upper hemisphere times the circle.

The radial tube is the standard tube `Knot.SphereTube.tube 0` of the great circle, the map
`(t, w) ↦ (e^{it}, w)/√(1 + |w|²)`:

* `Surgery.Unknot.openTube_tube_zero`, `Surgery.Unknot.exterior_tube_zero`,
  `Surgery.Unknot.boundaryTorus_tube_zero`: its open tube is the set `x₂² + x₃² < 1/2`, its
  exterior the set `x₂² + x₃² ≥ 1/2`, and its boundary torus the set `x₂² + x₃² = 1/2`.
* `Surgery.Unknot.isDehnFillingGluing_extGlue_torusEmb`: the charts `extGlue`, of the exterior of
  this tube, and `torusEmb` are gluing maps for the Dehn filling of that exterior along the
  parallel `Surgery.Unknot.tubeLongitude` of the tube.
-/

open Metric

noncomputable section

namespace Surgery.Unknot

/-- The meridian of the solid torus is glued onto the longitude of the radial tube. -/
lemma torusEmb_meridian (u : Circle) :
    torusEmb (Manifold3.solidTorusMeridian u) = extEmb (longitude u) :=
  torusEmb_circle_one u

/-- The charts `extEmb` of the exterior of the unknot and `torusEmb` of the solid torus are gluing
maps for the Dehn filling of the exterior along its boundary torus, with slope the longitude of
the radial tube: they exhibit `S¹ × S²` as this filling. -/
theorem isDehnFillingGluing_extEmb_torusEmb :
    Manifold3.IsDehnFillingGluing extEmb (fun _ : Fin 1 => torusEmb) (fun _ : Fin 1 => boundaryTorus)
      (fun _ : Fin 1 => longitude) := by
  refine ⟨isClosedEmbedding_extEmb, fun _ => isClosedEmbedding_torusEmb,
    fun i k hik => absurd (Subsingleton.elim i k) hik, ?_, ?_, ?_, fun _ u => torusEmb_meridian u⟩
  · rw [range_extEmb, Set.iUnion_const, range_torusEmb]
    ext q
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact le_total _ _
  · intro _
    rw [range_extEmb, range_torusEmb, extEmb_image_boundaryTorus]
    ext q
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩
  · intro _
    rw [torusEmb_image_boundary, extEmb_image_boundaryTorus]

/-- The standard tube of the great circle in `Knot.SphereTube` is the radial tube of this
folder: `(t, w) ↦ (e^{it}, w)/√(1 + |w|²)`. -/
lemma tubeMap_zero_eq (t : ℝ) (w : ℂ) :
    Knot.SphereTube.tubeMap 0 (t, w) = tubeFun (Circle.exp t) w := by
  have hrho : Knot.SphereTube.rho (t, w) = hyp w := by
    unfold Knot.SphereTube.rho hyp
    rw [nsq_eq_norm_sq]
  have htw : Knot.SphereTube.twist 0 (t, w) = w := by
    simp [Knot.SphereTube.twist]
  apply Subtype.ext
  rw [Knot.SphereTube.coe_tubeMap]
  ext i
  fin_cases i
  · show Knot.SphereTube.tubeFun 0 (t, w) 0 = ((Circle.exp t : Circle) : ℂ).re / hyp w
    rw [Knot.SphereTube.tubeFun_apply_zero, hrho, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    ring
  · show Knot.SphereTube.tubeFun 0 (t, w) 1 = ((Circle.exp t : Circle) : ℂ).im / hyp w
    rw [Knot.SphereTube.tubeFun_apply_one, hrho, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    ring
  · show Knot.SphereTube.tubeFun 0 (t, w) 2 = w.re / hyp w
    rw [Knot.SphereTube.tubeFun_apply_two, hrho, htw]
    ring
  · show Knot.SphereTube.tubeFun 0 (t, w) 3 = w.im / hyp w
    rw [Knot.SphereTube.tubeFun_apply_three, hrho, htw]
    ring

/-- The open tube of the standard tube of the great circle is the set `x₂² + x₃² < 1/2`. -/
lemma openTube_tube_zero :
    (Knot.SphereTube.tube 0).openTube = {y | y.1 2 ^ 2 + y.1 3 ^ 2 < 1 / 2} := by
  ext y
  simp only [Knot.Tube.openTube, Set.mem_iUnion, Set.mem_image, Set.mem_prod, Set.mem_univ,
    true_and, mem_ball_zero_iff, Set.mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨_, t, w, hw, rfl⟩
    show (Knot.SphereTube.tubeMap 0 (t, w)).1 2 ^ 2 + (Knot.SphereTube.tubeMap 0 (t, w)).1 3 ^ 2
      < 1 / 2
    rw [tubeMap_zero_eq]
    exact (tubeFun_radSq_lt_iff _ _).2 hw
  · intro hy
    obtain ⟨z, w, rfl⟩ := exists_tubeFun_eq (lt_trans hy (by norm_num))
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact ⟨0, t, w, (tubeFun_radSq_lt_iff _ _).1 hy, tubeMap_zero_eq t w⟩

/-- The exterior of the standard tube of the great circle is the set `x₂² + x₃² ≥ 1/2`. -/
lemma exterior_tube_zero :
    (Knot.SphereTube.tube 0).exterior = {y | 1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2} := by
  ext y
  simp only [Knot.Tube.exterior, openTube_tube_zero, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]

/-- The boundary torus of the standard tube of the great circle is the set
`x₂² + x₃² = 1/2`. -/
lemma boundaryTorus_tube_zero (i : Fin 1) :
    (Knot.SphereTube.tube 0).boundaryTorus i = {y | y.1 2 ^ 2 + y.1 3 ^ 2 = 1 / 2} := by
  ext y
  simp only [Knot.Tube.boundaryTorus, Set.mem_image, Set.mem_prod, Set.mem_univ,
    true_and, mem_sphere_zero_iff_norm, Set.mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨t, w, hw, rfl⟩
    show (Knot.SphereTube.tubeMap 0 (t, w)).1 2 ^ 2 + (Knot.SphereTube.tubeMap 0 (t, w)).1 3 ^ 2
      = 1 / 2
    rw [tubeMap_zero_eq]
    exact (tubeFun_radSq_eq_iff _ _).2 hw
  · intro hy
    obtain ⟨z, w, rfl⟩ := exists_tubeFun_eq (lt_of_eq_of_lt hy (by norm_num))
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact ⟨t, w, (tubeFun_radSq_eq_iff _ _).1 hy, tubeMap_zero_eq t w⟩

/-- The exterior of the radial tube of the great circle is a 3-manifold with boundary: it is the
exterior of the standard tube of the great circle. -/
theorem isTopologicalManifold_exterior : TopManifold.IsTopologicalManifold 3 Exterior :=
  (Knot.SphereTube.tube 0).isTopologicalManifold_exterior.of_homeomorph
    (Homeomorph.setCongr exterior_tube_zero.symm).symm

/-- The torus `x₂² + x₃² = 1/2` lies in the boundary of the exterior of the radial tube of the
great circle. -/
theorem boundaryTorus_subset_boundary : boundaryTorus ⊆ TopManifold.boundary 3 Exterior := by
  intro x hx
  have h : Homeomorph.setCongr exterior_tube_zero.symm x ∈
      TopManifold.boundary 3 (Knot.SphereTube.tube 0).exterior := by
    refine (Knot.SphereTube.tube 0).mem_boundary_exterior (i := 0) ?_
    rw [boundaryTorus_tube_zero]
    exact hx
  have hpre := TopManifold.preimage_boundary (n := 3)
    (Homeomorph.setCongr exterior_tube_zero.symm :
      Exterior ≃ₜ (Knot.SphereTube.tube 0).exterior)
  exact (Set.ext_iff.1 hpre x).1 h

/-- Filling the exterior of the unknot of `S³` along its boundary torus, with slope the longitude
of its radial tube, gives `S¹ × S²`. -/
theorem isDehnFilling_exterior_longitude :
    Manifold3.IsDehnFilling Exterior (fun _ : Fin 1 => boundaryTorus) (fun _ : Fin 1 => longitude)
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  isDehnFillingGluing_extEmb_torusEmb.isDehnFilling_of_subset_boundary
    isTopologicalManifold_exterior fun _ => boundaryTorus_subset_boundary

/-- The gluing map of the exterior of the standard tube of the great circle into `S¹ × S²`: the
chart `extEmb`, read on the exterior of the tube. -/
def extGlue (x : (Knot.SphereTube.tube 0).exterior) :
    Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  extEmb ((Homeomorph.setCongr exterior_tube_zero.symm).symm x)

/-- The image under the gluing map of a subset of the exterior of the standard tube is the image
under the chart `extEmb` of the same subset of `S³`. -/
lemma extGlue_image_preimage (F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    extGlue '' (Subtype.val ⁻¹' F) = extEmb '' {x | x.1 ∈ F} := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(Homeomorph.setCongr exterior_tube_zero.symm).symm x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Homeomorph.setCongr exterior_tube_zero.symm x, hx, rfl⟩

/-- The parallel `u ↦ (u, 1)/√2` of the standard tube of the great circle, as a curve in the
exterior of the tube. -/
def tubeLongitude (u : Circle) : (Knot.SphereTube.tube 0).exterior :=
  Homeomorph.setCongr exterior_tube_zero.symm (longitude u)

/-- The point of `S³` at the parameter `u` of the parallel of the standard tube. -/
lemma coe_tubeLongitude (u : Circle) :
    ((tubeLongitude u : (Knot.SphereTube.tube 0).exterior) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = tubeFun u 1 := rfl

/-- The chart `extGlue` of the exterior of the standard tube of the great circle and the chart
`torusEmb` of the solid torus are gluing maps for the Dehn filling of that exterior along the
boundary torus of the tube, with slope the parallel `u ↦ (u, 1)/√2` of the tube: they exhibit
`S¹ × S²` as this filling. -/
theorem isDehnFillingGluing_extGlue_torusEmb :
    Manifold3.IsDehnFillingGluing extGlue (fun _ : Fin 1 => torusEmb)
      (fun i : Fin 1 => (Subtype.val ⁻¹' (Knot.SphereTube.tube 0).boundaryTorus i :
        Set (Knot.SphereTube.tube 0).exterior))
      (fun _ : Fin 1 => tubeLongitude) := by
  have h := Manifold3.IsDehnFillingGluing.of_homeomorph
    (Homeomorph.setCongr exterior_tube_zero.symm) isDehnFillingGluing_extEmb_torusEmb
  have htori : (fun i : Fin 1 => (Subtype.val ⁻¹' (Knot.SphereTube.tube 0).boundaryTorus i :
      Set (Knot.SphereTube.tube 0).exterior)) =
      fun _ => Homeomorph.setCongr exterior_tube_zero.symm '' boundaryTorus := by
    funext i
    ext y
    simp only [Set.mem_preimage, boundaryTorus_tube_zero, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hy
      refine ⟨(Homeomorph.setCongr exterior_tube_zero.symm).symm y, ?_, by simp⟩
      exact hy
    · rintro ⟨x, hx, rfl⟩
      exact hx
  rw [htori]
  exact h

end Surgery.Unknot

end

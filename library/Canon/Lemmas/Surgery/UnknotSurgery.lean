/-
The zero surgery on the unknot of the 3-sphere is `S¹ × S²`: the Dehn surgery form.
-/
import Canon.Lemmas.Surgery.UnknotFilling
import Canon.Lemmas.Knot.OpenBookUnknot
import Canon.Lemmas.Manifold3.DehnSurgery
import Canon.Lemmas.Manifold3.DehnSurgeryUnique
import Canon.Lemmas.Topology.NotHomeomorph
import Canon.Manifold3.DehnSurgery

/-!
# The zero surgery on the unknot

The unknot of `S³` is the great circle `x₂ = x₃ = 0`, with its standard tube
`Knot.SphereTube.tube 0`, the map `(t, w) ↦ (e^{it}, w)/√(1 + |w|²)`. The open tube is the set
`x₂² + x₃² < 1/2`, the exterior is the solid torus `x₂² + x₃² ≥ 1/2`, the boundary torus is
`x₂² + x₃² = 1/2`, and the parallel of the tube is the curve `u ↦ (u, 1)/√2`, which bounds a disc
in the exterior.

* `Surgery.Unknot.isDehnSurgeryVia_tube_zero`: the charts `extGlue` of the exterior and `torusEmb`
  of the solid torus are gluing maps for the Dehn surgery along this tube with coefficient `0/1`.
* `Surgery.Unknot.isDehnSurgery_tube_zero`: the Dehn surgery on `S³` along this tube with
  coefficient `0/1` is `S¹ × S²`.
* `Surgery.Unknot.extGlue_image_union_torusEmb_image`: the disc spanned by the great circle, capped
  off by a meridian disc of the new solid torus, is the sphere `{1} × S²`.
* `Surgery.Unknot.not_isDehnSurgery_tube_zero_sphere`: the same surgery does not give `S³`.
* `Surgery.Unknot.greatCircle_eq_unknot_toSphere`, `Surgery.Unknot.hemisphereDisc_eq_page_one`: the
  great circle is the unknot of `ℝ³` carried to the 3-sphere, and the disc is a page of its open
  book.
-/

open Metric

noncomputable section

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) M n}

/-- The curve of slope `0/1` on a boundary torus of a tube traces out the parallel
`t ↦ T i (t, 1)` of the tube. -/
theorem range_tubeCurve_zero_one (T : Knot.Tube L) (i : Fin n) :
    Set.range (tubeCurve T i 0 1) = Set.range fun t : ℝ => T i (t, 1) := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨Complex.arg (u : ℂ), by simp [tubeCurve]⟩
  · rintro ⟨t, rfl⟩
    refine ⟨Circle.exp t, ?_⟩
    have hper : Function.Periodic (fun s : ℝ => T i (s, 1)) (2 * Real.pi) :=
      fun s => T.periodic i s 1
    have harg : Complex.arg (Circle.exp t : ℂ) =
        t - toIocDiv Real.two_pi_pos (-Real.pi) t • (2 * Real.pi) := by
      rw [Circle.coe_exp, Complex.arg_exp_mul_I, self_sub_toIocDiv_zsmul]
    have h1 := (hper.int_mul (-toIocDiv Real.two_pi_pos (-Real.pi) t)) t
    simp only [tubeCurve, zpow_zero, Circle.coe_one, Int.cast_one, one_mul, harg]
    rw [← h1]
    congr 2
    simp only [zsmul_eq_mul, Int.cast_neg]
    ring

end Manifold3

namespace Surgery.Unknot

/-- The curve of slope `0/1` on the standard tube of the great circle is the longitude
`u ↦ (u, 1)/√2`. -/
lemma tubeCurve_tube_zero (i : Fin 1) (u : Circle) :
    Manifold3.tubeCurve (Knot.SphereTube.tube 0) i 0 1 u = tubeFun u 1 := by
  show Knot.SphereTube.tubeMap 0 (((1 : ℤ) : ℝ) * Complex.arg (u : ℂ), ((u ^ (0 : ℤ) : Circle) : ℂ))
    = tubeFun u 1
  rw [tubeMap_zero_eq]
  simp [Circle.exp_arg]

/-- The gluing maps of the zero surgery on the unknot: the chart `extGlue` of the exterior of the
standard tube of the great circle and the chart `torusEmb` of the solid torus exhibit `S¹ × S²`
as the Dehn surgery along that tube with coefficient `0/1`. -/
theorem isDehnSurgeryVia_tube_zero :
    Manifold3.IsDehnSurgeryVia (Knot.SphereTube.tube 0) (fun _ => 0) (fun _ => 1) extGlue
      (fun _ => torusEmb) :=
  ⟨fun _ => tubeLongitude, fun i u => by rw [tubeCurve_tube_zero, coe_tubeLongitude],
    isDehnFillingGluing_extGlue_torusEmb⟩

/-- The zero surgery on the unknot: the surgery on `S³` along the standard tube of the great
circle `x₂ = x₃ = 0`, with coefficient `0/1` with respect to the meridian and the parallel of
that tube, gives `S¹ × S²`. -/
theorem isDehnSurgery_tube_zero :
    Manifold3.IsDehnSurgery (Knot.SphereTube.tube 0) (fun _ => 0) (fun _ => 1)
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  (Manifold3.isDehnSurgery_iff_exists_via _ _ _ _).2 ⟨extGlue, fun _ => torusEmb,
    isDehnSurgeryVia_tube_zero⟩

/-- The disc spanned by the great circle, capped off in the zero surgery: the part of the
hemisphere disc in the exterior of the standard tube, together with the meridian disc `D² × {1}`
of the new solid torus, is the sphere `{1} × S²` of `S¹ × S²`. -/
theorem extGlue_image_union_torusEmb_image :
    extGlue '' (Subtype.val ⁻¹' hemisphereDisc) ∪ torusEmb '' {x | x.2 = 1} = {q | q.1 = 1} := by
  rw [extGlue_image_preimage, extEmb_image_union_torusEmb_image]

/-- The 3-sphere is not homeomorphic to `S¹ × S²`: the first is simply connected, the second is
not. -/
theorem isEmpty_homeomorph_sphere_circle_prod_sphere :
    IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨fun e => ?_⟩
  have h3 := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have e' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle := e.trans (Homeomorph.prodComm _ _)
  have hne : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  exact Circle.not_simplyConnectedSpace_prod (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    e'.symm.toHomotopyEquiv.simplyConnectedSpace

/-- The 3-sphere is not a zero surgery on the unknot: the Dehn surgery on `S³` along the standard
tube of the great circle with coefficient `0/1` does not give `S³` back. -/
theorem not_isDehnSurgery_tube_zero_sphere :
    ¬ Manifold3.IsDehnSurgery (Knot.SphereTube.tube 0) (fun _ => 0) (fun _ => 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun h =>
  (Manifold3.IsDehnSurgery.nonempty_homeomorph h isDehnSurgery_tube_zero).elim fun e =>
    isEmpty_homeomorph_sphere_circle_prod_sphere.false e

/-- The great circle `t ↦ (cos t, sin t, 0, 0)` of `Knot.SphereTube` is the unknot of `ℝ³` carried
to the 3-sphere by the inverse stereographic projection, with the same parametrization. -/
theorem greatCircle_eq_unknot_toSphere :
    Knot.SphereTube.greatCircle = Knot.unknot.toSphere := by
  ext i t
  rw [Knot.SphereTube.coe_greatCircle, Knot.OpenBook.unknot_toSphere_apply]

/-- The hemisphere disc `x₃ = 0`, `x₂ ≥ 0` is the page at the angle `1` of the open book of the
great circle. -/
theorem hemisphereDisc_eq_page_one : hemisphereDisc = Knot.OpenBook.page 1 := by
  ext x
  simp only [hemisphereDisc, Knot.OpenBook.page, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h3, h2⟩
    refine ⟨x.1 2, h2, ?_⟩
    apply Complex.ext <;> simp [h3]
  · rintro ⟨r, hr, h⟩
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp at hre him
    exact ⟨him, hre ▸ hr⟩

end Surgery.Unknot

end

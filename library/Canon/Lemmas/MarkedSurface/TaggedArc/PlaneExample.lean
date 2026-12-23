/-
The plane with two punctures, its segment, and three linear homeomorphisms.
-/
import Canon.MarkedSurface.TaggedArc.Tagged
import Canon.Lemmas.MarkedSurface.TaggedArc.HalfPlaneExample
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Lemmas.Topology.LocalDegreeNormed
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Determinant

/-!
# The plane with two punctures

The surface is the plane with the marked points `a = (-1, 0)` and `b = (1, 0)`.  The segment
between them is an arc with four tagged versions.  The half turn exchanges the marked points and
preserves orientation; the mirror fixes them and reverses orientation; the shear
`(x, y) ↦ (x + y, y)` fixes them and is isotopic to the identity relative to them.
-/

open Set Metric
open scoped Manifold

noncomputable section

namespace MarkedSurface.PlaneExample

/-- The plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A point of the plane. -/
def point (x y : ℝ) : Plane := !₂[x, y]

/-- The first coordinate of a point given by coordinates. -/
@[simp] theorem point_zero (x y : ℝ) : point x y 0 = x := rfl
/-- The second coordinate of a point given by coordinates. -/
@[simp] theorem point_one (x y : ℝ) : point x y 1 = y := rfl

/-- Two points of the plane with the same coordinates are equal. -/
theorem ext_coords {v w : Plane} (h0 : v 0 = w 0) (h1 : v 1 = w 1) : v = w := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- The puncture `(-1, 0)`. -/
def a : Plane := point (-1) 0

/-- The puncture `(1, 0)`. -/
def b : Plane := point 1 0

/-- The two punctures differ. -/
theorem a_ne_b : a ≠ b := fun h => by
  have := congrArg (fun v : Plane => v 0) h
  simp [a, b] at this
  linarith

open Classical in
/-- The marked points. -/
def marks : Finset Plane := {a, b}

/-- The marked points are the two punctures. -/
@[simp] theorem coe_marks : (marks : Set Plane) = {a, b} := by
  classical simp [marks]

/-- A point is marked exactly when it is one of the two punctures. -/
theorem mem_marks {x : Plane} : x ∈ marks ↔ x = a ∨ x = b := by
  classical simp [marks]

/-- Both marked points are punctures. -/
theorem isPuncture {x : Plane} (h : x ∈ marks) : IsPuncture (𝓡 2) marks x :=
  ⟨h, BoundarylessManifold.isInteriorPoint⟩

/-- The segment, parametrised. -/
def path (t : unitInterval) : Plane := point (2 * t - 1) 0

/-- The first coordinate separates the points of the segment. -/
theorem injOn_path : InjOn (fun v : Plane => v 0) (range path) := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ h
  simp [path] at h
  rw [Subtype.ext h]

/-- A homeomorphic image of the segment is no image of a circle, even pinched at two points. -/
theorem no_circle {g : Plane ≃ₜ Plane} {e : closedBall (0 : ℂ) 1 → Plane} (he : Continuous e)
    (hpinch : ∀ z w, e z = e w → z = w ∨ ((z : ℂ) = 1 ∧ (w : ℂ) = -1) ∨
      ((z : ℂ) = -1 ∧ (w : ℂ) = 1))
    (hC : e '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1} ⊆ g '' range path) : False := by
  classical
  let f : ℂ → ℝ := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then (g.symm (e ⟨z, hz⟩)) 0 else 0
  refine HalfPlaneExample.false_of_injective_on_circle (f := f) ?_ ?_
  · refine ContinuousOn.mono ?_ sphere_subset_closedBall
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
      (g.symm.continuous.comp he)).congr fun z => ?_
    simp [f, mem_closedBall_zero_iff.1 z.2]
  · intro z hz w hw h
    have hz' := sphere_subset_closedBall hz
    have hw' := sphere_subset_closedBall hw
    simp only [f, dif_pos hz', dif_pos hw'] at h
    have hmem : ∀ u : closedBall (0 : ℂ) 1, (u : ℂ) ∈ sphere (0 : ℂ) 1 →
        g.symm (e u) ∈ range path := fun u hu => by
      obtain ⟨x, hx, hxe⟩ := hC ⟨u, hu, rfl⟩
      rwa [← hxe, g.symm_apply_apply]
    simpa using hpinch _ _ (g.symm.injective
      (injOn_path (hmem ⟨z, hz'⟩ hz) (hmem ⟨w, hw'⟩ hw) h))

/-- The segment is an arc curve. -/
theorem isSimpleArcCurve_path : IsSimpleArcCurve (𝓡 2) marks (range path) := by
  refine ⟨?_, ?_⟩
  · refine ⟨path, ?_, rfl, ?_, ?_, fun s t h => Or.inl ?_, fun t h0 h1 => ⟨fun h => ?_, ?_⟩⟩
    · unfold path point
      fun_prop
    · refine mem_marks.2 (Or.inl ?_)
      simp [path, a]
    · refine mem_marks.2 (Or.inr ?_)
      norm_num [path, b]
    · have := congrArg (fun v : Plane => v 0) h
      simp [path] at this
      exact Subtype.ext this
    · rcases mem_marks.1 h with h | h <;> have h' := congrArg (fun v : Plane => v 0) h <;>
        simp [path, a, b] at h'
      · exact h0 (Subtype.ext (by simpa using h'))
      · exact h1 (Subtype.ext (show (t : ℝ) = 1 by linarith))
    · simp [ModelWithCorners.Boundaryless.boundary_eq_empty]
  rintro ⟨e, he, hinj, -, hb, -⟩
  refine no_circle (g := Homeomorph.refl Plane) he
    (fun z w h => (hinj z w h).imp id And.right) ?_
  simpa [ModelWithCorners.Boundaryless.boundary_eq_empty] using hb

/-- The segment as an arc. -/
def segment : Arc (𝓡 2) marks := Arc.mk _ isSimpleArcCurve_path

/-- The segment starts at `a`. -/
theorem path_zero : path 0 = a := by simp [path, a]

/-- The segment ends at `b`. -/
theorem path_one : path 1 = b := by norm_num [path, b]

/-- The ends of the segment are the two punctures. -/
theorem ends_segment : segment.ends = {a, b} := by
  change range path ∩ ↑marks = _
  rw [coe_marks, inter_eq_right]
  rintro x (rfl | rfl)
  · exact ⟨0, path_zero⟩
  · exact ⟨1, path_one⟩

/-- The segment cuts out no once-punctured monogon. -/
theorem not_monogon_segment : ¬ segment.CutsOutOncePuncturedMonogon := by
  rintro ⟨C, ⟨hC, hCa⟩, e, he, hcirc, -⟩
  -- all curves related to the segment are homeomorphic images of it
  let P : Arc (𝓡 2) marks → Prop :=
    Quot.lift (fun C : {C : Set Plane // IsSimpleArcCurve (𝓡 2) marks C} =>
      ∃ g : Plane ≃ₜ Plane, g '' range path = C.1) fun C D ⟨h, _, _, _, hD⟩ => propext
      ⟨fun ⟨g, hg⟩ => ⟨g.trans (h 1), by rw [← hD, ← hg, image_image]; rfl⟩,
        fun ⟨g, hg⟩ => ⟨g.trans (h 1).symm, by
          have : (h 1).symm '' D.1 = C.1 := by rw [← hD]; simp [image_image]
          rw [← this, ← hg, image_image]; rfl⟩⟩
  have h1 : P segment := ⟨Homeomorph.refl Plane, image_id _⟩
  rw [← hCa] at h1
  obtain ⟨g, hg⟩ := (h1 : ∃ g : Plane ≃ₜ Plane, g '' range path = C)
  exact no_circle (g := g) he.continuous (fun z w h => Or.inl (he.injective h))
    (by rw [hcirc, hg])

/-- The tagged segment, notched at the points of `s`. -/
def tagged (s : Set Plane) (hs : s ⊆ {a, b}) : TaggedArc (𝓡 2) marks where
  arc := segment
  notched := s
  notched_subset x hx := ⟨ends_segment ▸ hs hx, isPuncture (mem_marks.2 (hs hx))⟩
  not_monogon := not_monogon_segment

/-- The standard orientation of the plane. -/
def orientation : Manifold.Orientation (𝓡 2) Plane :=
  Manifold.Orientation.ofModel (𝓡 2)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation

/-- The half turn. -/
def turn : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.neg ℝ

/-- The linear map `(x, y) ↦ (x + c * y, d * y)`, for `d ≠ 0`. -/
def triangular (c d : ℝ) (hd : d ≠ 0) : Plane ≃L[ℝ] Plane :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => point (v 0 + c * v 1) (d * v 1)
      invFun := fun v => point (v 0 - c * (v 1 / d)) (v 1 / d)
      map_add' := fun v w => ext_coords (by simp; ring) (by simp; ring)
      map_smul' := fun r v => ext_coords (by simp; ring) (by simp; ring)
      left_inv := fun v => ext_coords (by simp; field_simp; ring) (by simp; field_simp)
      right_inv := fun v => ext_coords (by simp) (by simp; field_simp) }

/-- The triangular map in coordinates. -/
@[simp] theorem triangular_apply (c d : ℝ) (hd : d ≠ 0) (v : Plane) :
    triangular c d hd v = point (v 0 + c * v 1) (d * v 1) := rfl

/-- The triangular map has determinant `d`. -/
theorem det_triangular (c d : ℝ) (hd : d ≠ 0) :
    LinearMap.det ((triangular c d hd).toLinearEquiv : Plane →ₗ[ℝ] Plane) = d := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, triangular, point]

/-- The half turn has determinant `1`. -/
theorem det_turn : LinearMap.det (turn.toLinearEquiv : Plane →ₗ[ℝ] Plane) = 1 := by
  have h : (turn.toLinearEquiv : Plane →ₗ[ℝ] Plane) = (-1 : ℝ) • LinearMap.id := by
    ext x
    simp [turn]
  rw [h, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
  norm_num

/-- The mirror `(x, y) ↦ (x, -y)`. -/
def mirror : Plane ≃L[ℝ] Plane := triangular 0 (-1) (by norm_num)

/-- The shear `(x, y) ↦ (x + y, y)`. -/
def shear : Plane ≃L[ℝ] Plane := triangular 1 1 one_ne_zero

/-- The half turn sends `a` to `b`. -/
theorem turn_a : turn a = b := ext_coords (by simp [turn, a, b]) (by simp [turn, a, b])

/-- The half turn sends `b` to `a`. -/
theorem turn_b : turn b = a := ext_coords (by simp [turn, a, b]) (by simp [turn, a, b])

/-- A triangular map fixes the marked points. -/
theorem triangular_fix (c d : ℝ) (hd : d ≠ 0) {x : Plane} (hx : x ∈ (marks : Set Plane)) :
    triangular c d hd x = x := by
  rw [coe_marks] at hx
  rcases hx with rfl | rfl <;> exact ext_coords (by simp [a, b]) (by simp [a, b])

/-- The half turn preserves the set of marked points. -/
theorem turn_image : turn.toHomeomorph '' (marks : Set Plane) = marks := by
  rw [coe_marks, image_pair]
  change ({turn a, turn b} : Set Plane) = _
  rw [turn_a, turn_b, pair_comm]

/-- A triangular map preserves the set of marked points. -/
theorem triangular_image (c d : ℝ) (hd : d ≠ 0) :
    (triangular c d hd).toHomeomorph '' (marks : Set Plane) = marks :=
  (image_congr fun _ hx => triangular_fix c d hd hx).trans (image_id _)

/-- The half turn preserves the orientation. -/
theorem turn_preserves : orientation.HomeomorphPreserves orientation turn.toHomeomorph :=
  Manifold.Orientation.homeomorphPreserves_linear _ turn (by rw [det_turn]; norm_num)

/-- The shear preserves the orientation. -/
theorem shear_preserves : orientation.HomeomorphPreserves orientation shear.toHomeomorph :=
  Manifold.Orientation.homeomorphPreserves_linear _ shear (by rw [shear, det_triangular]; norm_num)

/-- The mirror does not preserve the orientation. -/
theorem mirror_not_preserves :
    ¬ orientation.HomeomorphPreserves orientation mirror.toHomeomorph := fun h =>
  not_isOrientationPreservingAt_of_hasFDerivAt_of_det_neg
    ((mirror : Plane →L[ℝ] Plane).hasFDerivAt (x := 0))
    (by
      show LinearMap.det (mirror.toLinearEquiv : Plane →ₗ[ℝ] Plane) < 0
      rw [mirror, det_triangular]; norm_num)
    (h.isOrientationPreservingAt 0)

/-- The shear is the end of an isotopy that fixes both marked points. -/
theorem shear_isotopic : ∃ h : unitInterval → Plane ≃ₜ Plane,
    Continuous (fun x : unitInterval × Plane => h x.1 x.2) ∧ h 0 = Homeomorph.refl Plane ∧
      (∀ t, ∀ x ∈ (marks : Set Plane), h t x = x) ∧ h 1 = shear.toHomeomorph := by
  refine ⟨fun t => (triangular t 1 one_ne_zero).toHomeomorph, ?_, ?_,
    fun t x hx => triangular_fix _ 1 one_ne_zero hx, ?_⟩
  · show Continuous fun x : unitInterval × Plane => point (x.2 0 + x.1.1 * x.2 1) (1 * x.2 1)
    unfold point
    fun_prop
  · ext v : 1
    exact ext_coords (by simp) (by simp)
  · ext v : 1
    simp [shear]

/-- The shear is not the identity. -/
theorem shear_ne_refl : shear.toHomeomorph ≠ Homeomorph.refl Plane := fun h => by
  have := congrArg (fun f : Plane ≃ₜ Plane => f (point 0 1) 0) h
  simp [shear] at this

end MarkedSurface.PlaneExample

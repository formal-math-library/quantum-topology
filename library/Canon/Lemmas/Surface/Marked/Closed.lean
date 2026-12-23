/-
The sphere and the torus as surfaces without boundary.
-/
import Canon.Lemmas.Manifold3.SliceComponents
import Canon.Lemmas.Surface.Marked.Count
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The sphere and the torus

The unit sphere of `ℝ³` and the torus `S¹ × S¹` are surfaces without boundary: every marked
point is a puncture.

* `MarkedModel.not_nonempty_sphere2_homeomorph_closedBall`: the sphere is not a disc.
* `MarkedModel.spherePt`, `MarkedModel.sphereMarks`: the four points `±e₀`, `±e₁` of the sphere;
  `MarkedModel.sphereTriple`: three of them.
* `MarkedModel.not_nonempty_torus_homeomorph_sphere`,
  `MarkedModel.not_nonempty_torus_homeomorph_closedBall`: the torus is neither a sphere nor a
  disc.
-/

noncomputable section

open Set Metric

open scoped Manifold

namespace MarkedModel

/-- The unit sphere of `ℝ³`. -/
abbrev Sphere2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The sphere is not homeomorphic to the closed unit disc. -/
theorem not_nonempty_sphere2_homeomorph_closedBall :
    ¬ Nonempty (Sphere2 ≃ₜ closedBall (0 : ℂ) 1) := fun ⟨e⟩ =>
  Manifold3.not_nonempty_closedBall_homeomorph_sphere e ⟨Homeomorph.refl _⟩

/-- The point `±eᵢ` of the sphere, for `i = 0, 1`: the sign is `+` for `true`. -/
def spherePt (a : Fin 2 × Bool) : Sphere2 :=
  ⟨EuclideanSpace.single (Fin.castSucc a.1) (if a.2 then (1 : ℝ) else -1), by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single]
    split_ifs <;> simp⟩

/-- The `i`-th coordinate of `±eᵢ` is `±1`, the others vanish. -/
theorem spherePt_apply (a : Fin 2 × Bool) (j : Fin 3) :
    (spherePt a : EuclideanSpace ℝ (Fin 3)) j =
      if j = Fin.castSucc a.1 then (if a.2 then (1 : ℝ) else -1) else 0 := by
  simp [spherePt]

/-- The four points `±e₀`, `±e₁` are distinct. -/
theorem spherePt_injective : Function.Injective spherePt := by
  rintro ⟨i, b⟩ ⟨i', b'⟩ h
  have h1 := congrArg (fun x : Sphere2 => (x : EuclideanSpace ℝ (Fin 3)) (Fin.castSucc i)) h
  simp only [spherePt_apply, if_true] at h1
  have hi : i = i' := by
    by_contra hne
    rw [if_neg fun h' => hne (Fin.castSucc_injective _ h')] at h1
    split_ifs at h1 <;> norm_num at h1
  subst hi
  rw [if_pos rfl] at h1
  have hb : b = b' := by
    cases b <;> cases b' <;> simp at h1 <;> first | rfl | norm_num at h1
  rw [hb]

/-- The four points `±e₀`, `±e₁` of the sphere. -/
def sphereMarks : Finset Sphere2 := Finset.univ.image spherePt

/-- `sphereMarks` has four points. -/
theorem card_sphereMarks : sphereMarks.card = 4 := by
  rw [sphereMarks, Finset.card_image_of_injective _ spherePt_injective]
  rfl

/-- The three points `e₀`, `-e₀`, `e₁` of the sphere. -/
def sphereTriple : Finset Sphere2 :=
  ({(0, true), (0, false), (1, true)} : Finset (Fin 2 × Bool)).image spherePt

/-- `sphereTriple` has three points. -/
theorem card_sphereTriple : sphereTriple.card = 3 := by
  rw [sphereTriple, Finset.card_image_of_injective _ spherePt_injective]
  rfl

/-- The torus is not simply connected. -/
theorem not_simplyConnectedSpace_torus : ¬ SimplyConnectedSpace (Circle × Circle) :=
  Manifold3.not_simplyConnectedSpace_prod_circle Circle

/-- The torus is not homeomorphic to the 2-sphere. -/
theorem not_nonempty_torus_homeomorph_sphere :
    ¬ Nonempty (Circle × Circle ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  Manifold3.not_nonempty_homeomorph_sphere not_simplyConnectedSpace_torus

/-- The torus is not homeomorphic to the closed unit disc. -/
theorem not_nonempty_torus_homeomorph_closedBall :
    ¬ Nonempty (Circle × Circle ≃ₜ closedBall (0 : ℂ) 1) :=
  not_nonempty_homeomorph_closedBall not_simplyConnectedSpace_torus

end MarkedModel

end
